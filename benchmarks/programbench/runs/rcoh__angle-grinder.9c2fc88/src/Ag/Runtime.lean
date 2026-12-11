import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Posix.Tty
import LojitaCtx.Posix.Syscall
import LojitaCtx.Oracle.PosixFunctor
import Ag.Types
import Ag.System
import Ag.Options
import Ag.Style
import Ag.Query
import Ag.Engine
namespace Ag.Runtime
open LojitaCtx.Posix LojitaCtx.Oracle Ag.Types Ag.System Ag.Options Ag.Query Ag.Engine

structure Library (P : Type) where
  expr : ExprCompiler
  stage : StageCompiler
  filt : FilterCompiler
  builtinAliases : List (String × String)
  parseAlias : String → Except String (String × String)
  check : String → Option String
  render : String → Option (List String) → List Row → String
  ttyTable : Winsize → List String → List Row → String
  initial : P
  emit : Option Winsize → String → P → List Row → P × String

def makeAliases (lib : Library P) (files : AliasFiles) : AliasTable × String := Id.run do
  let mut custom : List (String × String) := []
  let mut warns := files.warnings
  for (p,s) in files.contents.reverse do
    match lib.parseAlias s with
    | .error err => warns := warns ++ aliasWarning p err
    | .ok a => custom := a :: custom
  let entries := lib.builtinAliases ++ custom.reverse
  let make (tbl : AliasTable) (name tpl : String) :=
    let (xs,err,_) := compileParts lib.expr lib.stage tbl tpl (parts tpl true)
    ((name,xs),err)
  let mut tbl : AliasTable := []
  for (name,tpl) in entries do tbl := (make tbl name tpl).1 :: tbl
  if !custom.isEmpty then
    for (name,tpl) in custom.reverse do
      let (alias,err) := make tbl name tpl
      tbl := alias :: tbl
      warns := warns ++ err
  return (tbl,warns)

structure Page (P : Type) where
  fd : Fd
  ownedFd : Bool
  plan : Plan
  fmt : String
  printState : P
  flow : Flow
  carryRev : Bytes := []
  tty : Option Winsize := none
  live : Bool := false
  lastDraw : Nat := 0
  begun : Bool := false
  prevNs : Nat := 0

inductive Phase (P : Type) where
  | start
  | load (o : Opt) (s : LoadState)
  | prepare (o : Opt) (files : AliasFiles)
  | input (p : Page P)
  | endInput (p : Page P)
  | exit (rc : UInt32)

structure St (P : Type) where
  phase : Phase P
  writes : List (Fd × Bytes) := []

def goto (s : Phase P) : St P := {phase := s}
def send (s : Phase P) (out err : String) : St P :=
  {phase := s, writes := (if err.isEmpty then [] else [(2,bytes err)]) ++
        (if out.isEmpty then [] else [(1,bytes out)])}

def reply (r : Reply) (warn := "") : St P := send (.exit r.code) r.out (warn ++ r.err)

def onLines (lib : Library P) (p : Page P) (lines : List Frame) : Page P × String × String :=
  let (flow,out,es) := consume p.plan p.flow lines
  let (pr,text) := lib.emit p.tty p.fmt p.printState out
  ({p with flow,printState := pr},text,errorLines es)

def draw (lib : Library P) (p : Page P) (batch : Batch) : String × Nat :=
  match p.tty with
  | none => (lib.render p.fmt batch.cols batch.rows,0)
  | some size =>
    let view := match batch.cols with
      | some ks => if p.fmt == "legacy" then lib.ttyTable size ks batch.rows else lib.render p.fmt batch.cols batch.rows
      | none => lib.render p.fmt batch.cols batch.rows
    let n := view.toList.count '\n'
    let clear := String.join (List.replicate p.lastDraw "\x1b[2K\x1b[1A")
    (clear ++ view, n)

def hasGroup : List Step → Bool
  | [] => false
  | .tally _ :: _ | .batch _ :: _ => true
  | _::ss => hasGroup ss

def redraw (lib : Library P) (p : Page P) : Page P × String :=
  if !p.live || (p.flow.savedRev.isEmpty && p.flow.count == 0) then (p,"") else
  if p.fmt != "json" && p.fmt != "legacy" then
    ({p with begun := true}, if p.begun then "" else "data will be output once the computation is complete...")
  else
    let (text,n) := draw lib p (finish p.flow)
    ({p with lastDraw := n,begun := true},text)

def chunk (lib : Library P) (tm : Nat) (p : Page P) (lines : List Frame) : Page P × String × String :=
  if !p.live then onLines lib p lines else
  if p.begun then
    let (next,text,err) := onLines lib p lines
    if tm ≥ p.prevNs + 50000000 then
      let (n,v) := redraw lib {next with prevNs := tm}
      (n,text ++ v,err)
    else (next,text,err)
  else
    let (n,out,es) := lines.foldl (fun (page,out,es) line =>
      let (next,txt,er) := onLines lib page [line]
      if next.begun then (next,txt::out,er::es)
      else
        let (page',view) := redraw lib {next with prevNs := tm}
        (page',(txt ++ view)::out,er::es)) (p,[],[])
    (n,String.join out.reverse,String.join es.reverse)

def hClock : .clockCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))

def currentNs : FreeSys CoreCaps Nat := do
  match ← FreeSys.call (PolyOp.getAttr (.clock false)).toSys hClock with
  | .ok t => return t
  | _ => return 0

private def takeSamples : Nat → Array Nat → FreeSys CoreCaps (Array Nat)
  | 0, acc => pure acc
  | n+1, acc => do
    let r ← FreeSys.call (PolyOp.getAttr (.clock true)).toSys hClock
    let t := match r with | .ok ns => ns | _ => acc.back?.getD 0
    takeSamples n (acc.push t)

private def frame (p : Plan) (s : String) : FreeSys CoreCaps Frame := do
  if p.clockCount == 0 || !p.acceptLine s then return (s,#[])
  return (s, ← takeSamples p.clockCount #[])

private def frames (p : Plan) (ss : List String) : FreeSys CoreCaps (List Frame) :=
  if p.clockCount == 0 then pure (ss.map fun s => (s,#[])) else ss.mapM (frame p)

def errOr (r : Except E A) (d : E) := match r with | .error e => e | _ => d

def doPhase (lib : Library P) : Phase P → FreeSys CoreCaps (St P ⊕ UInt32)
  | .start => do
    let .ok argv ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv
      | return .inl (reply (fatal "MissingQuery"))
    let parsed := parseArgs {} false (argv.map lossy)
    let .ok o := parsed | return .inl (reply (← Ag.Style.cli (errOr parsed {})))
    if o.noAlias && o.aliasDir.isSome then return .inl (reply (fatal "CantDisableAndOverride"))
    let cw ← FreeSys.call (PolyOp.getAttr .cwd).toSys hFs
    let cwd := match cw with | .ok b => lossy b | _ => "."
    return .inl (goto (.load o (.next (paths cwd o) [] {})))
  | .load o st => do
    match ← loadStep o.aliasDir.isSome st with
    | .inl next => return .inl (goto (.load o next))
    | .inr (.error msg) => return .inl (reply (fatal msg))
    | .inr (.ok a) => return .inl (goto (.prepare o a))
  | .prepare o af => do
    let (tbl,w0) := makeAliases lib af
    let w ← Ag.Style.diagnostics w0
    let cfg := chooseOutput o
    let .ok (q,fmt) := cfg | return .inl (reply (errOr cfg {}) w)
    let invalid := lib.check fmt
    if !fmt.startsWith "format=" then
      if let some msg := invalid then return .inl (reply (fatal msg) w)
    let pl := Ag.Query.compile lib.expr lib.stage lib.filt tbl q
    let .ok plan := pl | return .inl (reply {code := 1,err := ← Ag.Style.diagnostics (errOr pl "")} w)
    if let some msg := invalid then return .inl (reply (fatal msg) w)
    let fdRet : Ret Fd ← match o.file with
      | none => pure (.ok 0)
      | some f => FreeSys.call (PolyOp.acquire (.openFile none (bytes f) {cloexec := true} 0)).toSys hFs
    let fd := match fdRet with | .ok n => n | _ => 0
    if let .err e := fdRet then return .inl (reply (fatal (fileErr e)) w)
    let term ← FreeSys.call (PolyOp.getAttr (.ttyWinsize 1)).toSys hTty
    let tty := match term with | .ok sz => some sz | _ => none
    let page := {fd,ownedFd := o.file.isSome, plan, fmt, flow := initFlow plan.steps, printState := lib.initial, tty, live := tty.isSome && hasGroup plan.steps : Page P}
    return .inl (send (.input page) "" w)
  | .input pg => do
    let mut p := pg
    if p.tty.isSome then
      if let .ok size ← FreeSys.call (PolyOp.getAttr (.ttyWinsize 1)).toSys hTty then
        p := {p with tty := some size}
    if p.live && p.lastDraw > 0 then
      let r ← FreeSys.call (PolyOp.await (.poll [{fd := p.fd,events := 1}] (some 50) false)).toSys hIo
      if let .ok masks := r then
        if masks.all (· == 0) then
          let tm ← currentNs
          let (p',text) := redraw lib {p with prevNs := tm}
          return .inl (send (.input p') text "")
    let r ← FreeSys.call (PolyOp.observe (.stream p.fd 65536 none)).toSys hIo
    match r with
    | .ok ba =>
      if ba.isEmpty then return .inl (goto (.endInput p))
      let chunks := ba.data.toList.splitOn (10 : UInt8)
      match chunks with
      | hd::tl =>
        if tl.isEmpty then return .inl (goto (.input {p with carryRev := hd.reverse ++ p.carryRev}))
        let lines := (p.carryRev.reverse ++ hd) :: tl.dropLast
        let tm ← if p.live then currentNs else pure 0
        let items ← frames p.plan (lines.map (fun l => lossy l ++ "\n"))
        let (p',text,err) := chunk lib tm {p with carryRev := (tl.getLastD []).reverse} items
        return .inl (send (.input p') text err)
      | [] => return .inl (goto (.input p))
    | .err .EINTR => return .inl (goto (.input p))
    | .wouldBlock _ =>
      let _ ← FreeSys.call (PolyOp.await (.poll [{fd := p.fd,events := 1}] none false)).toSys hIo
      return .inl (goto (.input p))
    | .err e =>
      if p.ownedFd then let _ ← FreeSys.call (PolyOp.release (.fd p.fd)).toSys hIo
      return .inl (reply (fatal (osErr e)))
  | .endInput p => do
    if p.ownedFd then let _ ← FreeSys.call (PolyOp.release (.fd p.fd)).toSys hIo
    let items ← frames p.plan (if p.carryRev.isEmpty then [] else [lossy p.carryRev.reverse])
    let (p',text,err) := if items.isEmpty then (p,"","") else chunk lib p.prevNs p items
    if p'.flow.back.isEmpty then return .inl (send (.exit 0) text err)
    let b := finish p'.flow
    let result := if b.cols.isNone then (lib.emit p'.tty p'.fmt p'.printState b.rows).2 else (draw lib p' b).1
    return .inl (send (.exit 0) (text ++ result) (err ++ errorLines b.errors))
  | .exit rc => return .inr rc

def machine (lib : Library P) : PosixMachine CoreCaps (St P) UInt32 :=
  ⟨goto .start,fun st => do
    match st.writes with
    | [] => doPhase lib st.phase
    | (fd,bs)::rest =>
      let res : Ret Nat ← FreeSys.call (PolyOp.mutate (.stream fd bs.toByteArray none)).toSys hIo
      match res with
      | .ok n =>
        let todo := if n == 0 || n ≥ bs.length then rest else (fd,bs.drop n)::rest
        return .inl {st with writes := todo}
      | .err .EPIPE => return .inr 0
      | .err .EINTR => return .inl st
      | .wouldBlock _ =>
        let _ ← FreeSys.call (PolyOp.await (.poll [{fd,events := 4}] none false)).toSys hIo
        return .inl st
      | _ => return .inr 1⟩

end Ag.Runtime

import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Errno
import LJ.Types
import LJ.Options
import LJ.Numeric
import LJ.Parse
import LJ.Foreign
import LJ.Strings
import LJ.Core
import LJ.Ops
import LJ.Eval
import LJ.SystemIO
import LJ.Tables
namespace LJ.Runner
open LojitaCtx.Posix LJ.Types LJ.Core LJ.Ops LJ.Eval LJ.SystemIO

abbrev K := Vs → VM → Step Vs

structure Parked where
  ctx : Context
  k : K

structure Driver where
  active : Step Vs
  callers : List Parked := []
  paused : List Parked := []

def statusOf (s : VM) (id : Nat) : String :=
  (s.threads[id]?.map Prod.snd).getD "dead"

def setStatus (s : VM) (id : Nat) (status : String) : VM :=
  {s with threads := s.threads.modify id fun p => (p.1,status)}

def awaken (p : Parked) (s : VM) (vs : Vs) : Step Vs :=
  let vm := setStatus {s with toContext := p.ctx} p.ctx.thread "running"
  p.k vs vm

abbrev Round := FreeSys CoreCaps (Driver ⊕ UInt32)

def finish (d : Driver) (s : VM) (ok : Bool) (vs : Vs) : Round :=
  match d.callers with
  | [] => pure (.inr (if ok then UInt32.ofNat (natOf (arg vs)) else 1))
  | c::cs =>
    let vm := setStatus s s.thread "dead"
    pure (.inl { d with active := awaken c vm (.bool ok::vs), callers := cs })

def step (call : Call) (d : Driver) : Round :=
  match d.active with
  | .done vs s => finish d s true vs
  | .fail (.exit code) _ => pure (.inr code)
  | .fail (.error v _) s => finish d s false [v]
  | .fail _ s => finish d s false [.str "invalid control transfer"]
  | .sys o h k => .step o h fun r => pure (.inl {d with active := k r})
  | .swap .tick s k => pure (.inl {d with active := k [] s})
  | .swap (.give vs) s k =>
    match d.callers with
    | [] => pure (.inr 1)
    | p::ps =>
      let active := awaken p (setStatus s s.thread "suspended") (.bool true::vs)
      pure (.inl ⟨active, ps, ⟨s.toContext,k⟩::d.paused⟩)
  | .swap (.resume id vs) s k =>
    let callers := {ctx := s.toContext,k} :: d.callers
    let vm := setStatus (setStatus s s.thread "normal") id "running"
    match d.paused.find? (fun p => p.ctx.thread == id) with
    | some parked =>
      pure (.inl ⟨awaken parked vm vs, callers, d.paused.filter (·.ctx.thread != id)⟩)
    | none =>
      let fn := (vm.threads[id]?.map Prod.fst).getD .nil
      let active := call fn vs "?" {vm with toContext := {thread := id}}
      pure (.inl {d with active,callers})

def machine (call : Call) (boot : M Vs) : PosixMachine CoreCaps Driver UInt32 :=
  {init := {active := .swap .tick {} fun _ => boot}, step := step call}

def coro (name : String) (args : Vs) : M Vs := do
  let a := arg args
  let id := (← get).thread
  match name with
  | "coroutine.create" | "coroutine.wrap" =>
    if a.ty != "function" then err "function expected" name
    let i := (← get).threads.size
    modify fun s => {s with threads := s.threads.push (a,"suspended")}
    return [if name == "coroutine.wrap" then .builtin ("wrap:" ++ toString i) else .thread i]
  | "coroutine.running" => return [if id == 0 then .nil else .thread id]
  | "coroutine.yield" =>
    if id == 0 then err "attempt to yield across C-call boundary" "yield" 0
    switchTo (.give args)
  | "coroutine.isyieldable" => return [.bool (id != 0)]
  | _ =>
    let wrap := name.startsWith "wrap:"
    let .thread i := (if wrap then V.thread ((name.drop 5).toString.toNat?.getD 0) else a)
      | err "thread expected"
    let state := statusOf (← get) i
    if name == "coroutine.status" then return [.str state]
    let res ← if state == "suspended" then switchTo (.resume i (if wrap then args else args.drop 1))
      else pure [.bool false,.str (if state == "dead" then "cannot resume dead coroutine" else "cannot resume running coroutine")]
    if !wrap then return res
    if !(arg res).truth then err (← showV (arg res 1))
    return res.drop 1

def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

def argv : M (List String) := do
  let .ok args ← syscall (PolyOp.getAttr .args).toSys hEnv | return []
  return "/workspace/executable" :: args.map strBytes

def environment : M (List (String × String)) := do
  let .ok pairs ← syscall (PolyOp.getAttr .environ).toSys hEnv | return []
  return pairs.map fun (k,v) => (strBytes k,strBytes v)

def istty : M Bool := do
  let .ok b ← syscall (PolyOp.getAttr (.isatty 0)).toSys (.tail _ (.tail _ (.head _))) | return false
  return b

end LJ.Runner

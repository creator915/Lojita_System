import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Posix.Errno
import Repeat.Types
import Repeat.Host
import Repeat.Command
import Repeat.Stage
import Repeat.Engine
namespace Repeat.Driver
open LojitaCtx.Posix Repeat.Types Repeat.Host Repeat.Command

structure Interface where
  parseCli : String → List String → Parsed
  commands : Hooks
  durationNs : String → Nat
  utcNs : String → Nat
  iterations : String → Nat
  counter : String → String → Nat → String
  matchesLine : String → String → Bool

structure Settings where
  opts : Options
  command : Except String Cmd
  items : Array String
  limit : Option Nat
  periodNs : Nat
  budgetNs : Option Nat
  lineTest : Option (String → Bool)
  untilUtc : Option Nat
  startNs : Nat
  frame : Frame

structure History where
  runs : Nat := 0
  successes : Nat := 0
  failuresRev : List Nat := []
  baseline : Option String := none
  previous : Option String := none

def record (o : Options) (h : History) (raw : String) (code : Nat) : History := {
    runs := h.runs+1, successes := h.successes+(if code == 0 then 1 else 0)
    failuresRev := if code != 0 && o.summary then code::h.failuresRev else h.failuresRev
    previous := if o.onlyLast then some raw else none
    baseline := if o.changes || o.same then h.baseline.orElse (fun _ => some raw) else none
}

theorem record_runs (o : Options) (h : History) (s : String) (code : Nat) :
    (record o h s code).runs = h.runs + 1 := rfl

theorem record_accounting (o : Options) (h : History) (s : String) (code : Nat)
    (hinv : h.successes ≤ h.runs) : (record o h s code).successes ≤ (record o h s code).runs := by
  by_cases hz : code = 0 <;> simp [record,hz] <;> omega

theorem keep_first (o : Options) (h : History) (old newText : String) (code : Nat)
    (watch : (o.changes || o.same) = true) (initial : h.baseline = some old) :
    (record o h newText code).baseline = some old := by
  simp [record, watch, initial]

inductive Phase where
  | start
  | input (o : Options) (rev : List Bytes)
  | prepare (o : Options) (items : List String)
  | ready (cfg : Settings) (h : History)
  | textResult (cfg : Settings) (h : History) (started code : Nat) (bs : Bytes)
  | collect (cfg : Settings) (h : History) (started : Nat) (child reader : Fd) (rev : List Bytes)
  | worker (cmd : Except String Cmd) (f : Frame) (s : Engine.MachineState)

private def hasError (code : Nat) (s : String) : Bool :=
  let v := if s.startsWith "+" then (s.drop 1).toString else s
  match v.toNat? with
  | some n => if n <= 4294967295 then n == code else code != 0
  | none => code != 0

def shouldStop (testLine : Option (String → Bool)) (o : Options) (last : Option String) (raw : String)
    (ls : List String) (code : Nat) : Bool :=
  (o.onSuccess && code == 0) || (o.onFail && code != 0) ||
  (o.errorCode.any (hasError code)) ||
  (o.changes && last.any (· != raw)) || (o.same && last.any (· == raw)) ||
  (o.containsText.any fun sub => ls.any (fun l => l.contains sub)) ||
  (testLine.any fun test => ls.any test)

def display (ls : List String) : String :=
  if ls.isEmpty then "" else String.intercalate "\n" ls ++ "\n"

def summary (h : History) : String :=
  let count := h.runs - h.successes
  let failures := if h.failuresRev.isEmpty then ""
    else " (" ++ String.intercalate ", " (h.failuresRev.reverse.map toString) ++ ")"
  "Total runs:\t" ++ toString h.runs ++ "\nSuccesses:\t" ++ toString h.successes ++
    "\nFailures:\t" ++ toString count ++ failures ++ "\n"

private def finish (cfg : Settings) (h : History) (code : UInt32) : Sys (Phase ⊕ UInt32) := do
  if cfg.opts.onlyLast then
    if let some s := h.previous then put 1 (display (lines s))
  if cfg.opts.summary then put 1 (summary h)
  release cfg.frame.files.fin
  return .inr code

private def panicUtf8 (si : Nat) (loc what : String) : Sys Unit :=
  put 2 ("\nthread 'main' (" ++ toString si ++ ") panicked at " ++ loc ++ ":\n" ++ what ++
      "\nnote: run with `RUST_BACKTRACE=1` environment variable to display a backtrace\n")

private def begin (m : Interface) : Sys (Phase ⊕ UInt32) := do
  let .ok raw ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv | return .inr 1
  let r ← FreeSys.call (PolyOp.getAttr .argv0).toSys hEnv
  let prog := match r with | .ok v => ((decode v).splitOn "/").getLastD "executable" | _ => "executable"
  if prog == Stage.workerName then
    let env ← environ
    let d ← pwd
    let si : Ret SysInfo ← FreeSys.call (PolyOp.getAttr .sysInfo).toSys hEnv
    let (idNum,par) := match si with | .ok i => (i.pid,i.ppid) | _ => (1,0)
    let vars := setVar (setVar env "PPID" (toString par)) "IFS" " \t\n"
    let base : Frame := {vars,exports := env.map Prod.fst,dir := d,procId := idNum,files := ⟨0,1,2,[]⟩}
    let some (frame,cmd) := Stage.unpackage base (raw.map decode) | return .inr 2
    return .inl (.worker (.ok cmd) frame (Engine.run m.commands (.ok cmd) frame).init)
  match m.parseCli prog (raw.map decode) with
  | .done code stdout stderr => put 1 stdout; put 2 stderr; return .inr code
  | .run o =>
    if (String.intercalate " " o.input).isEmpty then put 1 "No command supplied, exiting.\n"; return .inr 0
    let tty ← FreeSys.call (PolyOp.getAttr (.isatty 0)).toSys hTty
    let needInput := o.fromStdin || !(match tty with | .ok true => true | _ => false)
    return .inl (if needInput then .input o [] else .prepare o [])

private def optNames := [("errexit",'e'),("noglob",'f'),("ignoreeof",'I'),("interactive",'i'),("monitor",'m'),
  ("noexec",'n'),("stdin",'s'),("xtrace",'x'),("verbose",'v'),("vi",'V'),("emacs",'E'),
  ("noclobber",'C'),("allexport",'a'),("notify",'b'),("nounset",'u'),("privileged",'p'),("nolog",' '),("debug",' ')]

-- Just as for exec's option parsing, a command-string argument beginning
-- with a sign is processed before -c can consume it.
private def signedArg (script : String) : Option String := do
  let sign :: cs := script.toList | none
  if sign != '-' && sign != '+' then none else
    let mut off : List Char := []
    let mut extra := ""
    let mut msg := "-c requires an argument"
    for c in (if script == "--" then [] else cs) do
      if c == 'o' then
        if sign == '-' then extra := extra ++ "Current option settings\n"
        for (key,ch) in optNames do
          if sign == '-' then extra := extra ++ key ++ String.ofList (List.replicate (16-key.length) ' ') ++ "on\n"
          else extra := extra ++ (if off.contains ch then "set +o " else "set -o ") ++ key ++ "\n"
      else if "abcefilmnopsuvxCEIV".contains c then
        if sign == '+' then off := c :: off
      else
        msg := "Illegal option -" ++ String.singleton c
        break
    return "sh: 0: " ++ msg ++ "\n" ++ extra

private def configure (m : Interface) (o : Options) (inputItems : List String) : Sys (Phase ⊕ UInt32) := do
  let t ← clock
  let (e,d,idNum) ← (do return (← environ, ← pwd, ← pid) : Sys (Env × String × Nat))
  let .ok fin ← openPath "/dev/null" | return .inr 1
  let e := setVar e "PWD" d
  let fr : Frame := {vars := e,exports := e.map Prod.fst,dir := d,procId := idNum,files := ⟨fin,1,2,[]⟩}
  let items := (o.forList.toList.flatMap (fun s => s.splitOn (if s.contains '\n' then "\n" else if s.contains ',' then "," else " "))) ++ inputItems
  let cap := (o.num.map m.iterations).orElse fun () => if items.isEmpty then none else some items.length
  let script := String.intercalate " " o.input
  let cmd := match signedArg script with | some msg => Except.error msg | none => m.commands.parse script
  let cfg : Settings := ⟨o,cmd,items.toArray,cap,m.durationNs o.every,o.duration.map m.durationNs,
    o.matchText.map m.matchesLine,o.untilTime.map m.utcNs,t,fr⟩
  return .inl (.ready cfg {})

private def startRound (m : Interface) (cfg : Settings) (h : History) : Sys (Phase ⊕ UInt32) := do
  if cfg.limit.any (h.runs >= ·) then return ← finish cfg h 0
  let now ← clock
  if cfg.budgetNs.any (now - cfg.startNs >= ·) then return ← finish cfg h (if cfg.opts.errorDuration then 124 else 0)
  if let some deadline := cfg.untilUtc then
    if (← clock true) >= deadline then return ← finish cfg h 0
  let mut a := [("COUNT",m.counter cfg.opts.offset cfg.opts.countBy h.runs),("ACTUALCOUNT",toString h.runs)]
  if !cfg.items.isEmpty then a := ("ITEM",cfg.items[min h.runs (cfg.items.size-1)]!) :: a
  let fr := withAssigns cfg.frame a true
  let .ok cmd := cfg.command | return .inl (.textResult cfg h now 2 (bytes (match cfg.command with | .error err => err | _ => "")))
  let .ok (rd,wr) ← FreeSys.call (PolyOp.acquire (.pipe false true)).toSys hIo | return ← finish cfg h 1
  let ch ← Stage.start cmd {fr with procId := 0} {fr.files with fout := wr, ferr := wr}
  release wr
  return .inl (.collect cfg h now (ch.getD 0) rd [])

private def afterRound (m : Interface) (cfg : Settings) (h : History) (started code : Nat) (bs : Bytes) :
    Sys (Phase ⊕ UInt32) := do
  let some raw := String.fromUTF8? bs.toByteArray | do
    release cfg.frame.files.fout
    release cfg.frame.files.fin
    panicUtf8 cfg.frame.procId "src/main.rs:123:45" "read failed: Error { kind: InvalidData, message: \"stream did not contain valid UTF-8\" }"
    return .inr 101
  let ls := lines raw
  let o := cfg.opts
  if !o.onlyLast then put 1 (display ls)
  let next := record o h raw code
  if shouldStop cfg.lineTest o h.baseline raw ls code then return ← finish cfg next 0
  let elapsed := (← clock) - started
  sleepNs (cfg.periodNs-elapsed)
  return .inl (.ready cfg next)

def step (m : Interface) : Phase → Sys (Phase ⊕ UInt32)
  | .start => begin m
  | .input o rev => do
    let r : Ret ByteArray ← FreeSys.call (PolyOp.observe (.stream 0 65536 none)).toSys hIo
    match r with
    | .ok ba =>
      if ba.isEmpty then return .inl (.prepare o (lines (decode rev.reverse.flatten)))
      else return .inl (.input o (ba.data.toList::rev))
    | .err .EINTR => return .inl (.input o rev)
    | _ => return .inl (.prepare o (lines (decode rev.reverse.flatten)))
  | .prepare o items => configure m o items
  | .ready cfg h => startRound m cfg h
  | .textResult cfg h t code bs => afterRound m cfg h t code bs
  | .collect cfg h started ch rd rev => do
    let r : Ret ByteArray ← FreeSys.call (PolyOp.observe (.stream rd 65536 none)).toSys hIo
    if let .ok ba := r then
      if !ba.isEmpty then return .inl (.collect cfg h started ch rd (ba.data.toList::rev))
    if let .err .EINTR := r then return .inl (.collect cfg h started ch rd rev)
    release rd
    let code ← if ch == 0 then pure 2 else Stage.wait ch
    afterRound m cfg h started code rev.reverse.flatten
  | .worker cmd fr s => do
    match ← (Engine.run m.commands cmd fr).step s with
    | .inl ss => return .inl (.worker cmd fr ss)
    | .inr code => return .inr (UInt32.ofNat code)

def machine (m : Interface) : PosixMachine CoreCaps Phase UInt32 := ⟨.start,step m⟩

end Repeat.Driver

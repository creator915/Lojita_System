import Zox.Types
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp

namespace Zox.Picker
open Zox.Types
open LojitaCtx.Posix

private def hProc : .procCap ∈ CoreCaps :=
  .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

-- FreeSys trees must also be finite on an adversarial stream of interrupts.
-- Do not use this on close(2): a closed descriptor must not be closed a second time.
private def interrupted {α : Type} (op : Sys (Ret α)) : Nat → Sys (Ret α)
  | 0 => op
  | n+1 => do
    match ← op with
    | .err .EINTR => interrupted op n
    | other => return other

private def isExecutable (p : String) : Sys Bool := do
  let .ok st ← interrupted (statPath p) 8 | return false
  if st.kind != .regular then return false
  let .ok () ← interrupted (FreeSys.call
      (PolyOp.getAttr (.access none (bytes p) 1 true)).toSys hFs) 8 | return false
  return true

private def searchPath (cwd : String) : List String → Sys (Option String)
  | [] => return none
  | dir :: rest => do
    -- Preserve kernel resolution of symlinks and "..", including in relative PATH entries.
    let p := appendPath cwd (appendPath dir "fzf")
    if ← isExecutable p then return some p
    searchPath cwd rest

/-- Find the first executable regular fzf, following symlinks. An empty PATH
    component means the current directory; an unset PATH supplies no candidates. -/
def findFzf (ctx : Context) : Sys (Option String) :=
  match lookup ctx.env "PATH" with
  | none => return none
  | some path => searchPath ctx.cwd (path.splitOn ":")

private def fzfEnv (ctx : Context) : List (Bytes × Bytes) :=
  let env := match lookup ctx.env "_ZO_FZF_OPTS" with
    | none => ctx.env
    | some opts => ("FZF_DEFAULT_OPTS", opts) :: ctx.env.filter (·.1 != "FZF_DEFAULT_OPTS")
  env.map fun (k,v) => (bytes k, bytes v)

private def fzfSpec (editing : Bool) (ctx : Context) (program : String) (src dst : Fd) (keepErr : Bool) : SpawnSpec := {
  program := bytes program
  argv := (["fzf", "--read0", "--print0", "--no-sort", "--no-multi", "--delimiter=\t"] ++
    if editing then ["--nth=2..", "--expect=ctrl-x,ctrl-d,ctrl-r,ctrl-a,ctrl-w,ctrl-s,+,-",
      "--header=+: increase rank   -: decrease rank   ctrl-d: delete   ctrl-r: reload   enter: finish"]
    else ["--with-nth=2.."]).map bytes
  envOverride := some (fzfEnv ctx)
  cwd := some (bytes ctx.cwd)
  fdMap := [(src, 0), (dst, 1)] ++ (if keepErr then [(2,2)] else [])
  -- Remain in the caller's foreground group. Leave stderr and the controlling tty alone.
  newProcessGroup := false
}

private def checked {α : Type} (what : String) : Ret α → Except String α
  | .ok a => .ok a
  | .err e => .error (what ++ " (errno " ++ toString e.code ++ ")")
  | .wouldBlock _ => .error (what ++ " (would block)")

private def framed (choices : List String) : ByteArray :=
  choices.foldl (fun a s => (a ++ s.toUTF8).push 0) ByteArray.empty

private def recordBound (choices : List String) : Nat :=
  choices.foldl (fun n s => max n (s.utf8ByteSize + 1)) 0

-- Keep the exact record, not just its final field: paths can contain tabs and newlines.
private def selected (editing : Bool) (choices : List String) (revOut : Bytes) :
    Except String (Option (String × String)) :=
  match revOut with
  | [] => .ok none
  | 0 :: rev =>
    match String.fromUTF8? rev.reverse.toByteArray with
    | some s =>
      let (key,record) := if editing then
          match s.splitOn (String.singleton (Char.ofNat 0)) with
          | [k,r] => (k,r)
          | _ => ("",s)
        else ("",s)
      if record ∈ choices then .ok (some (key,record)) else .error "fzf returned an unknown record"
    | none => .error "fzf returned invalid UTF-8"
  | _ => .error "fzf returned an unterminated record"

private abbrev Action := ExceptT String Sys

-- Retry poll/read/write races *between* progress events, independently of the byte
-- budget. ppoll itself has no timeout: there is no time limit on a human selection.
private def observed {α : Type} (what : String) : Ret α → Action (Option α)
  | .ok a => return some a
  | .err .EINTR | .err .EAGAIN | .wouldBlock _ => return none
  | .err e => throw (what ++ " (errno " ++ toString e.code ++ ")")

private def progress {α : Type} (step : Action (Option α)) : Nat → Action α
  | 0 => throw "fzf made no progress after repeated retries"
  | n+1 => do
    let some x ← step | progress step n
    return x

private structure Capture where
  room : Nat
  rev : Bytes := []
  eof : Bool := false

private inductive Event where
  | received (buf : ByteArray)
  | sent (n : Nat)
  | endInput

private abbrev Input := Option (Fd × ByteArray)

-- Empty reads and an early end to stdin are distinct events, not byte progress.
private def nextEvent (r : Fd) (input : Input) (pos : Nat) (out : Capture) :
    Action (Option Event) := do
  let readers : List PollReq := if out.eof then [] else [{ fd := r, events := 1 }]
  let reqs := readers ++ input.toList.map (fun (w,_) => { fd := w, events := 4 })
  let ready ← liftM (FreeSys.call (PolyOp.await (.poll reqs none false)).toSys hIo)
  let some masks ← observed "could not poll fzf pipes" ready | return none
  if masks.length != reqs.length || masks.any (fun m => m &&& 32 != 0) then
    throw "invalid fzf pipe descriptor"
  -- Prefer a ready reader: fzf may write its selection before consuming all of stdin.
  -- POLLIN | POLLERR | POLLHUP: even on hangup, drain data before considering EOF.
  if !out.eof && (masks.headD 0) &&& 25 != 0 then
    let ask := min 4096 (out.room + 1)
    let rd ← liftM (FreeSys.call (PolyOp.observe (.stream r ask none)).toSys hIo)
    let some buf ← observed "could not read from fzf" rd | return none
    if buf.size > out.room then throw "fzf returned more than one record's worth of data"
    if buf.size > ask then throw "invalid fzf read count"
    return some (.received buf)
  if let some (w,data) := input then
    let mask := masks.getLastD 0
    if mask &&& 24 != 0 then return some .endInput
    if mask &&& 4 != 0 then
      let part := data.extract pos (pos + 4096)
      let wr : Ret Nat ← liftM (FreeSys.call (PolyOp.mutate (.stream w part none)).toSys hIo)
      -- Closed stdin is normal on cancellation / early selection; still drain and reap.
      if let .err .EPIPE := wr then return some .endInput
      let some n ← observed "could not write to fzf" wr | return none
      if n == 0 || n > part.size then throw "invalid fzf write count"
      return some (.sent n)
  return none

-- Send phase: stop when all bytes are written (or the reader leaves), servicing
-- stdout concurrently. Drain phase: no writer, stop at EOF. Each nonterminal
-- event advances at least one byte, except the one transition to output EOF.
private def phase (r : Fd) (input : Input) : Nat → Nat → Capture → Action Capture
  | budget, pos, out => do
    let done : Bool := match input with
      | some (_,data) => pos >= data.size
      | none => out.eof
    if done then return out
    match budget with
    | 0 => throw "fzf exceeded the transfer bound"
    | k+1 =>
      match ← progress (nextEvent r input pos out) 9 with
      | .endInput => return out
      | .sent n => phase r input k (pos+n) out
      | .received buf =>
        let out' : Capture := if buf.isEmpty then {out with eof := true} else
          { room := out.room - buf.size, rev := buf.data.toList.reverseAux out.rev }
        phase r input k pos out'

private def closeFd (fd : Fd) : Sys Unit := do
  let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
  return ()

-- Takes ownership of exactly the two parent ends. Closing w before the drain
-- matters: a filter can require EOF before returning even its first output byte.
private def exchange (w r : Fd) (data : ByteArray) (cap : Nat) : Sys (Except String Bytes) := do
  let sent ← (phase r (some (w,data)) (data.size + cap + 1) 0 {room := cap}).run
  closeFd w
  let got ← match sent with
    | .error e => pure (.error e)
    | .ok out => (phase r none (out.room + 1) 0 out).run
  closeFd r
  return got.map Capture.rev

private def requireOk {α : Type} (what : String) (op : Sys (Ret α)) : Action α :=
  .mk do return checked what (← interrupted op 8)

private def openPipe (name : String) : Sys (Except String (Fd × Fd)) :=
  (requireOk ("could not create fzf " ++ name ++ " pipe")
    (FreeSys.call (PolyOp.acquire (.pipe false true)).toSys hIo)).run

private def startChild (editing : Bool) (ctx : Context) (program : String) (ir iw outr outw : Fd) : Action Fd := do
  -- Keep both child ends blocking. Setting O_NONBLOCK on just the parent ends
  -- avoids a race between ppoll readiness and the following I/O operation.
  let _ ← requireOk "could not configure fzf stdin pipe"
    (FreeSys.call (PolyOp.setAttr (.nonblock iw true)).toSys hIo)
  let _ ← requireOk "could not configure fzf stdout pipe"
    (FreeSys.call (PolyOp.setAttr (.nonblock outr true)).toSys hIo)
  let keepErr := ![ir,iw,outr,outw].contains 2
  requireOk "could not start fzf"
    (FreeSys.call (PolyOp.acquire (.spawnChild (fzfSpec editing ctx program ir outw keepErr))).toSys hProc)

private def reap (child : Fd) : Action ExitStatus :=
  progress (do
    let r : Ret (Option ChildReap) ← liftM
      (FreeSys.call (PolyOp.observe (.childReap child false)).toSys hProc)
    let st ← observed "could not wait for fzf" r
    return st.join.map ChildReap.status) 9

private def abortChild (child : Fd) : Sys Unit := do
  -- The process group is shared with the tty owner; never signal the group.
  let _ ← interrupted (FreeSys.call (PolyOp.mutate (.signalChild child 9 false)).toSys hProc) 8
  let _ ← (reap child).run
  return ()

private def collect (editing : Bool) (child iw outr : Fd) (choices : List String) :
    Sys (Except String (Option (String × String))) := do
  let gather : Action (Bytes × ExitStatus) := do
    let rev ← ExceptT.mk (exchange iw outr (framed choices) (recordBound choices + (if editing then 16 else 0)))
    let status ← reap child
    return (rev,status)
  match ← gather.run with
  | .error e =>
    abortChild child
    return .error e
  | .ok (rev,status) =>
    match status with
    | .exited 0 => return selected editing choices rev
    | .exited 1 | .exited 130 | .signaled 2 => return .ok none
    | .exited n => return .error ("fzf exited with status " ++ toString n)
    | .signaled n => return .error ("fzf was terminated by signal " ++ toString n)

/-- Give fzf NUL-framed records in their original order. Return a whole,
    unmodified input record, or none for cancellation/no match. Never invoke a shell. -/
private def choose (editing : Bool) (ctx : Context) (program : String) (choices : List String) :
    Sys (Except String (Option (String × String))) := do
  if choices.isEmpty then return .ok none
  if choices.any (fun s => s.contains '\x00') then return .error "fzf record contains a NUL byte"
  match ← openPipe "stdin" with
  | .error e => return .error e
  | .ok (ir,iw) =>
    match ← openPipe "stdout" with
    | .error e =>
      closeFd ir
      closeFd iw
      return .error e
    | .ok (outr,outw) =>
      let started ← (startChild editing ctx program ir iw outr outw).run
      closeFd ir
      closeFd outw
      match started with
      | .error e =>
        closeFd iw
        closeFd outr
        return .error e
      | .ok child =>
        let result ← collect editing child iw outr choices
        closeFd child
        return result

def pick (ctx : Context) (program : String) (choices : List String) :
    Sys (Except String (Option String)) := do
  return (← choose false ctx program choices).map (Option.map Prod.snd)

def editPick (ctx : Context) (program : String) (choices : List String) :
    Sys (Except String (Option (String × String))) := choose true ctx program choices

end Zox.Picker

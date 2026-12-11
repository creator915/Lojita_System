import LuaVM.Types
import LuaVM.ProcCmd
import LuaVM.ProcFds
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
namespace LuaVM.ProcHost
open LuaVM.Types LuaVM.ProcCmd LuaVM.ProcFds LojitaCtx.Posix

def limit : Nat := 8388608
private def blockSize : Nat := 32768

inductive Drain where
  | stdout (fd errFd : Fd)
  | stderr (fd : Fd)

def Drain.fd : Drain → Fd | .stdout f _ | .stderr f => f

inductive Phase where
  | result (r : ProcResult)
  | setup (p : Plan) (input : Option String)
  | fill (p : Plan) (ports : Ports) (tail : String.Slice) (offset : Nat)
  | launch (p : Plan) (ports : Ports)
  | waiting (child outFd errFd : Fd) (ticks : Nat)
  | stopping (child outFd errFd : Fd) (why : String)
  | reaping (child outFd errFd : Fd) (why : String)
  | reading (d : Drain) (r : ProcResult) (offset : Nat) (revChunks : List String)

private abbrev Round := F (Sum Phase ProcResult)

private def failure (code : Nat) (why : String) : ProcResult :=
  {code, err := "process: " ++ why ++ "\n"}

private def osFailure (e : Errno) (step : String) (code : Nat := 125) :=
  failure code (step ++ " (errno " ++ toString e.code ++ ")")

private def note (r : ProcResult) (why : String) : ProcResult :=
  {r with code := if r.code == 0 && !r.signal then 125 else r.code,
          err := r.err ++ "process: " ++ why ++ "\n"}

private def pause : F Unit := do
  let _ ← FreeSys.call (PolyOp.await (.sleep 20000000)).toSys hClock
  return ()

private def sizeOK (fd : Fd) : F Bool := do
  match ← attempt (FreeSys.call (PolyOp.getAttr (.stat (.fd fd))).toSys hIo) 8 with
  | .ok st => return st.size <= limit
  | .error _ => return false

private def beginDrain (child o e : Fd) (r : ProcResult) : Round := do
  release child
  return .inl (.reading (.stdout o e) r 0 [])

private def statusOf (info : ChildReap) : ProcResult :=
  match info.status with | .exited c => {code := c} | .signaled n => {code := n, signal := true}

private def waitMore (child o e ticks : Nat) : Round := do
  if ticks == 0 then return .inl (.stopping child o e "time limit")
  if !(← sizeOK o) || !(← sizeOK e) then return .inl (.stopping child o e "capture limit or stat error")
  pause
  return .inl (.waiting child o e (ticks-1))

private def waitRound (child o e ticks : Nat) : Round := do
  match ← FreeSys.call (PolyOp.observe (.childReap child true)).toSys hProc with
  | .ok (some info) => beginDrain child o e (statusOf info)
  | .ok none | .err .EINTR | .wouldBlock _ => waitMore child o e ticks
  | .err .ECHILD | .err .EBADF => beginDrain child o e (failure 125 "no waitable child")
  | .err err => return .inl (.stopping child o e ("wait error " ++ toString err.code))

private def reapRound (child o e : Nat) (why : String) : Round := do
  match ← FreeSys.call (PolyOp.observe (.childReap child false)).toSys hProc with
  | .ok (some info) => beginDrain child o e (note (statusOf info) why)
  | .err .ECHILD | .err .EBADF => beginDrain child o e (failure 125 (why ++ "; no waitable child"))
  | .ok none | .wouldBlock _ | .err .EINTR => pause; return .inl (.reaping child o e why)
  | .err _ => pause; return .inl (.stopping child o e why)

private def finishStream (d : Drain) (r : ProcResult) (chunks : List String) : Round := do
  let data := String.join chunks.reverse
  release d.fd
  match d with
  | .stdout _ e => return .inl (.reading (.stderr e) {r with out := data} 0 [])
  | .stderr _ => return .inr {r with err := data ++ r.err}

-- Positioned reads begin at byte zero even though the child advanced the shared
-- open file description. Neither output stream can block the child on a pipe.
private def readRound (d : Drain) (r : ProcResult) (off : Nat) (chunks : List String) : Round := do
  let n := min blockSize (limit - off + 1)
  match ← attempt (FreeSys.call (PolyOp.observe (.stream d.fd n (some off))).toSys hIo) 8 with
  | .error err => finishStream d (note r ("capture read errno " ++ toString err.code)) chunks
  | .ok bs =>
    if bs.size == 0 then return ← finishStream d r chunks
    if bs.size > n then return ← finishStream d (note r "invalid capture read count") chunks
    if bs.size > limit - off then
      let chunk := byteText ((bs.extract 0 (limit-off)).data.toList)
      return ← finishStream d (note r "capture truncated") (chunk :: chunks)
    return .inl (.reading d r (off+bs.size) (byteText bs.data.toList :: chunks))

private def step : Phase → Round
  | .result r => pure (.inr r)
  | .setup p data => do
    match ← prepare p data.isSome with
    | .error e => return .inr (osFailure e "preparing streams")
    | .ok ports =>
      match data with
      | some s =>
        if ports.input == ports.inBase then return .inl (.fill p ports s.toSlice 0)
        else return .inl (.launch p ports)
      | none => return .inl (.launch p ports)
  | .fill p ports rest off => do
    if rest.isEmpty then return .inl (.launch p ports)
    let bytes := (textBytes (rest.take blockSize).toString).toByteArray
    -- pwrite leaves the child input cursor at zero.
    match ← attempt (FreeSys.call (PolyOp.mutate (.stream ports.inBase bytes (some off))).toSys hIo) 8 with
    | .ok count =>
      let n : Nat := count
      if n > 0 && n <= bytes.size then return .inl (.fill p ports (rest.drop n) (off+n))
      releaseAll ports.all
      return .inr (failure 125 "invalid input write count")
    | .error e => releaseAll ports.all; return .inr (osFailure e "staging input")
  | .launch p ports => do
    match ← spawn p ports with
    | .error e =>
      releaseAll ports.all
      let code := if e == .ENOENT then 127 else if e == .EACCES || e.code == 8 then 126 else 125
      return .inr (osFailure e "starting utility" code)
    | .ok child =>
      releaseAll ports.dropAfterSpawn
      return .inl (.waiting child ports.outCap ports.errCap 500)
  | .waiting c o e ticks => waitRound c o e ticks
  | .stopping c o e why => do
    match ← FreeSys.call (PolyOp.mutate (.signalChild c 9 true)).toSys hProc with
    | .err .EINTR => return .inl (.stopping c o e why)
    | _ => return .inl (.reaping c o e why)
  | .reaping c o e why => reapRound c o e why
  | .reading d r off chunks => readRound d r off chunks

def app (rq : ProcReq) (env : List (String × String)) : PosixMachine CoreCaps Phase ProcResult :=
  let init := match plan rq.cmd env with
    | .error (code,msg) => Phase.result (failure code msg)
    | .ok p =>
      if (rq.input.map String.length).getD 0 > limit then .result (failure 125 "input too large")
      else .setup p rq.input
  ⟨init,step⟩

end LuaVM.ProcHost

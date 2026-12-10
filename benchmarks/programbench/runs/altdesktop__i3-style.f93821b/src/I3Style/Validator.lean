import I3Style.Platform
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Posix.Program
import LojitaCtx.Io.BufferState
import LojitaCtx.Io.Buf
import LojitaCtx.Oracle.PosixFunctor
namespace I3Style.Validator

open I3Style.Platform LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle

inductive Command where
  | check (path : String)
  | reload
  deriving Inhabited

def Command.name : Command → String
  | .check _ => "i3"
  | .reload => "i3-msg"

def Command.argv : Command → List String
  | .check p => ["i3", "-C", "-c", p]
  | .reload => ["i3-msg", "reload"]

def Command.context : Command → String
  | .check p => "Could not validate config with `i3 -C -c " ++ p ++ "` (is i3 in the PATH?) "
  | .reload => "Could not reload config with `i3-msg reload` (is i3-msg in the PATH?) "

/-- Only the executable name is searched in PATH; file paths stay separate argv entries. -/
def findProgram (name : String) : List String → Errno → Free (Result String)
  | [], e => pure (.error (osError e))
  | dir :: rest, e => do
    let p := join dir name
    match ← FreeSys.call (PolyOp.getAttr (.access none (b p) 1 true)).toSys hFs with
    | .ok () =>
      if ← regular p then return .ok p
      else findProgram name rest .EACCES
    | .err .EACCES => findProgram name rest .EACCES
    | .err .ENOENT | .err .ENOTDIR => findProgram name rest e
    | .err reason => return .error (osError reason)
    | .wouldBlock _ => return .error (osError .EAGAIN)

def start (env : Env) (cmd : Command) : Free (Result (Fd × Fd)) := do
  match ← findProgram cmd.name env.path .ENOENT with
  | .error msg => return .error msg
  | .ok prog =>
    match asResult (← FreeSys.call (PolyOp.acquire (.pipe false true)).toSys hIo) with
    | .error e => return .error e
    | .ok (rd, wr) =>
      let nr ← FreeSys.call (PolyOp.acquire (.openFile none (b "/dev/null")
        { access := .readOnly, cloexec := true } 0)).toSys hFs
      match asResult nr with
      | .error e =>
        close wr
        close rd
        return .error e
      | .ok nullfd =>
        let spec : SpawnSpec := {
          program := b prog, argv := cmd.argv.map b,
          fdMap := [(nullfd, 0), (wr, 1), (wr, 2)]
        }
        let cr ← FreeSys.call (PolyOp.acquire (.spawnChild spec)).toSys hProc
        close wr
        close nullfd
        match asResult cr with
        | .ok child => return .ok (child, rd)
        | .error e =>
          close rd
          return .error e

/-- Blocking reap; restart a wait interrupted by a signal. Close the pidfd afterwards. -/
def reap (cfd : Fd) : Machine Unit (Result ExitStatus) :=
  ⟨(), fun _ => do
    let r ← FreeSys.call (PolyOp.observe (.childReap cfd false)).toSys hProc
    match r with
    | .err .EINTR | .ok none => return .inl ()
    | _ =>
      close cfd
      match asResult r with
      | .ok (some child) => return .inr (.ok child.status)
      | .ok none => return .inr (.error (osError .ECHILD))
      | .error e => return .inr (.error e)⟩

def run (env : Env) (cmd : Command) :=
  (PosixMachine.ofFree (start env cmd)).bind fun
  | .error e => PosixMachine.doneOr (.inl (Except.error (cmd.context ++ e) : Result Unit))
  | .ok (cfd, rd) => PosixMachine.doneOr <| .inr <|
      (readAll hIo { fd := rd }).bind fun (r, _) =>
      (PosixMachine.ofFree (close rd)).andThen <|
        (reap cfd).map fun rc => do
          let status ← rc
          let out ← asResult r
          match status with
          | .exited 0 => return ()
          | _ =>
            let message := (str out).trimAsciiEnd.toString
            if !message.isEmpty then .error message else
              match cmd with
              | .check p => .error ("Invalid i3 config: " ++ p)
              | .reload => .error "Could not reload i3 config"

/-- Create a fresh private file. Even if entropy is unavailable or two invocations
choose the same name, O_EXCL prevents either from touching an existing file. -/
def createTemp (dir : String) (nonce : Nat) : Machine Nat (Result (String × Fd)) :=
  ⟨0, fun i => do
    let path := join dir (".i3-style-" ++ toString nonce ++ "-" ++ toString i ++ ".config")
    let r ← FreeSys.call (PolyOp.acquire (.openFile none (b path)
       {access := .writeOnly, create := true, excl := true, nofollow := true, cloexec := true} 0o600)).toSys hFs
    match r with
    | .err .EEXIST => return .inl (i+1)
    | _ => return .inr ((asResult r).map fun fd => (path, fd))⟩

def nonce : Free Nat := do
  match ← FreeSys.call (PolyOp.observe (.entropy 8)).toSys hClock with
  | .ok xs => return xs.data.foldl (fun n x => n * 256 + x.toNat) 0
  | _ => return 0

def stage (dir text : String) :=
  (PosixMachine.ofFree nonce).bind fun n =>
  (createTemp dir n).bind fun
  | .error e => PosixMachine.doneOr (.inl (Except.error e : Result String))
  | .ok (path, fd) => PosixMachine.doneOr <| .inr <|
    (writeAll hIo { fd, remaining := b text }).bind fun (w, _) =>
    PosixMachine.ofFree do
      let c ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
      match asResult w, asResult c with
      | .ok (), .ok () => return .ok path
      | .error e, _ | _, .error e =>
        let _ ← unlink path
        return .error e

end I3Style.Validator

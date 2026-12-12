import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.ExtTypes
import Env.Types
import Env.Config
import Env.Rc
namespace Env.Proc
open LojitaCtx.Posix Env.Types
open Env.Config

def resolve (env : Vars) (cwd name : String) : Sys (Option String) := do
  let paths := if name.contains '/' then [cwd] else (getv env "PATH").splitOn ":"
  for d in paths do
    let p := absPath (absPath cwd d) name
    let .ok st ← stat p | continue
    if st.kind = .regular && st.mode &&& 0o111 != 0 then return some p
  return none

def child (env : Vars) (cwd program : String) (argv : List String) (stdout : Fd := 1) : Sys (Except String UInt32) := do
  let spec : SpawnSpec := {
    program := b program
    argv := argv.map b
    cwd := some (b cwd)
    envOverride := some (env.map (fun (k,v) => (b k,b v)))
    fdMap := [(0,0),(stdout,1),(2,2)]
  }
  let res ← FreeSys.call (PolyOp.acquire (.spawnChild spec)).toSys hProc
  match res with
  | .err e => return .error ("fork/exec " ++ program ++ ": " ++ errMsg e)
  | .ok fd =>
    let r ← FreeSys.call (PolyOp.observe (.childReap fd false)).toSys hProc
    close fd
    match r with
    | .ok (some {status := .exited x, ..}) => return .ok (UInt32.ofNat x)
    | .ok (some {status := .signaled sig, ..}) => return .ok (UInt32.ofNat (128+sig))
    | _ => return .ok 1
  | _ => return .ok 1

-- Refuse plain text executables without an interpreter marker instead of
-- relying on an execvp fallback.
def executableHeader (path : String) : Sys Bool := do
  let .ok fd ← FreeSys.call (PolyOp.acquire (.openFile none (b path) {cloexec := true} 0)).toSys hFs | return true
  let header ← FreeSys.call (PolyOp.observe (.stream fd 4 none)).toSys hIo
  close fd
  let .ok raw := header | return true
  match (ByteArray.data raw).toList with
  | 35::33::_ | [127,69,76,70] => return true
  | _ => return false

def execute (cwd : String) (env : Vars) (argv : List String) : Sys UInt32 := do
  let cmd :: _ := argv | fail "missing COMMAND argument"
  let some path ← resolve env cwd cmd |
    fail ("command '" ++ cmd ++ "' not found on PATH '" ++ getv env "PATH" ++ "'")
  if !(← executableHeader path) then return ← fail "exec format error"
  let program := if cmd.contains '/' then cmd else path
  match ← child env cwd program argv with
  | .ok n => return n
  | .error e => fail e

-- Parse arguments as a vector, never as a command string for a shell.
def splitWords (s : String) : List String := Id.run do
  let mut q := none
  let mut a := ""
  let mut escape := false
  let mut args := []
  let mut active := false
  for c in s.toList do
    if escape then
      escape := false
      a := a.push c
    else if c == '\\' && q != some '\'' then escape := true
    else if q == some c then q := none
    else if (c == '"' || c == '\'') && q.isNone then
      q := some c
      active := true
    else if q.isNone && c.isWhitespace then
      if active then args := a :: args
      active := false
      a := ""
    else
      a := a.push c
      active := true
  if active then args := a :: args
  return args.reverse

def edit (c : Context) (args : List String) : Sys UInt32 := do
  let mut path := args.headD ""
  if path == "" then
    let some p ← Rc.findRc c c.cwd |
      return ← fail ".envrc or .env not found. Use `direnv edit .` to create a new .envrc in the current directory"
    path := p
  else if ← isDir path then
    let dest := absPath (absPath c.cwd path) ".envrc"
    path := if path.startsWith "/" then dest else Rc.relative c.cwd dest
  let old ← stat path
  let editor := getv c.env "EDITOR"
  let name :: rest := splitWords editor | do
    logMsg c "$EDITOR not found." true
    fail "could not find a default editor in the PATH"
  let some prog ← resolve c.env c.cwd name | do
    emit 2 (c.bash ++ ": line 1: " ++ name ++ ": command not found\n")
    fail "exit status 127"
  match ← child c.env c.cwd prog (name :: rest ++ [path]) with
  | .error e => return ← fail e
  | .ok code =>
    if code != 0 then return ← fail ("exit status " ++ toString code)
  let .ok st ← stat path | return 0
  if let .ok before := old then
    if st.mtimeNs == before.mtimeNs then return 0
  let some rc ← Rc.readRc c (absPath c.cwd path) | return 0
  Rc.updatePermission c rc true

end Env.Proc

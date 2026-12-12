import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import LojitaCtx.Oracle.PosixFunctor
import Ownership.PosixFunctor
import Ts.Types
import Ts.Host
import Ts.Build
namespace Ts.Compiler
open Ts.Types Ts.Host LojitaCtx.Posix LojitaCtx.Oracle LojitaCtx.Io

def hNet : .netCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.head _)))
def hProc : .procCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

def closeFd (fd : Fd) := FreeSys.call (PolyOp.release (.fd fd)).toSys hIo

structure Job where
  args : List String
  name : String
  dst : String
  verbose : Bool
  definesSymbol : Bool

def plan (c : Ctx) : Option Job := do
  guard (c.cmd == "build" && !c.has "wasm")
  let src := join (c.abs (c.paths.headD "")) "src"
  let parser := join src "parser.c"
  let scanner := join src "scanner.c"
  let some text := c.read parser | none
  let raw ← c.read (join src "grammar.json")
  let name ← Build.scanName raw
  let dst := Build.clean c (c.get "output" "parser.so")
  guard (dst.startsWith (c.cwd ++ "/") || dst.startsWith "/tmp/")
  let cc := c.getenv "CC" "cc"
  guard (["cc","gcc","/usr/bin/cc","/usr/bin/gcc","/bin/cc","/bin/gcc"].contains cc)
  let fs := if c.exists scanner then [parser,scanner] else [parser]
  let args := Build.compilerArgs c src dst fs
  let sym := "tree_sitter_" ++ name.replace "-" "_"
  return ⟨args,sym,dst,c.has "verbose",text.contains sym⟩

-- Capture the diagnostics on a dedicated socket. Use direct execve and a
-- fixed compiler environment; no shell interpretation of the file names.
def spawn (j : Job) : FreeSys CoreCaps (Option (Fd × Fd)) := do
  let .ok (rd,wr) ← FreeSys.call (PolyOp.acquire (.socketPair false false true)).toSys hNet | return none
  let env := [(bytes "LC_ALL",bytes "C"),(bytes "PATH",bytes "/usr/bin:/bin")]
  let spec : SpawnSpec := {
    program := bytes "/usr/bin/cc", argv := j.args.map bytes
    fdMap := [(wr,1),(wr,2)], envOverride := some env, newProcessGroup := true }
  let child ← FreeSys.call (PolyOp.acquire (.spawnChild spec)).toSys hProc
  let _ ← closeFd wr
  match child with
  | .ok fd => return some (fd,rd)
  | _ =>
    let _ ← closeFd rd
    return none

def finish (j : Job) (success : Bool) (diag : String) : Out :=
  let log := if j.verbose then "[] " ++ String.intercalate " " j.args ++ "\n\nLC_ALL=C\n" ++
    (if diag != "" then "stderr:" ++ diag ++ "\n" else "") else ""
  let out := if !success then Build.compileError ("Parser compilation failed.\nStdout: \nStderr: " ++ diag)
    else if !j.definesSymbol then Build.compileError ("Failed to load symbol " ++ j.name ++ " from " ++ j.dst ++ " -- dlsym failed")
    else ({} : Out)
  {out with stderr := log ++ out.stderr}

def compile (j : Job) :=
  (FsLib.mkdirP hFs (bytes (Build.parentDir j.dst))).andThen <|
    (PosixMachine.ofFree (spawn j)).bind fun pair =>
      PosixMachine.doneOr (A := Out) <| match pair with
      | none => .inl (Build.compileError enoent)
      | some (fd,rd) => .inr <|
        (readAll hIo {fd := rd}).bind fun (r,_) =>
          PosixMachine.ofFree do
            let reap ← FreeSys.call (PolyOp.observe (.childReap fd false)).toSys hProc
            let _ ← closeFd fd
            let _ ← closeFd rd
            let ok := match reap with | .ok (some {status := .exited 0,..}) => true | _ => false
            return finish j ok (match r with | .ok bs => str bs | _ => "")

end Ts.Compiler

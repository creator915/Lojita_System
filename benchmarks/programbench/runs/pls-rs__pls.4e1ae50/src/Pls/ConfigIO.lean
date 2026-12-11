import Pls.Config
import Pls.Types
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Posix.Program
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
namespace Pls.ConfigIO
open Pls.Types LojitaCtx.Posix LojitaCtx.Io

private def join (dir file : String) : String :=
  if dir.isEmpty || dir == "." then file
  else if dir.endsWith "/" then dir ++ file else dir ++ "/" ++ file

private def readSettings : FreeSys CoreCaps (String × String) := do
  let env ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
  let cd ← FreeSys.call (PolyOp.getAttr .cwd).toSys hFs
  let cwd := match cd with | .ok p => str p | _ => ""
  let vars := match env with | .ok x => x | _ => []
  let get (k : String) := (vars.find? (·.1 == bytes k)).map fun p => str p.2
  let global := (get "PLS_CONFIG").getD (join ((get "HOME").getD "/root") ".pls.yml")
  return (global,cwd)

/-- Absent paths and non-regular files aren't configuration sources. Avoid
blocking on a FIFO even if a file changes after the path-based stat. -/
private def openRegular (file : String) : FreeSys CoreCaps (Ret Fd) := do
  let p := bytes file
  let .ok st ← FreeSys.call (PolyOp.getAttr (.stat (.atPath none p true))).toSys hFs
    | return .err .ENOENT
  if st.kind != .regular then return .err .ENOENT
  let fdResult ← FreeSys.call
    (PolyOp.acquire (.openFile none p {cloexec := true, nonblock := true} 0)).toSys hFs
  match fdResult with
  | .ok fd =>
    let sr ← FreeSys.call (PolyOp.getAttr (.stat (.fd fd))).toSys hIo
    match sr with
    | .ok st' =>
      if st'.kind == .regular then return .ok fd
      else
        let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
        return .err .ENOENT
    | _ =>
      let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
      return .err .ENOENT
  | .err e => return .err e
  | .wouldBlock w => return .wouldBlock w

private def readOne (cwd path : String) :=
  (FsLib.withFd hIo (openRegular path) (fun fd => (readAll hIo {fd}).map Prod.fst)).map
    fun r => Id.run do
      let label := Pls.Config.displayPath cwd path
      let fallback : Except String (List (String × String)) := .ok []
      match r with
      | .ok bs =>
        match String.fromUTF8? bs.toByteArray with
        | some data => return .ok [(label,data)]
        | none => return .error ("stream did not contain valid UTF-8 in " ++ label ++ " YAML file")
      | .err .EACCES => return .error ("Permission denied (os error 13) in " ++ label ++ " YAML file")
      | _ => return fallback

/-- Directory-mode caller: pass the directory itself. Single-file caller:
pass the file's parent directory. A decoding failure is reported once for
that CLI argument, rather than silently presenting a partial listing. -/
def loadAt (global cwd dir : String) (regexError : String → Option String := fun _ => none) :=
  (readOne cwd global).bind fun g =>
    (readOne cwd (join dir ".pls.yml")).map fun l =>
      match g, l with
      | .ok gs, .ok ls => Pls.Config.decode (gs ++ ls) regexError
      | .error e, .error f => .error (e ++ "\n" ++ f)
      | .error e, .ok ls => .error ("\n".intercalate (e :: Pls.Config.sourceErrors ls))
      | .ok gs, .error e => .error ("\n".intercalate (Pls.Config.sourceErrors gs ++ [e]))

def loadFor (dir : String) (regexError : String → Option String := fun _ => none) :=
  (PosixMachine.ofFree readSettings).bind fun (global,cwd) => loadAt global cwd dir regexError

end Pls.ConfigIO

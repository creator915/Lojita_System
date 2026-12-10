import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Posix.Errno
import LojitaCtx.Oracle.PosixFunctor
import Tex.Types
import Tex.Runtime
namespace Tex.Settings

open LojitaCtx.Posix LojitaCtx.Oracle Tex.Types Tex.Runtime

def joinPath (dir name : String) : String :=
  if dir.endsWith "/" then dir ++ name else dir ++ "/" ++ name

private def isFile (s : String) : Action Bool := do
  match ← stat s with
  | .ok st => return st.kind == .regular
  | _ => return false

private def repoPath : List String → Action (Option String)
  | [] => pure none
  | dir :: rest => do
    match ← stat (joinPath dir ".git") with
    | .ok _ =>
      let candidate := joinPath dir "tex-fmt.toml"
      return if ← isFile candidate then some candidate else none
    | _ => repoPath rest

private def ancestors (cwd : String) : List String :=
  let dirs := (cwd.splitOn "/").filter (!·.isEmpty)
  (dirs.foldl (fun xs d => joinPath (xs.headD "/") d :: xs) ["/"])

def discover (o : Opts) : Action (Option String) := do
  if o.noconfig then return none
  if o.config.isSome then return o.config
  let cwd := match ← FreeSys.call (PolyOp.getAttr .cwd).toSys hFs with
    | .ok xs => str xs | _ => "."
  let localName := joinPath cwd "tex-fmt.toml"
  if ← isFile localName then return some localName
  if let some root ← repoPath (ancestors cwd) then return some root
  let env : List (Bytes × Bytes) := match ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv with
    | .ok xs => xs | _ => []
  let envStr (k : String) := ((env.find? (fun p => p.1 == b k)).map (fun p => str p.2)).getD ""
  let home := envStr "HOME"
  let xdg := envStr "XDG_CONFIG_HOME"
  let base := if !xdg.isEmpty && xdg.startsWith "/" then xdg else joinPath home ".config"
  let candidate := joinPath base "tex-fmt/tex-fmt.toml"
  return if ← isFile candidate then some candidate else none

private def unwrap := "called `Result::unwrap()` on an `Err` value: "
private def osReason (e : Errno) : String :=
  let (kind, message) := match e with
    | .ENOENT => ("NotFound", "No such file or directory")
    | .EISDIR => ("IsADirectory", "Is a directory")
    | .ENOTDIR => ("NotADirectory", "Not a directory")
    | .EACCES | .EPERM => ("PermissionDenied", "Permission denied")
    | _ => ("Uncategorized", "I/O error")
  unwrap ++ "Os { code: " ++ toString e.code ++ ", kind: " ++ kind ++ ", message: \"" ++ message ++ "\" }"

private def parseError (pid : Nat) (file detail : String) : Reply :=
  if detail.startsWith "src/config.rs:" then
    let parts := detail.splitOn "\n"
    panicReply pid (parts.headD "src/config.rs:119:9") (String.intercalate "\n" (parts.drop 1))
  else panicReply pid "src/config.rs:119:9" ("Failed to read config file at " ++ file)

def resolve (applyConfig : Opts → String → Except String Opts) (o : Opts) (pid : Nat) :=
  next (PosixMachine.ofFree (discover o)) fun name =>
    PosixMachine.doneOr (A := Except Reply Opts) <| match name with
      | none => .inl (.ok o)
      | some path =>
        .inr <| (readPath path).map fun read =>
          let problem (m : String) := Except.error (panicReply pid "src/config.rs:83:63" m)
          match read with
          | .err e => problem (osReason e)
          | .wouldBlock _ => problem (osReason .EAGAIN)
          | .ok data =>
            match String.fromUTF8? data with
            | none => problem (unwrap ++ "Error { kind: InvalidData, message: \"stream did not contain valid UTF-8\" }")
            | some s =>
              match applyConfig {o with config := some path} s with
              | .ok result => .ok result
              | .error msg => .error (parseError pid path msg)

end Tex.Settings

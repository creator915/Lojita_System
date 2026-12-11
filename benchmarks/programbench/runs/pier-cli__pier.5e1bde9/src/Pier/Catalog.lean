import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import LojitaCtx.Oracle.PosixFunctor
import Pier.Types
import Pier.Host
import Pier.Toml
import Pier.Display
namespace Pier.Catalog
open LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle Pier.Types Pier.Host

def defaults (env : Env) : List String :=
  let home := (env.lookup "HOME").getD ""
  let xdg := ((env.lookup "XDG_CONFIG_HOME").filter (·.startsWith "/")).getD (joinPath home ".config")
  ["pier.toml", joinPath xdg "pier/config.toml", joinPath xdg "pier/config",
    joinPath xdg "pier.toml", joinPath home ".pier.toml", joinPath home ".pier"]

def choosePath (env : Env) (opts : Options) : Sys (Except Report String) := do
  if let some path := opts.file then return .ok path
  let paths := defaults env
  for path in paths do
    if ← existsAt path then return .ok path
  match opts.action with
  | .init => return .ok (paths[1]?.getD "pier.toml")
  | _ => return .error (fail "No default config file found. See help for more info.")

def parent (path : String) : String :=
  let rev := path.toList.reverse.dropWhile (· == '/')
  match rev.dropWhile (· != '/') with
  | [] => ""
  | [_] => "/"
  | _ :: rest => String.ofList rest.reverse

def prepare (env : Env) (opts : Options) : Sys (Except Report String) := do
  let res ← choosePath env opts
  let .ok path := res | return res
  if let .init := opts.action then
    if ← existsAt path then
      return .error (fail ("Cannot initialize config at " ++ path ++ ", file already exists."))
    let dir := parent path
    if path != "" && !(← existsAt dir) then
      match ← FreeSys.call (PolyOp.mutate (.graph (.mkdir none (b dir) 0o777))).toSys hFs with
      | .err e => return .error (fail ("Failed to create directory. " ++ osError e))
      | _ => pure ()
  return .ok path

def decode (path : String) (input : Ret Bytes) : Except Report (String × Config) := do
  let readError := fun e => fail ("Unable to read config from file " ++ path ++ ": " ++ e ++ " ")
  let data ← match input with
    | .ok bs => pure bs
    | .err e => throw (readError (osError e))
    | .wouldBlock _ => throw (readError (osError .EAGAIN))
  let some s := String.fromUTF8? data.toByteArray
    | throw (readError "stream did not contain valid UTF-8")
  match Toml.parse s with
  | .ok cfg => return (path,cfg)
  | .error msg => throw (fail ("Unable to parse toml config from file " ++ path ++ ": " ++ msg))

def load (env : Env) (opts : Options) :=
  (PosixMachine.ofFree (prepare env opts)).bind fun result =>
    PosixMachine.doneOr <| match result with
    | .error r => .inl (.error r)
    | .ok path =>
      match opts.action with
      | .init => .inl (.ok (path,{}))
      | _ => .inr ((FsLib.readFileAll hIo hFs (b path)).map (decode path))

inductive Plan where
  | finish (r : Report)
  | save (newCfg : Config) (message : String)
  | edit (sc : Script) (message : String)
  | run (sc : Script) (args : List String)
  deriving Inhabited

def missing (name : String) : Plan :=
  .finish (fail ("AliasNotFound: No script found by alias " ++ name))

def duplicate (name : String) : Plan :=
  .finish (fail ("AliasAlreadyExists:  " ++ name))

def delete (cfg : Config) (name : String) : Config :=
  {cfg with scripts := cfg.scripts.filter (·.name != name)}

def put (cfg : Config) (sc : Script) : Config :=
  {cfg with scripts := sc :: (delete cfg sc.name).scripts}

def lookup (cfg : Config) (name : String) :=
  cfg.scripts.find? (·.name == name)

def transfer (cfg : Config) (src dest : String) (move force : Bool) : Plan :=
  if !force && (lookup cfg dest).isSome then duplicate dest
  else match lookup cfg src with
    | none => missing src
    | some sc =>
      let next := put (if move then delete cfg src else cfg) {sc with name := dest}
      .save next ((if move then "Move" else "Copy") ++ " from alias " ++ src ++ " to new alias " ++ dest)

def noScripts : Plan :=
  .finish (fail "No scripts exist. Would you like to add a new script?")

def withScript (cfg : Config) (name : String) (f : Script → Plan) : Plan :=
  if cfg.scripts.isEmpty then noScripts
  else match lookup cfg name with
    | none => missing name
    | some sc => f sc

def plan (cfg : Config) : Action → Plan
  | .init =>
    let sc : Script := {name := "hello-pier", command := "echo Hello, Pier!",
                        description := some "This is an example command."}
    .save (put cfg sc) "Added hello-pier"
  | .list opts =>
    if cfg.scripts.isEmpty then noScripts else .finish (Display.render cfg opts)
  | .showScript name => withScript cfg name fun sc => .finish {out := sc.command ++ "\n"}
  | .run name args => withScript cfg name fun sc => .run sc args
  | .add name command description tags force =>
    if !force && (lookup cfg name).isSome then duplicate name
    else
      let sc : Script := { name, command := command.getD "", description, tags }
      if command.isNone then .edit sc ("Added " ++ name) else .save (put cfg sc) ("Added " ++ name)
  | .edit name => withScript cfg name fun sc => .edit sc ("Edited " ++ name)
  | .remove name => withScript cfg name fun _ => .save (delete cfg name) ("Removed " ++ name)
  | .copy src dest => transfer cfg src dest false false
  | .move src dest force => transfer cfg src dest true force

def persist (path : String) (newCfg : Config) (msg : String) :=
  (FsLib.writeFileTrunc hIo hFs (b path) (b (Display.serialize newCfg))).map fun result =>
    let r : Report := match result with
      | .ok _ => {}
      | .err e => fail ("Unable to write config to " ++ path ++ ": " ++ osError e)
      | .wouldBlock _ => fail ("Unable to write config to " ++ path ++ ": " ++ osError .EAGAIN)
    {r with out := msg ++ "\n"}

def editorError (ed : String) :=
  fail ("EditorError: Failed when trying to get input from editor Failed to open " ++
    "\x60" ++ ed ++ "\x60 as a text editor or editor was terminated with errors.")

def invokeEditor (env : Env) (ed path : String) (fd : Fd) (result : WriteResult) : Sys Bool := do
  close fd
  let .ok _ := result.1 | return false
  let .ok child ← spawn env ed [path] 0 1 2 | return false
  return (← reap child) == 0

-- Match the editor's per-process buffer naming, but never overwrite a
-- pre-existing file. Acquisition and close bracket the initial write.
def editorBuffer (dir : String) : Sys (Option (String × Fd)) := do
  let .ok info ← FreeSys.call (PolyOp.getAttr .sysInfo).toSys hEnv | return none
  for i in [:256] do
    let path := joinPath dir ("xvrqt_scrawl_" ++ toString info.pid ++ "_" ++ toString i)
    match ← openPath path {access := .readWrite, create := true, excl := true} with
    | .ok fd => return some (path,fd)
    | .err .EEXIST => continue
    | _ => return none
  return none

def editFile (env : Env) (content : String) :=
  let ed := ((env.lookup "VISUAL").orElse (fun _ => env.lookup "EDITOR")).getD "vi"
  let err : Except Report String := .error (editorError ed)
  (PosixMachine.ofFree (editorBuffer ((env.lookup "TMPDIR").getD "/tmp"))).bind fun opened =>
    PosixMachine.doneOr <| match opened with
    | none => .inl (.error (fail ("EditorError: Failed when trying to get input from editor " ++
        "Could not create a temporary file to serve as a buffer for the editor.")))
    | some (path,fd) =>
      .inr <| (emit fd content).bind fun result =>
        (PosixMachine.ofFree (invokeEditor env ed path fd result)).bind fun success =>
          (FsLib.readFileAll hIo hFs (b path)).bind fun read =>
            PosixMachine.ofFree do
              if success then
                if let .ok bs := read then
                  if let some text := String.fromUTF8? bs.toByteArray then
                    return .ok text
              return err

def update (env : Env) (path : String) (cfg : Config) (p : Plan) :=
  let edited := PosixMachine.doneOr <| match p with
    | .edit sc msg =>
      .inr <| (editFile env sc.command).map fun
        | .ok txt => Plan.save (put cfg {sc with command := txt}) msg
        | .error r => Plan.finish r
    | _ => .inl p
  edited.bind fun next =>
    PosixMachine.doneOr <| match next with
      | .save newCfg msg => .inr (persist path newCfg msg)
      | .finish r => .inl r
      | _ => .inl (fail "Invalid operation")

end Pier.Catalog

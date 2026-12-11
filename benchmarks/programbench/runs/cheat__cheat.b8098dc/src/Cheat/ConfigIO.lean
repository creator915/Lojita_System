import Cheat.Types
import Cheat.Encoding
import Cheat.ConfigDecode
import Cheat.ConfigInit
import Cheat.ConfigInstall
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
namespace Cheat.ConfigIO
open Cheat.Types Cheat.ConfigInit LojitaCtx.Posix

def initOutput (env : Env) (cwd : String) : Act Reply :=
  pure (initReply env cwd)

def loadError (msg : String) : Reply := failMsg ("failed to load config: " ++ msg)

structure Resolved where
  path : String
  isDir : Bool

/-- Resolve each path component *before* cancelling '..': a missing prefix
    or non-directory is not made to exist by lexical simplification. Relative
    symlink targets also remain relative unless a target starts at the root. -/
def resolveWalk : Nat → Resolved → String → Act (Except Errno Resolved)
  | 0, _, _ => pure (.error .ELOOP)
  | fuel+1, initial, p => do
    let mut cur : Resolved := if p.startsWith "/" then ⟨"/",true⟩ else initial
    for seg in p.splitOn "/" do
      if !cur.isDir then return .error .ENOTDIR
      if seg.isEmpty || seg == "." then continue
      let here := cleanPath (joinPath cur.path seg)
      if seg == ".." then
        cur := ⟨here,true⟩
        continue
      match ← statPath here false with
      | .ok st =>
        if st.kind == .symlink then
          match ← FreeSys.call (PolyOp.getAttr (.readlink none (bytes here))).toSys hFs with
          | .ok target =>
            match ← resolveWalk fuel cur (str target) with
            | .ok r => cur := r
            | .error e => return .error e
          | .err e => return .error e
          | _ => return .error .EAGAIN
        else cur := ⟨here,st.kind == .directory⟩
      | .err e => return .error e
      | _ => return .error .EAGAIN
    return .ok cur

-- Match the project-local path before looking at its parent.
private def nearestLocal : Nat → String → Act (Option String)
  | 0, _ => pure none
  | n+1, dir => do
    let localPath := cleanPath (joinPath dir ".cheat")
    if let .ok st ← statPath localPath then
      if st.kind == FileKind.directory then return some localPath
    let parent := parentDir dir
    if parent == dir then return none
    nearestLocal n parent

def resolvePaths (env : Env) (cwd : String) (items : List PathSpec) :
    Act (Except String (List PathSpec)) := do
  let nearest ← nearestLocal (cwd.length+2) cwd
  let specs : List PathSpec := match nearest with
    | some lp => items ++ [{name := "cwd", path := lp}]
    | none => items
  let mut rev := []
  for spec in specs do
    match expandHome env cwd spec.path with
    | .error msg => return .error msg
    | .ok p =>
      match ← resolveWalk 256 ⟨".",true⟩ p with
      | .ok resolved => rev := {spec with path := resolved.path} :: rev
      | .error .ENOENT => putText 2 ("WARNING: cheatpath '" ++ p ++ "' does not exist, skipping\n")
      | .error e => return .error ("failed to resolve symlink: " ++ p ++ ": " ++ errText e)
  return .ok rev.reverse

def validate (env : Env) (c : Config) : Except String Config := do
  let editor := otherwise (trim (envVal env "VISUAL")) (otherwise (trim (envVal env "EDITOR")) (trim c.editor))
  if editor.isEmpty then throw "no editor set"
  if c.paths.isEmpty then throw "config error: no cheatpaths specified"
  let mut names : List String := []
  let mut dirs : List String := []
  for spec in c.paths do
    if spec.name.isEmpty then throw "config error: cheatpath name cannot be empty"
    if names.contains spec.name then throw ("config error: cheatpath name is not unique: " ++ spec.name)
    if dirs.contains spec.path then throw ("config error: cheatpath path is not unique: " ++ spec.path)
    names := spec.name :: names
    dirs := spec.path :: dirs
  let formatter := otherwise c.formatter "terminal"
  if !["terminal","terminal256","terminal16m"].contains formatter then
    throw ("config error: formatter is invalid: " ++ formatter)
  return {c with editor, formatter, style := otherwise c.style "bw", pager := trim c.pager}

def findFile : List String → Act (Option (String × FileKind))
  | [] => pure none
  | p :: ps => do
    match ← statPath p with
    | .ok st => return some (p,st.kind)
    | _ => findFile ps

def loadMode (interactive : Bool) (env : Env) (cwd : String) : Act (Except Reply Config) := do
  match configPaths env cwd with
  | .error msg => return .error (loadError msg)
  | .ok ps =>
    let some (p,kind) ← findFile ps
      | if interactive then return .error (← Cheat.ConfigInstall.installer env (ps.head?.getD ""))
         else return .error {}
    if kind == .directory then
      return .error (loadError ("could not read config file: read " ++ p ++ ": is a directory"))
    match ← readFile p with
    | .err e => return .error (loadError ("could not read config file: open " ++ p ++ ": " ++ errText e))
    | .wouldBlock _ => return .error (loadError ("could not read config file: read " ++ p ++ ": resource temporarily unavailable"))
    | .ok data =>
      match Encoding.yamlText data with
      | .error why => return .error (loadError ("could not unmarshal yaml: yaml: " ++ why))
      | .ok contents =>
        match Cheat.ConfigDecode.decode contents p with
        | .error msg => return .error (loadError ("could not unmarshal yaml: " ++ msg))
        | .ok c =>
          match ← resolvePaths env cwd c.paths with
          | .error msg => return .error (loadError msg)
          | .ok paths => return (validate env {c with paths}).mapError loadError

def load := loadMode true

end Cheat.ConfigIO

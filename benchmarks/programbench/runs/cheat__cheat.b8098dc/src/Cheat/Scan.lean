import Cheat.Types
import Cheat.Frontmatter
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Program
namespace Cheat.Scan
open Cheat.Types LojitaCtx.Posix

private def problem (why : String) : Reply :=
  failMsg ("failed to list cheatsheets: failed to load cheatsheets: " ++ why)

private def walkProblem (op file : String) (e : Errno) : Reply :=
  problem ("failed to walk path: " ++ op ++ " " ++ file ++ ": " ++ errText e)

private def sheetProblem (title file why : String) : Reply :=
  problem ("failed to load sheet: " ++ title ++ ", path: " ++ file ++ ", err: " ++ why)

private def readProblem (title file : String) (e : Errno) : Reply :=
  let op := if e == .EISDIR then "read" else "open"
  sheetProblem title file ("failed to read file: " ++ file ++ ", " ++ op ++ " " ++ file ++ ": " ++ errText e)

/-- The title is the file name with the configured root prefix and a leading
    slash removed. Preserve relative paths in .file (do not absolutize). -/
def titleOf (root file : String) : String :=
  ((file.dropPrefix root).toString.dropPrefix "/").toString

def makeSheet (path : PathSpec) (file raw : String) : Except Reply Sheet := do
  let title := titleOf (cleanPath path.path) file
  match Cheat.Frontmatter.parse raw with
  | .error msg =>
    throw (sheetProblem title file ("failed to parse front-matter: " ++ msg))
  | .ok (md, body) =>
    return {
      title, file, origin := path, body, raw
      tags := (path.tags ++ md.tags).mergeSort
      syntaxName := md.syntaxName
    }

private def openSheet (p : PathSpec) (file : String) : Act (Except Reply Sheet) := do
  let title := titleOf (cleanPath p.path) file
  match ← readFile file with
  | .ok b => return makeSheet p file (str b)
  | .err e => return .error (readProblem title file e)
  | .wouldBlock _ => return .error (readProblem title file .EIO)

private abbrev WalkItem := String × Option FileKind

private def kindOf (file : String) (hint : Option FileKind) : Act (Ret FileKind) := do
  if let some k := hint then return .ok k
  return (← statPath file).map (·.kind)

/-- Use directory-entry types, just as an lstat-based lexical walk does.
    Even without search permission on a listed directory, readdir describes
    its children. Open a regular file itself to detect read permission errors. -/
private def walk (p : PathSpec) :
    Nat → List WalkItem → List Sheet → Act (Except Reply (List Sheet))
  | _, [], acc => return .ok acc
  | 0, _::_, _ => return .error (problem "failed to walk path: too many entries")
  | n+1, (file,hint)::todo, acc => do
    let root := cleanPath p.path
    let title := titleOf root file
    let base := (file.splitOn "/").getLastD ""
    match ← kindOf file hint with
    | .err e => return .error (walkProblem "lstat" file e)
    | .wouldBlock _ => return .error (walkProblem "lstat" file .EIO)
    | .ok kind =>
      if kind == .directory then
        if base == ".git" then return ← walk p n todo acc
        match ← readDir file with
        | .err e => return .error (walkProblem "open" file e)
        | .wouldBlock _ => return .error (walkProblem "open" file .EIO)
        | .ok ents =>
          let entries := (ents.map (fun e => (str e.name, e.kind))).mergeSort (fun a b => a.1 <= b.1)
          let todo' := entries.foldr (fun (name,k) xs => (cleanPath (joinPath file name), some k) :: xs) todo
          return ← walk p n todo' acc
      if base.contains '.' then return ← walk p n todo acc
      if kind == .symlink then
        match ← statPath file with
        | .err e => return .error (readProblem title file e)
        | .wouldBlock _ => return .error (readProblem title file .EIO)
        | .ok target =>
          if target.kind == .directory then return .error (readProblem title file .EISDIR)
          -- Sheet files are ordinary text files; don't block on special devices.
          if target.kind != .regular then return ← walk p n todo acc
      else if kind != .regular then return ← walk p n todo acc
      match ← openSheet p file with
      | .error e => return .error e
      | .ok s => walk p n todo (s::acc)

private def collect (acc : List Sheet) : List PathSpec → Act (Except Reply (List Sheet))
  | [] => return .ok (acc.reverse.mergeSort (fun a b => a.title <= b.title))
  | p::ps => do
    match ← walk p 16777216 [(cleanPath p.path, none)] acc with
    | .error e => return .error e
    | .ok acc' => collect acc' ps

/-- Usually config validation has already dropped missing roots. For direct
    callers, produce the same missing-root warnings before walking. -/
private def existing : List PathSpec → Act (List PathSpec × List String)
  | [] => return ([], [])
  | p::ps => do
    let st ← statPath (cleanPath p.path)
    let (rest,warns) ← existing ps
    match st with
    | .err .ENOENT =>
      return (rest, ("WARNING: cheatpath '" ++ p.path ++ "' does not exist, skipping\n") :: warns)
    | _ => return (p::rest, warns)

/-- Eagerly load every eligible sheet on the selected paths. Ordering is by
    title, stable in configuration order on duplicate titles. Replies on
    failure include the command-level prefix and terminating newline. -/
def load (paths : List PathSpec) : Act (Except Reply (List Sheet)) := do
  let (roots,warnings) ← existing paths
  if !warnings.isEmpty then
    if roots.isEmpty then
      return .error (failMsg (String.join warnings ++ "failed to load config: config error: no cheatpaths specified"))
    putText 2 (String.join warnings)
  collect [] roots

end Cheat.Scan

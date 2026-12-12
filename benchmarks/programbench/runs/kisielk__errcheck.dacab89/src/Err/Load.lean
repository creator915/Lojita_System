import Err.Types
import Err.Eff
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.Types
import LojitaCtx.Io.FsLib
namespace Err.Load
open Err.Types Err.Eff LojitaCtx.Posix LojitaCtx.Io

structure Pkg where
  id : String
  path : String
  name : String
  dir : String
  forTest : String
  dep : Bool
  files : List String
  imports : List String
  stack : List String
  pos : String
  err : String
  deriving Repr, Inhabited

def relative (cwd path : String) : String := Id.run do
  if path.startsWith (cwd ++ "/") then return (path.drop (cwd.length+1)).toString
  if !path.startsWith "/" then return path
  let start := cwd.splitOn "/"
  let target := path.splitOn "/"
  let mut common := 0
  for x in start, y in target do
    if x != y then break
    common := common+1
  return String.intercalate "/" (List.replicate (start.length - common) ".." ++ target.drop common)

def absolute (dir path : String) : String :=
  if path.startsWith "/" then path else dir ++ "/" ++ (path.dropPrefix "./").toString

def cleanPath (id : String) := (id.splitOn " [").headD id

def failOut (msg : String) : Output := {code := 2, err := msg ++ "\n"}

def failure (msg : String) : Output :=
  failOut ("error: failed to check packages: " ++ msg)

def loadError (pkg : String) (errors : List String) : Output :=
  failure ("errors while loading package " ++ pkg ++ ": [" ++ String.intercalate " " errors ++ "]")

def readExcludes (path : String) :=
  branch <| if path.isEmpty then .inl (.ok ([] : List String) : Except Output (List String))
  else .inr <| (FsLib.readFileAll hIo hFs (b path)).map fun r =>
    let bad := fun s => Except.error (failOut ("Could not read exclude file: " ++ s))
    match r with
    | .ok bs =>
      let lines := (str bs).splitOn "\n"
      if lines.any (fun l => l.utf8ByteSize >= 65536) then bad "bufio.Scanner: token too long"
      else .ok <| (lines.map fun l => (l.dropSuffix "\r").toString).filter fun l =>
        !l.isEmpty && !l.startsWith "//"
    | .err .EISDIR => bad ("read " ++ path ++ ": is a directory")
    | .err .EACCES => bad ("open " ++ path ++ ": permission denied")
    | .err .ENOTDIR => bad ("open " ++ path ++ ": not a directory")
    | _ => bad ("open " ++ path ++ ": no such file or directory")

-- Go list handles the installed toolchain's module resolution, target platform,
-- build constraints, file selection, and compilation diagnostics. Only metadata
-- crosses this boundary. Signatures and call sites are recovered from Go source.
def recordSep := "\x1e"
def fieldSep := "\x1f"
def template := recordSep ++ String.intercalate fieldSep [
  "{{.ImportPath}}", "{{.Name}}", "{{.Dir}}", "{{.ForTest}}", "{{.DepOnly}}",
  "{{join .GoFiles \"\\x1d\"}}{{range .CgoFiles}}{{printf \"\\x1d%s\" .}}{{end}}",
  "{{join .Imports \"\\x1d\"}}", "{{with .Error}}{{join .ImportStack \"\\x1d\"}}{{end}}",
  "{{with .Error}}{{.Pos}}{{end}}",
  "{{with .Error}}{{.Err}}{{end}}"]

def parseRow (row : String) : Option Pkg := do
  let id :: name :: dir :: ft :: dep :: fs :: im :: stack :: pos :: tail := row.splitOn fieldSep | none
  let split := fun (s : String) => (s.splitOn "\x1d").filter (!·.isEmpty)
  let files := ((split fs).filter (·.endsWith ".go")).map (absolute dir)
  return {id, name, path := cleanPath id, dir, forTest := ft, dep := dep == "true",
          files, imports := (split im).map cleanPath, stack := split stack, pos,
          err := (String.intercalate fieldSep tail).trimAscii.toString}

def parseList (rc : Nat) (out : String) : Except Output (List Pkg) :=
  if rc == 0 then .ok <| ((out.splitOn recordSep).drop 1).filterMap parseRow
  else if out.contains "go.mod file not found in current directory" ||
      out.startsWith "go: -tags space-separated list contains comma" then .ok []
  else if out.startsWith "stat " || out.startsWith "named files " then
    .error <| loadError "command-line-arguments" ["-: " ++ out.trimAscii.toString]
  else .error <| failure ("err: exit status " ++ toString rc ++ ": stderr: " ++ out)

def listArgs (fl : Flags) : Except Output (List String × List String) := do
  let mut args := []
  let mut fileQueries := []
  for a in fl.args do
    if a.startsWith "file=" then
      let s := (a.drop 5).toString
      let d := String.intercalate "/" ((s.splitOn "/").dropLast)
      args := (if d.isEmpty then "." else if d.startsWith "/" || d.startsWith "." then d else "./" ++ d) :: args
      fileQueries := s :: fileQueries
    else if a.startsWith "pattern=" then args := (a.drop 8).toString :: args
    else if a.contains '=' && ((a.splitOn "=").headD "").toList.all Char.isAlpha then
      throw <| failure ("invalid query type \"" ++ (a.splitOn "=").headD "" ++ "\" in query pattern \"" ++ a ++ "\"")
    else args := a :: args
  let flags := (if fl.ignoretests then [] else ["-test"]) ++
    (if fl.mod == "" then [] else ["-mod=" ++ fl.mod]) ++
    (if fl.tags.isEmpty then [] else ["-tags=" ++ String.intercalate "," fl.tags])
  return (["list","-e","-deps","-compiled","-export"] ++ flags ++ ["-f",template,"--"] ++ args.reverse,fileQueries)

def filterQueries (cwd : String) (qs : List String) (ps : List Pkg) :=
  if qs.isEmpty then ps else
    ps.map fun p =>
      if p.dep || qs.any fun q => p.files.contains (absolute cwd q) then p else {p with dep := true}

def packages (fl : Flags) (cwd : String) :=
  branch <| match listArgs fl with
    | .error err => .inl (.error err : Except Output (List Pkg))
    | .ok (args,qs) => .inr <| seqM (go args) fun (rc,out) =>
      branch <| match parseList rc out with
      | .error e => .inl (.error e)
      | .ok ps =>
        if !qs.isEmpty && ps.all (fun p => p.dep || p.files.isEmpty) &&
            qs.all (·.endsWith ".go") then
          let direct := args.takeWhile (· != "--") ++ ["--"] ++ qs.map (absolute cwd)
          .inr <| (go direct).map fun (code,log) =>
            (parseList code log).map (filterQueries cwd qs)
        else .inl (.ok (filterQueries cwd qs ps))

def roots (pkgs : List Pkg) := pkgs.filter (!·.dep)

def sources (pkgs : List Pkg) : List (String × String) := Id.run do
  let rootPaths := (roots pkgs).map (·.path)
  let imports := (roots pkgs).flatMap (·.imports) ++ ["io","hash","os"]
  let mut files := []
  for p in pkgs do
    if !p.dep || (imports.contains p.path && !rootPaths.contains p.path) then
      for f in p.files do
        files := (p.path,f) :: files
  return files.reverse.eraseDups

end Err.Load

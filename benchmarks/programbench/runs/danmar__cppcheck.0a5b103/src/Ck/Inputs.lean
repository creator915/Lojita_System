import Ck.Base
import Ck.World
import Ck.Markup
import Ck.Match
import Ck.Pre
namespace Ck.Inputs
open Ck.Base Ck.World Ck.Match

def projectPath (p : String) := if p.startsWith "/work/" then skip p 6 else p

def visit (o : Opts) (p : String) (direct : Bool) (depth : Nat) :
    Run (List (String × Nat)) := do
  if ignored o p then return []
  match ← stat p with
  | .regular n =>
    if direct || sourceFile p then return [(p,n)]
    return []
  | .directory =>
    let d+1 := depth | return []
    let .listing names ← ask (.listDir p) | return []
    let mut files := []
    for name in names do
      let sub ← visit o (joinPath p name) false d
      files := sub.reverse ++ files
    return files.reverse
  | _ =>
    if direct && o.has "project" then return [(p,0)]
    return []

def addon (name : String) : Run Unit := do
  if name.endsWith ".json" then
    let some s ← content name | abortText ("Failed to open " ++ name ++ "\n")
    if !(clean s).startsWith "{" then abortText ("Failed to parse " ++ name ++ "\n")
    return
  let file := if name.endsWith ".py" then name else name ++ ".py"
  for root in ["","/workspace/","/workspace/addons/","/usr/local/share/Cppcheck/","/usr/local/share/Cppcheck/addons/"] do
    traceLookup ("looking for addon '" ++ root ++ file ++ "'")
    if let .regular _ ← stat (root ++ file) then return
  abortText ("Did not find addon " ++ file ++ "\n")

def prepare : Run (List (String × Nat)) := do
  let orig ← options
  for a in orig.values "addon" do addon a
  let mut dirs := []
  for p in orig.values "I" do
    let d := if p.endsWith "/" then p else p ++ "/"
    if ← isDir p then dirs := ("I",d) :: dirs
    else if orig.isOn "information" then
      logText ("(information) Couldn't find path given by -I '" ++ d ++ "'\n")
  update fun o => {o with args := (o.args.filter (·.1 != "I")) ++ dirs.reverse}
  let o ← options
  let exclusions := o.values "i"
  if exclusions.any (fun p => p.endsWith ".h" || p.endsWith ".hpp") then
    logText ("cppcheck: filename exclusion does not apply to header (.h and .hpp) files.\n" ++
      "cppcheck: Please use --suppress for ignoring results from the header files.\n")
  let mut files := []
  for path in o.paths do
    let p := normalize path
    let p := if o.has "project" then projectPath p else p
    let sub ← visit o p true 40
    files := sub.reverse ++ files
  if files.isEmpty then
    logText "cppcheck: error: could not find or open any of the paths given.\n"
    if !exclusions.isEmpty then logText "cppcheck: Maybe all paths were ignored?\n"
    abortText ""
  let filters := o.values "file-filter"
  files := files.reverse.eraseDups.filter fun (p,_) =>
    filters.isEmpty || filters.any (pathMatch · p)
  if files.isEmpty then
    for f in filters do logText ("cppcheck: error: could not find any files matching the filter:" ++ f ++ "\n")
    abortText ""
  return files

def headers (o : Opts) (p s : String) (seen : Files) (depth : Nat) : Run Files := do
  let d+1 := depth | return seen
  let mut files := seen
  for raw in s.splitOn "\n" do
    let line := clean raw
    if !line.startsWith "#" then continue
    let rest := clean (skip line 1)
    if !rest.startsWith "include" then continue
    let arg := clean (skip rest 7)
    let sys := arg.startsWith "<"
    if !sys && !arg.startsWith "\"" then continue
    let name := before (skip arg 1) (if sys then ">" else "\"")
    for base in ((if sys then [] else [dir p]) ++ o.values "I" ++ [""]) do
      let path := joinPath base name
      if (lookup files path).isSome then break
      if let some src ← content path then
        files ← headers o path src ((path,src) :: files) d
        break
  return files

structure Bundle where
  paths : List (String × Nat)
  fs : Files
  forceFiles : List String
  deriving Inhabited

def gather : Run Bundle := do
  let paths ← prepare
  let o ← options
  let forced := (o.values "include").map normalize
  let mut fs := []
  for p in forced ++ paths.map Prod.fst do
    if let some src ← content p then
      fs ← headers o p src ((p,src) :: fs) 32
  return ⟨paths,fs,forced⟩

end Ck.Inputs

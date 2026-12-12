import Ck.Base
import Ck.World
import Ck.Import
import Ck.Markup
import Ck.Match
import Ck.Switch
namespace Ck.Cli
open Ck.Base Ck.World Ck.Match

def lines (s : String) := ((s.replace "\r" "").splitOn "\n").filter (· != "")

def fromList (k p : String) : Run Unit := do
  let s ← if k == "file-list" && p == "-" then input
    else do
      if let some src ← content p then pure src
      else if ← isDir p then pure ""
      else if k == "includes-file" then fail ("unable to open includes file at '" ++ p ++ "'")
      else if k == "config-excludes-file" then fail ("unable to open config excludes file at '" ++ p ++ "'")
      else fail ("couldn't open the file: \"" ++ p ++ "\".")
  for ln in lines s do
    match k with
    | "file-list" => addPath ln
    | "includes-file" => add "I" ln
    | "config-excludes-file" => add "config-exclude" ln
    | _ =>
      let spec := withoutComment ln
      if !spec.isEmpty then
        addSupp spec (if k == "exitcode-suppressions" then "exitcode-suppress" else "suppress")

def readProject (v : String) : Run Project := do
  let src ← match ← content v with
    | some src => pure src
    | none => do
      if ← isDir v then pure ""
      else fail ("failed to open project '" ++ v ++ "'. The file does not exist.")
  match Import.parseProject v src with
  | .error msg =>
    if msg.contains "compilation database entry is not a JSON object" then
      runtimeError "\"type mismatch! call is<type>() before get<type>()\" && is<object>()"
    else abortText msg
  | .ok project =>
    logText project.notices
    let paths := if v.endsWith ".json" then project.paths.filter sourceFile else project.paths
    return {project with paths}

def importProject (v : String) : Run Unit := do
  if (← options).has "project" then fail "multiple --project options are not supported."
  let project ← readProject v
  let mut paths := project.paths
  for (k,p) in project.options do
    if k == "importproject" then
      let q ← readProject p
      paths := paths ++ q.paths
      for (key,val) in q.options do add key val
    else add k p
  modify fun st => {st with projects := paths}
  add "project" v

def removeKey (k : String) : Run Unit := update fun o => {o with args := o.args.filter (·.1 != k)}

def value (k v : String) : Run Unit := do
  Switch.validate k v
  match k with
  | "project" => importProject v
  | "file-list" | "includes-file" | "config-excludes-file" | "suppressions-list" | "exitcode-suppressions" =>
    fromList k v
  | "file-filter" =>
    if v == "-" then
      for f in lines (← input) do add "file-filter" f
    else if v == "+" then add "as-filters"
    else add k v
  | "suppress" => addSupp v
  | "suppress-xml" => addXml v
  | "j" | "l" | "max-configs" | "max-ctu-depth" | "error-exitcode" | "report-progress" |
    "max-template-recursion" | "xml-version" =>
    if k == "max-configs" then removeKey "force"
    add k (toString (← Switch.number k v))
  | "library" =>
    for name in v.splitOn "," do
      if name == "" then fail "empty library specified."
      add k name
  | "platform" =>
    if v.isEmpty then fail "empty platform specified."
    add k v
  | "cppcheck-build-dir" =>
    let d := slash v
    add k (if d.endsWith "/" then (d.dropEnd 1).toString else d)
  | _ => add k v

def simple (k : String) : Run Unit := do
  if k == "xml" then Switch.validate k ""
  if k == "no-cppcheck-build-dir" then removeKey "cppcheck-build-dir"
  if k == "force" then removeKey "max-configs"
  add k

def shortArg (k : String) (v : Option String) : Run Unit := do
  let w := v.getD ""
  if v.isNone || w.startsWith "-" then
    if k == "x" then fail "no language given to '-x' option."
    else fail ("argument to '-" ++ k ++ "' is missing.")
  value (if k == "x" then "language" else k) w

def unknown (s : String) : Run Unit :=
  fail ("unrecognized command line option: \"" ++ s ++ "\".")

def parseOptions : List String → Run Unit
  | [] => pure ()
  | a :: rest => do
    if !a.startsWith "-" then addPath a
    else if a == "-q" then simple "quiet"
    else if a == "-v" then simple "verbose"
    else if a == "-E" then simple "E"
    else if a == "-f" then simple "force"
    else if a == "-rp" then simple "relative-paths"
    else if a.startsWith "-rp=" || a.startsWith "--relative-paths=" then
      let v := after a "="
      if v.isEmpty then fail ("no paths specified for the '" ++ a ++ "' option.")
      add "relative-paths" v
    else if a.startsWith "--" then
      let k := skip (before a "=") 2
      if a.contains '=' then
        if Switch.withValue.contains k then value k (after a "=")
        else unknown a
      else if Switch.switches.contains k then simple k
      else unknown a
    else if ["-D","-U","-I","-i","-x","-j","-l"].contains a then
      match rest with
      | [] => shortArg (skip a 1) none
      | b :: tail =>
        shortArg (skip a 1) (some b)
        return ← parseOptions tail
    else if ["-D","-U","-I","-i","-j","-l"].contains (a.take 2).toString then
      value ((skip a 1).take 1).toString (skip a 2)
    else unknown a
    parseOptions rest

def postprocess : Run Unit := do
  if (← options).has "as-filters" then
    for p in (← options).paths do add "file-filter" p
    update fun o => {o with paths := []}
  let o ← options
  if o.has "project" && !o.paths.isEmpty then
    fail "--project cannot be used in conjunction with source files."
  let jobs := (o.val "j").toNat?.getD 1
  let build := o.val "cppcheck-build-dir"
  if jobs == 1 && o.val "executor" "auto" != "auto" then
    logText "cppcheck: '--executor' has no effect as only a single job will be used.\n"
  if jobs > 1 && o.isOn "unusedFunction" && build == "" then
    logText "cppcheck: unusedFunction check requires --cppcheck-build-dir to be active with -j.\n"
  if o.has "platform" then Markup.checkPlatform (o.val "platform")
  if build != "" && !(← isDir build) then
    fail ("Directory '" ++ build ++ "' specified by --cppcheck-build-dir argument has to be existent.")
  let ps := (← get).projects
  let keep := ps.filter fun f => !ignored o f
  if o.paths.isEmpty && keep.isEmpty then
    logText "cppcheck: error: no C or C++ source files found.\n"
    if !ps.isEmpty then logText "cppcheck: all paths were ignored\n"
    abortText ""
  if !ps.isEmpty then update fun t => {t with paths := keep}

def startup (args : List String) : Run Unit := do
  if args.contains "--debug-lookup" then
    modify fun st => {st with debugLookup := true}
    logText "looking for '/usr/local/share/Cppcheck/cppcheck.cfg'\nlooking for '/workspace/cppcheck.cfg'\nno configuration found\n"

end Ck.Cli

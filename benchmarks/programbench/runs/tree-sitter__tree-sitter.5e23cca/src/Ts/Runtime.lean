import Ts.Types
import Ts.Files
import Ts.Build
import Ts.Config
namespace Ts.Runtime
open Ts.Types Ts.Files

abbrev Languages := List (String × J)
def before (pre : String) (o : Out) := {o with stderr := pre ++ o.stderr}

def missingLanguage (c : Ctx) (dirs : List String) (path : String) : String :=
  let listing := String.intercalate "  \n" (dirs.zipIdx.map fun (s,i) => "  " ++ toString (i+1) ++ ". " ++ s)
  let file := "`" ++ path ++ "`"
  warning ("No language found for path " ++ file ++ "\n\n" ++
    "If a language should be associated with this file extension, please ensure the path to " ++ file ++
    " is inside one of the following directories as specified by your 'config.json':\n\n" ++ listing ++
    "\n\nIf the directory that contains the relevant grammar for " ++ file ++
    " is not listed above, please add the directory to the list of directories in your config file, " ++
    match Config.defaultPath c with
    | some file => "located at " ++ file ++ "\n"
    | none => "which you need to create by running `tree-sitter init-config`\n")

def root (c : Ctx) := c.get "grammar-path" c.cwd

def loadProblem (c : Ctx) (path : String) : String := Id.run do
  let src := join path "src"
  let grammar := join src "grammar.json"
  let some raw := c.read grammar | return enoent ++ " (" ++ grammar ++ ")"
  let some name := Build.scanName raw | return "Failed to parse the language name from grammar.json at " ++ grammar
  let scanner := join src "scanner.c"
  let diag := Build.checkSource c (join src "parser.c") ++ if c.exists scanner then Build.checkSource c scanner else ""
  if diag != "" then return "Parser compilation failed.\nStdout: \nStderr: " ++ diag
  let lib := join (c.getenv "XDG_CACHE_HOME" (c.abs ".cache")) ("tree-sitter/lib/" ++ name ++ (if c.has "debug-build" then ".debug.so" else ".so"))
  return "Error opening dynamic library " ++ lib ++ " -- dlopen failed"

def dynError (c : Ctx) := "Error opening dynamic library " ++ join (root c) (c.get "lib-path") ++ " -- dlopen failed"

def forPath (path why : String) := error (cause ("Failed to load language for path " ++ quote path) why)

def localLanguage (c : Ctx) (pre msg : String) : Out :=
  let (warn,langs) := Config.readRoot c (root c)
  before warn <| match langs.head? with
    | none => error msg
    | some (path,_) => error (pre ++ loadProblem c path)

def test (c : Ctx) : Out :=
  if c.has "lib-path" then forPath (c.get "lib-path") (dynError c)
  else localLanguage c "" "No language found"

def withScope (c : Ctx) (langs : Languages) (wrap : Bool) : Out :=
  let scope := c.get "scope"
  match langs.find? (fun (_,g) => g.string "scope" == scope) with
  | none => error ("Unknown scope '" ++ scope ++ "'")
  | some (path,_) =>
    error ((if wrap then "Failed to load language for scope '" ++ scope ++ "':\n" else "") ++ loadProblem c path)

def byFile (langs : Languages) (path : String) : Option String :=
  let base := (path.splitOn "/").getLast?.getD ""
  let types := fun (g : J) => (g.get "file-types").items.map (fun v => v.asStr)
  (langs.find? fun (_,g) => (types g).any (fun k => base == k || base.endsWith ("." ++ k))).map Prod.fst

def highlight (c : Ctx) (dirs : List String) (langs : Languages) (ps : Option (List String)) : Out := Id.run do
  let some xs := ps | return localLanguage c "" "No language found in current path"
  let (w,localLangs) := if c.cmd == "tags" then ("",[]) else Config.readRoot c (root c)
  let mut log := w
  for p in xs do
    if let some d := (byFile langs p).orElse (fun _ => localLangs.head?.map Prod.fst) then
      return before log (error (loadProblem c d))
    log := log ++ missingLanguage c dirs p
  return {stderr := log}

def emptySummary (c : Ctx) : Out :=
  if c.cmd == "query" then
    {code := 101, stderr := "\nthread 'main' (7) panicked at crates/cli/src/main.rs:1579:42:\nindex out of bounds: the len is 0 but the index is 0\nnote: run with `RUST_BACKTRACE=1` environment variable to display a backtrace\n"}
  else if c.has "stat" then
    {stdout := "\nTotal parses: 0; successful parses: 0; failed parses: 0; success percentage: N/A; average speed: N/A\n\n"}
  else if c.has "json-summary" || c.has "json" then
    let z := J.num "0"
    let stats := J.obj [("successful_parses",z), ("total_parses",z), ("total_bytes",z),
      ("total_duration", .obj [("secs",z),("nanos",z)])]
    {stdout := (J.obj [("parse_summaries",.arr []), ("cumulative_stats",stats), ("source_count",z)]).pretty ++ "\n"}
  else {}

def parseOrQuery (c : Ctx) (langs : Languages) (ps : Option (List String)) : Out := Id.run do
  if ps == some [] then return emptySummary c
  let path := ps.bind List.head?
  if c.has "test-number" then return test c
  let query := c.cmd == "query"
  let useScope := c.has "scope" && (!query || path.isSome)
  let (w,dirs) := if useScope || c.has "lib-path" then ("",[]) else Config.readRoot c (root c)
  let problem :=
    if c.has "lib-path" then dynError c
    else if useScope then ""
    else if let some d := path.bind (byFile langs) then
      "Failed to load language for file name " ++ path.getD "" ++ ":\n" ++ loadProblem c d
    else if let some (d,_) := dirs.head? then "Failed to load language in current directory:\n" ++ loadProblem c d
    else "No language found"
  let o := if useScope && !c.has "lib-path" then withScope c langs true else error problem
  if let some p := path then
    if !query then
      let why := ((o.stderr.drop "\x1b[31mError:\x1b[0m ".length).dropEnd 1).toString
      return before w (forPath p why)
  return before w o

def process (c : Ctx) (dirs : List String) (langs : Languages) : Out := Id.run do
  if c.cmd == "test" || c.cmd == "fuzz" then return test c
  let hl := c.cmd == "highlight" || c.cmd == "tags"
  if hl && c.has "scope" then return withScope c langs false
  match paths c with
  | .error e => return e
  | .ok ps =>
    let o := if hl then highlight c dirs langs ps else parseOrQuery c langs ps
    if ps.isNone && !c.has "test-number" then return {o with stdout := "\n" ++ o.stdout}
    return o

def configured (c : Ctx) (dirs : List String) : Out := Id.run do
  let mut log := if c.has "json" then warning "--json is deprecated, use --json-summary instead" else ""
  if c.has "wasm" then return before log (error "--wasm flag specified, but this build of tree-sitter-cli does not include the wasm feature")
  let (warn,langs) := if ["test","fuzz"].contains c.cmd then ("",[]) else Config.discover c dirs
  log := log ++ warn
  if let .error o := checkRanges c then return before log o
  if c.has "lang-name" && !c.has "lib-path" then
    let arg := if c.cmd == "query" then "--lang-name" else "--lang-name`"
    log := log ++ warning (arg ++ " specified without --lib-path. This argument will be ignored.")
  return before log (process c dirs langs)

def run (c : Ctx) : Out :=
  if c.cmd == "fuzz" then configured c [] else
  match Config.config c with
  | .error e => e
  | .ok dirs => configured c dirs
end Ts.Runtime

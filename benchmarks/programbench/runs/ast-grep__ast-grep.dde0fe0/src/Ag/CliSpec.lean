import Std
namespace Ag.CliSpec

-- The empty command is the root; "implicit" is the separate default-run parser.
def rootCommands := ["run", "scan", "test", "new", "lsp", "completions", "help"]
def newCommands := ["project", "rule", "test", "util", "help"]

def subcommands (cmd : String) : List String :=
  if cmd.isEmpty then rootCommands else if cmd == "new" then newCommands else []

def subcontext (cmd sub : String) : String :=
  if cmd.isEmpty then sub else cmd ++ " " ++ sub

def executable (cmd : String) : String :=
  if cmd == "" || cmd == "implicit" then "executable" else "executable " ++ cmd

def isRun (cmd : String) := cmd == "run" || cmd == "implicit"
def isNew (cmd : String) := cmd == "new" || cmd.startsWith "new "

inductive Position where
  | absent | paths | name | shell
  deriving Inhabited, BEq

def position (cmd : String) : Position :=
  if isRun cmd || cmd == "scan" then .paths
  else if isNew cmd then .name
  else if cmd == "completions" then .shell
  else .absent

def positionalLabel (cmd : String) (used : Bool) : String :=
  match position cmd with
  | .paths => if used then "<PATHS>..." else "[PATHS]..."
  | .name => if used then "<NAME>" else "[NAME]"
  | .shell => if used then "<SHELL>" else "[SHELL]"
  | .absent => ""

def fullUsage (cmd : String) : String :=
  executable cmd ++
    (if cmd == "" then " [OPTIONS] <COMMAND>"
     else if isRun cmd then " [OPTIONS] --pattern <PATTERN> [PATHS]..."
     else if cmd == "scan" then " [OPTIONS] [PATHS]..."
     else if cmd == "new" then " [OPTIONS] [NAME] [COMMAND]"
     else if cmd == "help" || cmd == "new help" then " [COMMAND]..."
     else if isNew cmd then " [OPTIONS] [NAME]"
     else if cmd == "completions" then " [OPTIONS] [SHELL]"
     else " [OPTIONS]")

structure Arg where
  key : String
  short : String := ""
  suffix : String := ""
  choices : List String := []
  optionalValue : Option String := none
  many : Bool := false
  deriving Inhabited

def flag (key : String) (short := "") : Arg := {key, short}
def req (key short valueName : String) (choices : List String := []) (many := false) : Arg :=
  {key, short, suffix := " <" ++ valueName ++ ">", choices, many}
def opt (key spec d : String) (choices : List String := []) (many := false) : Arg :=
  {key, suffix := spec, choices, optionalValue := some d, many}

def Arg.label (a : Arg) := "--" ++ a.key ++ a.suffix
def Arg.isFlag (a : Arg) := a.suffix.isEmpty

def cfgArg := req "config" "c" "CONFIG_FILE"
def helpArg := flag "help" "h"

def colorArg := req "color" "" "WHEN" ["auto", "always", "ansi", "never"]
def ignoreKinds := ["hidden", "dot", "exclude", "global", "parent", "vcs"]
def shellKinds := ["bash", "elvish", "fish", "powershell", "zsh"]

def inputArgs : List Arg :=
  [flag "follow", req "no-ignore" "" "FILE_TYPE" ignoreKinds true, flag "stdin",
   req "globs" "" "GLOBS" [] true, req "threads" "j" "NUM"]
def outputArgs : List Arg :=
  [flag "interactive" "i", flag "update-all" "U", flag "files-with-matches",
   opt "json" "[=<STYLE>]" "pretty" ["pretty", "stream", "compact"], colorArg,
   req "inspect" "" "GRANULARITY" ["nothing", "summary", "entity"]]
def contextArgs : List Arg := [req "after" "A" "NUM", req "before" "B" "NUM", req "context" "C" "NUM"]

def runArgs : List Arg :=
  [req "pattern" "p" "PATTERN", req "selector" "" "KIND", req "rewrite" "r" "FIX",
   req "lang" "l" "LANG", opt "debug-query" "[=<format>]" "pattern" ["pattern", "ast", "cst", "sexp"],
   req "strictness" "" "STRICTNESS" ["cst", "smart", "ast", "relaxed", "signature", "template"]]

def overrides := ["error", "warning", "info", "hint", "off"]
def levelArgs := overrides.map fun k => opt k "[=<RULE_ID>...]" "" [] true
def scanArgs : List Arg :=
  [req "rule" "r" "RULE_FILE", req "inline-rules" "" "RULE_TEXT",
   req "format" "" "FORMAT" ["github", "sarif"],
   req "report-style" "" "REPORT_STYLE" ["rich", "medium", "short"], flag "include-metadata",
   req "filter" "" "REGEX", cfgArg] ++ levelArgs

def argsFor (cmd : String) : List Arg :=
  if cmd.isEmpty then [cfgArg, helpArg, flag "version" "V"]
  else if isRun cmd then runArgs ++ (if cmd == "implicit" then [] else [cfgArg]) ++
    inputArgs ++ outputArgs ++ contextArgs ++ [req "heading" "" "WHEN" ["auto", "always", "never"], helpArg]
  else if cmd == "scan" then scanArgs ++ inputArgs ++ outputArgs ++ contextArgs ++ [req "max-results" "" "NUM", helpArg]
  else if cmd == "test" then
    [req "test-dir" "t" "TEST_DIR", req "snapshot-dir" "" "SNAPSHOT_DIR", flag "skip-snapshot-tests",
     flag "update-all" "U", flag "interactive" "i", req "filter" "f" "REGEX", cfgArg,
     flag "include-off", colorArg, helpArg]
  else if isNew cmd then [req "lang" "l" "LANG", flag "yes" "y", cfgArg, helpArg]
  else [cfgArg, helpArg]

def arg? (cmd key : String) := (argsFor cmd).find? fun a => a.key == key
def short? (cmd alias : String) := (argsFor cmd).find? fun a => a.short == alias

def label (cmd key : String) := ((arg? cmd key).getD (flag key)).label

def incompatible (a b : String) : Bool := Id.run do
  let pairs : List (String × List String) := [
    ("files-with-matches", ["interactive","update-all","json"]),
    ("json", ["interactive", "format", "report-style"]), ("format", ["interactive"]),
    ("max-results", ["interactive"]), ("context", ["before", "after"]), ("rule", ["inline-rules", "filter"]),
    ("skip-snapshot-tests", ["update-all"])]
  return pairs.any fun (k, conflicts) =>
    (a == k && conflicts.contains b) || (b == k && conflicts.contains a)

end Ag.CliSpec

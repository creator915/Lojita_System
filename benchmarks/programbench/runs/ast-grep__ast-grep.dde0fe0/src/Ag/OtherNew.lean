import Ag.Types
import Ag.OtherBase
namespace Ag.OtherNew

open Ag.Types Ag.OtherBase

def schema := "# yaml-language-server: $schema=https://raw.githubusercontent.com/ast-grep/ast-grep/main/schemas/rule.json\n\n"

def utilBody (lang : String) :=
  "language: " ++ lang ++ "\nrule:\n  pattern: Your Rule Pattern here...\n# utils: Extract repeated rule as local utility here."

def utilFile (name lang : String) := "id: " ++ name ++ "\n" ++ utilBody lang
def ruleFile (name lang : String) :=
  schema ++ "id: " ++ name ++ "\nmessage: Add your rule message here....\nseverity: error # error, warning, info, hint\n" ++
    utilBody lang ++ "\n# note: Add detailed explanation for the rule."
def testFile (name : String) := "id: " ++ name ++ "\nvalid:\n- \"valid code\"\ninvalid:\n- \"invalid code\"\n"

def notTty := errorReply 1 "Error: The input device is not a TTY\n"
def missingArg (k : String) (yes : Bool) : Reply := if !yes then notTty else
  fmtError 22 "Insufficient command line argument provided to use `--yes` option."
    ("You need to provide `" ++ k ++ "` in command line to use non-interactive `new`.")

def createProject (o : Opts) (fs : List Doc) (implicitNew : Bool) : Reply := Id.run do
  let intro := (if implicitNew then "No sgconfig.yml found. " else "") ++ "Creating a new ast-grep project...\n"
  if !o.has "yes" then return { notTty with out := intro }
  let mut dirs := []
  let mut writes := []
  for d in ["rules","rule-tests","utils"] do
    if (docAt? o fs d).isSome then
      return { out := intro, err := "Error: File exists (os error 17)\n", code := 1, dirs, writes }
    dirs := dirs ++ [d]
    writes := writes ++ [(join d ".gitkeep","")]
  let path := fun (d : String) => join (cwd o) d
  let cfg := "ruleDirs:\n- " ++ path "rules" ++ "\ntestConfigs:\n- testDir: " ++ path "rule-tests" ++ "\nutilDirs:\n- " ++ path "utils" ++ "\n"
  return { out := intro ++ "Your new ast-grep project has been created!\n", dirs, writes := writes ++ [("sgconfig.yml",cfg)] }

def alreadyProject := fmtError 17 "ast-grep project already exists."
  "You are already inside a sub-folder of an ast-grep project. Try finding sgconfig.yml in ancestor directory?" "guide/scan-project.html"

def noTest := fmtError 5 "No test file directory is configured."
  "Fail to create a test file because the project `sgconfig.yml` does not specify any test configuration." "guide/test-rule.html"

def noUtil := fmtError 5 "No util file directory is configured."
  "Fail to create a utility rule because the project `sgconfig.yml` does not specify any utils directory." "guide/rule-config/utility-rule.html"

def existsErr (path : String) := fmtError 17 ("File `" ++ path ++ "` already exists.")
  "The item you want to create already exists. Try editing the existing file or create a new one with a different name?"

def wouldOverwrite (o : Opts) (fs : List Doc) (path : String) :=
  (docAt? o fs path).isSome || hasDir o fs path

def writeItem (o : Opts) (fs : List Doc) (kind path src : String) : Reply :=
  if wouldOverwrite o fs path then existsErr path else if !hasDir o fs (parent path) then errorReply 1 ("Error: " ++ osMissing ++ "\n")
  else { out := "Created " ++ kind ++ " at " ++ path ++ "\n", writes := [(localPath o path,src)] }

def newTest (o : Opts) (fs : List Doc) (p : Project) (name : Option String) : Reply := Id.run do
  let some (dir,_) := p.tests.head? | return noTest
  if p.tests.length > 1 && !o.has "yes" then return notTty
  let some name := name | return notTty
  return writeItem o fs "test" (join dir (name ++ "-test.yml")) (testFile name)

def newCode (o : Opts) (fs : List Doc) (p : Project) (isUtil : Bool) (name : Option String) : Reply := Id.run do
  let ds := if isUtil then p.utilDirs else p.ruleDirs
  let yes := o.has "yes"
  let emptyRules := errorReply 101 "\nthread 'main' (7) panicked at crates/cli/src/new.rs:261:32:\nindex out of bounds: the len is 0 but the index is 0\nnote: run with `RUST_BACKTRACE=1` environment variable to display a backtrace\n"
  let some dir := ds.head? | return (if isUtil then noUtil else emptyRules)
  if !yes && ds.length > 1 then return notTty
  let some name := name | return missingArg "name" yes
  let path := join (projectDir p dir) (name ++ ".yml")
  if wouldOverwrite o fs path then return existsErr path
  let some lang := o.get? "lang" | return missingArg "lang" yes
  let some lang := canonicalLang lang | return badLang lang
  if isUtil then return writeItem o fs "util" path (utilFile name lang)
  let r := writeItem o fs "rules" path (ruleFile name lang)
  if r.code != 0 then return r
  let next := if !yes then notTty else newTest o fs p (some name)
  return { next with out := r.out ++ next.out, writes := r.writes ++ next.writes }

def unexpected (arg usage : String) := errorReply 2 ("error: unexpected argument '" ++ arg ++ "' found\n\nUsage: executable " ++
  usage ++ "\n\nFor more information, try '--help'.\n")

def commands := ["rule","test","util","project"]

def parseOperands (paths : List String) : Except Reply (String × Option String) := do
  let before := paths.takeWhile (fun p => !commands.contains p)
  let rest := paths.drop before.length
  if let some x := before[1]? then throw (unexpected x "new [OPTIONS] [NAME] [COMMAND]")
  let kind := rest.headD ""
  if let some x := rest[2]? then throw (unexpected x ("new " ++ kind ++ " [OPTIONS] [NAME]"))
  return (kind,rest[1]? <|> before.head?)

def run (o : Opts) (fs : List Doc) (p : Option Project) (pair : String × Option String) : Reply :=
  let (kind,name) := pair
  match p with
  | none => if kind == "" || kind == "project" then createProject o fs (kind == "") else noConfig
  | some p => match kind with
    | "test" => newTest o fs p name
    | "project" => alreadyProject
    | "rule" => newCode o fs p false name
    | "util" => newCode o fs p true name
    | _ => missingArg "entity" (o.has "yes")

end Ag.OtherNew

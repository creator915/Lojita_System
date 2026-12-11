import Ag.Types
import Ag.OtherYaml
namespace Ag.OtherBase

open Ag.Types Ag.OtherYaml

def cwd (o : Opts) := o.get "cwd" "/work"

def join (a b : String) : String :=
  if b.startsWith "/" || a.isEmpty then b
  else if a.endsWith "/" then a ++ b else a ++ "/" ++ b

def parent (s : String) : String :=
  let base := String.intercalate "/" ((s.splitOn "/").dropLast)
  if base.isEmpty && s.startsWith "/" then "/" else base

def norm (s : String) : String :=
  let ps := (s.splitOn "/").foldl (fun (acc : List String) x =>
    if x == "." || x == "" then acc else if x == ".." then acc.drop 1 else x::acc) []
  (if s.startsWith "/" then "/" else "") ++ String.intercalate "/" ps.reverse

def absPath (o : Opts) (p : String) := norm (join (cwd o) p)

def localPath (o : Opts) (p : String) : String :=
  let a := absPath o p
  let root := norm (cwd o)
  if a == root then "." else if a.startsWith (join root "") then
    (a.drop (join root "").length).toString else a

def docAt? (o : Opts) (fs : List Doc) (p : String) :=
  fs.find? (fun f => !f.path.endsWith "/" && absPath o f.path == absPath o p)

def hasDir (o : Opts) (fs : List Doc) (p : String) : Bool :=
  let a := absPath o p
  a == norm (cwd o) || (o.values "dir").any (fun d => absPath o d == a) ||
  fs.any fun f =>
    let path := absPath o f.path
    (path == a && f.path.endsWith "/") || path.startsWith (join a "")

def filesIn (o : Opts) (fs : List Doc) (p : String) : List Doc :=
  let a := absPath o p
  fs.filter fun f =>
    let path := absPath o f.path
    !f.path.endsWith "/" && (path == a || path.startsWith (join a ""))

def errorReply (code : UInt32) (s : String) : Reply := { code, err := s }
def fmtError (code : UInt32) (title help : String) (link := "") (causes : List String := []) : Reply :=
  let header := "Error: " ++ title ++ "\nHelp: " ++ help ++ "\n" ++
    (if link == "" then "" else "See also: https://ast-grep.github.io/" ++ link ++ "\n") ++ "\n"
  let details := if causes.isEmpty then "" else "✖ Caused by\n" ++ String.join (causes.map ("╰▻ " ++ · ++ "\n")) ++ "\n"
  errorReply code (header ++ details)

def noConfig := fmtError 3 "No ast-grep project configuration is found."
  "You need to create an ast-grep project for this command. Try `sg new` to create one."
  "guide/scan-project.html"

def osMissing := "No such file or directory (os error 2)"

def cannotRead (why := osMissing) := fmtError 6 "Cannot read configuration."
  "Please add an sgconfig.yml configuration file in the project root to run the scan command."
  "guide/rule-config.html" [why]

def badConfig (s : String) := fmtError 8 "Cannot parse configuration"
  "The sgconfig.yml is not a valid configuration file. Please refer to doc and fix the error."
  "reference/sgconfig.html" [s]

def typeText : Val → String
  | .obj _ => "map" | .arr _ => "sequence" | .atom s => "string " ++ escape s | .nil => "unit value"

def valLoc (src k : String) (atItem := false) : String := Id.run do
  let ls := lines src
  for (ln,i) in ls.zipIdx do
    if (left ln).startsWith (k ++ ":") then
      let val := left (((left ln).drop (k.length + 1)).toString)
      if (val == "" || atItem) && ((ls[i+1]?).getD "") != "" then
        let next := ls[i+1]?.getD ""
        return " at line " ++ toString (i+2) ++ " column " ++ toString (indent next + (if isDash (left next) then 3 else 1))
      let col := if val == "" then ln.length+1 else ln.length - val.length + 1
      return " at line " ++ toString (i+1) ++ " column " ++ toString col
  return ""

def seqErr (src k : String) (v : Val) : String :=
  k ++ ": invalid type: " ++ typeText v ++ ", expected a sequence" ++ valLoc src k

structure Project where
  cfgPath : String
  ruleDirs : List String
  tests : List (String × String)
  utilDirs : List String
  raw : Val
  deriving Inhabited

def parseConfig (d : Doc) (path : String) : Except Reply Project := do
  let src := d.src
  let parts := docParts src
  if parts.length > 1 then throw (badConfig "deserializing from YAML containing more than one document is not supported")
  let v := parse (parts.headD "")
  let cause := fun vt => badConfig ("invalid type: " ++ vt ++ ", expected struct AstGrepConfig")
  match v with
  | .obj _ => pure ()
  | .nil => if ["~","null"].contains (trim src) then throw (cause (typeText v))
  | _ => throw (cause (if (left src).startsWith "[" then "sequence" else typeText v))
  for k in ["ruleDirs","testConfigs","utilDirs"] do
    if (v.pairs.filter (fun a => a.1 == k)).length > 1 then throw (badConfig ("duplicate field `" ++ k ++ "`"))
    if let some fld := v.field? k then
      match fld with
      | .arr _ => pure ()
      | .nil => if k == "ruleDirs" then throw (badConfig (seqErr src k fld))
      | .atom s =>
        if s.startsWith "[" && !s.endsWith "]" then
          throw (badConfig ("did not find expected ',' or ']' at line " ++ toString ((lines src).length+1) ++
            " column 1, while parsing a flow sequence" ++ valLoc src k))
        else throw (badConfig (seqErr src k fld))
      | _ => throw (badConfig (seqErr src k fld))
  let tests := (v.field "testConfigs").items
  for (test,i) in tests.zipIdx do
    if !test.has "testDir" then
      let msg := match test with
        | .obj _ => "missing field `testDir`"
        | _ => "invalid type: " ++ typeText test ++ ", expected struct TestConfig"
      throw (badConfig ("testConfigs[" ++ toString i ++ "]: " ++ msg ++ valLoc src "testConfigs" true))
  return { cfgPath := path, ruleDirs := (v.field "ruleDirs").strings, utilDirs := (v.field "utilDirs").strings,
           tests := tests.map (fun a => (a.get "testDir", a.get "snapshotDir" "__snapshots__")), raw := v }

def project? (o : Opts) (fs : List Doc) : Except Reply (Option Project) := do
  match o.get? "config" with
  | some path =>
    let some d := docAt? o fs path | throw (cannotRead (if hasDir o fs path then "Is a directory (os error 21)" else osMissing))
    return some (← parseConfig d path)
  | none =>
    for name in ["sgconfig.yml","sgconfig.yaml"] do
      if let some d := docAt? o fs name then return some (← parseConfig d (join (cwd o) name))
    return none

def projectDir (p : Project) (dir : String) := join (parent p.cfgPath) dir

def badLang (lang : String) : Reply :=
  errorReply 2 ("error: invalid value '" ++ lang ++ "' for '--lang <LANG>': " ++ lang ++
    " is not supported!\n\nFor more information, try '--help'.\n")

def canonicalLang (s : String) : Option String := match s.toLower with
  | "bash" => some "Bash"
  | "c" => some "C"
  | "cpp" | "c++" | "cc" | "cxx" => some "Cpp"
  | "cs" | "csharp" => some "CSharp"
  | "css" => some "Css"
  | "dart" => some "Dart"
  | "elixir" | "ex" => some "Elixir"
  | "go" | "golang" => some "Go"
  | "haskell" | "hs" => some "Haskell"
  | "hcl" => some "Hcl"
  | "html" => some "Html"
  | "java" => some "Java"
  | "javascript" | "jsx" | "js" => some "JavaScript"
  | "json" => some "Json"
  | "kotlin" | "kt" => some "Kotlin"
  | "lua" => some "Lua"
  | "nix" => some "Nix"
  | "php" => some "Php"
  | "py" | "python" => some "Python"
  | "rb" | "ruby" => some "Ruby"
  | "rust" | "rs" => some "Rust"
  | "scala" => some "Scala"
  | "sol" | "solidity" => some "Solidity"
  | "swift" => some "Swift"
  | "ts" | "typescript" => some "TypeScript"
  | "tsx" => some "Tsx"
  | "yaml" | "yml" => some "Yaml"
  | _ => none

end Ag.OtherBase

import Std
import Ag.Types
import Ag.Lang
import Ag.Glob
import Ag.Files
import Ag.Yaml
import Ag.Utility
namespace Ag.Project

open Ag.Types Ag.Files Ag.Yaml

def linkBase := "https://ast-grep.github.io/"
def stdinLink := "guide/tooling-overview.html#parse-code-from-stdin"
def ruleLink := "guide/rule-config.html"

def failure (code : UInt32) (title help link : String) (cause := "") : Reply :=
  {code := code, err := "Error: " ++ title ++ "\nHelp: " ++ help ++ "\n" ++
    (if link.isEmpty then "" else "See also: " ++ linkBase ++ link ++ "\n") ++
    (if cause.isEmpty then "" else "\n✖ Caused by\n╰▻ " ++ cause ++ "\n") ++ "\n"}

def configParseFail (cause : String) := failure 8 "Cannot parse configuration" "The sgconfig.yml is not a valid configuration file. Please refer to doc and fix the error." "reference/sgconfig.html" cause

def invalidLang (v : String) : Reply :=
  {code := 2, err := "error: invalid value '" ++ v ++ "' for '--lang <LANG>': " ++ v ++ " is not supported!\n\nFor more information, try '--help'.\n"}

def noProject := failure 3 "No ast-grep project configuration is found." "You need to create an ast-grep project for this command. Try `sg new` to create one." "guide/scan-project.html" ""
def stdinRule := failure 3 "Only one rule can scan code from StdIn." "Please use `--rule path/to/rule.yml` to choose the rule." stdinLink ""
def stdinLang := failure 3 "Language must be specified for code from StdIn." "Please use `--lang` to specify the code language." stdinLink ""
def stdinInteractive := failure 7 "Interactive mode is incompatible with parsing code from StdIn." "`--interactive` needs StdIn, but it is used as source code. Please use files as input." stdinLink ""

def cfgData (cfg : Config) : Val := ((docs cfg.yaml).head?.bind Except.toOption).getD .nil

def typeName : Val → String
  | .str s => "string \"" ++ s ++ "\""
  | .atom s => if ["true","false"].contains s.toLower then "boolean `" ++ s ++ "`" else "integer `" ++ s ++ "`"
  | .arr _ => "sequence"
  | .obj _ => "map"
  | .nil => "unit value"

def valueLoc (yaml key : String) : String := Id.run do
  for (line,i) in (yaml.splitOn "\n").zipIdx do
    if line.trimAsciiStart.toString.startsWith (key ++ ":") then
      let after := String.intercalate ":" ((line.splitOn ":").drop 1)
      return " at line " ++ toString (i+1) ++ " column " ++ toString (line.length - after.trimAsciiStart.toString.length + 1)
  return ""

def cfgError (cfg : Config) : Option Reply := Id.run do
  if let some issue := cfg.issue then
    return some (failure 6 "Cannot read configuration." "Please add an sgconfig.yml configuration file in the project root to run the scan command." ruleLink issue)
  if cfg.path.isEmpty then return none
  let vals := docs cfg.yaml
  if vals.length > 1 then return some (configParseFail "deserializing from YAML containing more than one document is not supported")
  if let some (.error e) := vals.head? then return some (configParseFail e)
  let v := cfgData cfg
  if !v.map? && !v.null? then return some (configParseFail ("invalid type: " ++ typeName v ++ ", expected struct AstGrepConfig"))
  for k in ["ruleDirs","utilDirs","testConfigs","languageGlobs","customLanguages","languageInjections"] do
    if let some x := v.get? k then
      let isMap := k == "languageGlobs" || k == "customLanguages"
      if !(if isMap then x.map? else x.seq?) && !x.null? then
        return some (configParseFail (k ++ ": invalid type: " ++ typeName x ++ ", expected " ++ (if isMap then "a map" else "a sequence") ++ valueLoc cfg.yaml k))
  for (k,_) in (v.get "languageGlobs").pairs do
    if (Ag.Lang.canon k).isNone then
      return some (failure 33 ("Language `" ++ k ++ "` is not supported") "Please choose a built-in language or register a custom language in sgconfig.yml." "reference/languages.html" (k ++ " is not supported!"))
  if !(v.get "customLanguages").pairs.isEmpty then
    return some (failure 79 "Cannot load custom language library" "The custom language library is not found or cannot be loaded." "advanced/custom-language.html" "cannot get the absolute path of dynamic lib\n╰▻ No such file or directory (os error 2)")
  return none

def traceProject (o : Opts) (cfg : Config) : String :=
  if o.get "inspect" "nothing" == "nothing" then ""
  else if cfg.path.isEmpty then "sg: summary|project: isProject=false\n"
  else "sg: summary|project: isProject=true,projectDir=" ++ (if cfg.path.contains '/' then Ag.Glob.dir cfg.path else "") ++ "\n"

def qualify (o : Opts) (s : Start) : Opts :=
  let env := s.env
  let kv := (if s.tty then [("tty","true")] else []) ++
    [("cwd",s.cwd)] ++ (if (env.lookup "COLORFGBG").isSome then [("colorfgbg","true")] else []) ++
    (if (env.lookup "NO_COLOR").isSome || env.lookup "TERM" == some "dumb" then [("no-color","true")] else []) ++
    (["SHELL","EDITOR","TERM","NO_COLOR"].filterMap (fun k => (env.lookup k).map (fun v => (k,v))))
  {o with kv := o.kv ++ kv}

def sourcePaths (o : Opts) : List String :=
  if ["run","scan"].contains o.cmd then
    if o.has "stdin" then [] else if o.paths.isEmpty then ["."] else o.paths
  else if ["new","test","lsp"].contains o.cmd then ["."] else []

def dirKey (cfg : Config) (k : String) : List String :=
  ((cfgData cfg).get k).items.map fun x => Ag.Glob.join (Ag.Glob.dir cfg.path) x.scalar

def ruleRoots (o : Opts) (cfg : Config) : List String :=
  if o.cmd != "scan" then []
  else if let some f := o.get? "rule" then [f]
  else if o.has "inline-rules" || o.has "stdin" then []
  else dirKey cfg "utilDirs" ++ dirKey cfg "ruleDirs"

def yamlFile (p : String) : Bool := p.endsWith ".yml" || p.endsWith ".yaml"
def underDir (d p : String) : Bool := d == "." || d == "" || p.startsWith (if d.endsWith "/" then d else d ++ "/")

def rulesInput (o : Opts) (cfg : Config) (l : Listing) : Except Reply (List (String × String)) := do
  if let some v := o.get? "inline-rules" then return [("INLINE_RULES",v)]
  if let some p := o.get? "rule" then
    let np := Ag.Glob.normalize p
    if let some doc := l.docs.find? (fun d => d.path == np) then return [(p,doc.src)]
    let err := (l.errors.lookup p).getD (if l.dirs.contains np then "Is a directory (os error 21)" else "No such file or directory (os error 2)")
    throw (failure 6 ("Cannot read rule " ++ p) "The rule file either does not exist or cannot be opened." ruleLink err)
  if o.has "stdin" then throw stdinRule
  if cfg.path.isEmpty then throw noProject
  if let some (p,e) := l.errors.head? then
    let name := if (dirKey cfg "utilDirs").contains p then "" else p
    throw (failure 6 ("Cannot read rule directory " ++ name) "The rule directory cannot be read or traversed" "" (p ++ ": IO error for operation on " ++ p ++ ": " ++ e))
  let ruleDirs := (dirKey cfg "ruleDirs").map Ag.Glob.normalize
  let us := (dirKey cfg "utilDirs").map Ag.Glob.normalize
  let utils ← Ag.Utility.loadUtils (l.docs.filter (fun d => yamlFile d.path && us.any (fun p => p == d.path || underDir p d.path)))
  return (l.docs.filter (fun d => yamlFile d.path && ruleDirs.any (fun p => p == d.path || underDir p d.path))).map (fun d => (d.path,Ag.Utility.inject utils d.src))

def adjustLang (cfg : Config) (d : Doc) : Doc := Id.run do
  for (name,vs) in ((cfgData cfg).get "languageGlobs").pairs do
    if vs.items.any (fun v => Ag.Glob.matchesPath v.scalar d.path) then
      return {d with lang := (Ag.Lang.canon name).getD d.lang}
  return d

private def ignoreDocs (o : Opts) (l : Listing) : List Doc :=
  let no := o.values "no-ignore"
  let data := l.auxDocs ++ l.docs
  let git := l.inGit || l.dirs.any (fun d => Ag.Lang.baseName d == ".git") || l.docs.any (fun d => Ag.Lang.baseName d.path == ".git")
  let exclude := data.filter (fun d => git && !no.contains "exclude" && d.path.endsWith ".git/info/exclude")
  let vcs := data.filter (fun d => git && !no.contains "vcs" && Ag.Lang.baseName d.path == ".gitignore")
  let dot := data.filter (fun d => !no.contains "dot" && Ag.Lang.baseName d.path == ".ignore")
  exclude ++ vcs.mergeSort (fun d e => d.path.length ≤ e.path.length) ++ dot.mergeSort (fun d e => d.path.length ≤ e.path.length)

def localPath (parent path : String) : String :=
  if parent.isEmpty || parent == "." then path else (path.drop (parent.length+1)).toString

def ignored (o : Opts) (ignores : List Doc) (path : String) : Bool := Id.run do
  let mut result := false
  let cwd := o.get "cwd" "/work"
  let abs := Ag.Glob.absolute cwd path
  for ig in ignores do
    let d := Ag.Glob.dir (Ag.Glob.absolute cwd ig.path)
    let parent := if ig.path.endsWith ".git/info/exclude" then Ag.Glob.dir (Ag.Glob.dir d) else d
    if underDir parent abs then
      let rel := if parent == "/" then (abs.drop 1).toString else localPath parent abs
      for line in ig.src.splitOn "\n" do
        if let some b := Ag.Glob.ignoreLine line rel then result := b
  return result

def selectDocs (o : Opts) (cfg : Config) (l : Listing) (langs : List String) : List Doc := Id.run do
  let ignores := ignoreDocs o l
  let paths := (sourcePaths o).map Ag.Glob.normalize
  let globs := o.values "globs"
  let hasPos := globs.any (!·.startsWith "!")
  let noHidden := (o.values "no-ignore").contains "hidden"
  return (l.docs.map (adjustLang cfg)).filter fun d =>
    if paths.contains d.path then true
    else if d.path.endsWith ".git/info/exclude" then false
    else if !Ag.Glob.cliAccept globs d.path then false
    else if hasPos then true
    else
      let typed := langs.any (Ag.Lang.canContain d.lang)
      (typed || langs.isEmpty) && (typed || noHidden || !(Ag.Lang.baseName d.path).startsWith ".") && !ignored o ignores d.path

def globError (o : Opts) : Option Reply :=
  if o.has "stdin" then none else
    (o.values "globs").findSome? fun pat =>
      (Ag.Glob.invalid pat).map fun why =>
        failure 9 "Cannot build glob from CLI flag" "The patterns in --globs is invalid. Please refer to doc and fix the error." "reference/cli.html" ("error parsing glob '" ++ (pat.dropWhile (· == '!')).toString ++ "': " ++ why)

def fileSummary (n skip : Nat) := "sg: summary|file: scannedFileCount=" ++ toString n ++ ",skippedFileCount=" ++ toString skip ++ "\n"

end Ag.Project

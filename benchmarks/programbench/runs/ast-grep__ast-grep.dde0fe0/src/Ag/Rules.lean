import Ag.Types
import Ag.Yaml
import Ag.RuleRegex
import Ag.RuleSchema
import Ag.RuleCheck
import Ag.RuleMatch
import Ag.RuleEdit
namespace Ag.Rules
open Ag.Types Ag.Yaml Ag.RuleSchema Ag.RuleCheck

def configDirs (key yaml : String) : List String := Id.run do
  let some (.ok doc) := (Ag.Yaml.docs yaml).head? | return []
  let t := doc.get key
  return t.items.filterMap (fun v => v.string?.orElse (fun _ => (v.get (if key == "testConfigs" then "testDir" else "path")).string?))

private def valOpt (o : Opts) (k : String) : Option String := (o.get? k).orElse fun _ => o.get? ("--" ++ k)
private def hasOpt (o : Opts) (k : String) := (valOpt o k).isSome

private def overrideSeverity (o : Opts) (r : Rule) := Id.run do
  let mut anyLevel := r.severity
  let mut specific := none
  for k in ["error","warning","info","hint","off"] do
    let vs := o.values k ++ o.values ("--" ++ k)
    if !vs.isEmpty && vs.all (· == "") then anyLevel := k
    if vs.contains r.id && r.id != "" then specific := some k
  return specific.getD anyLevel

private def configUrl := "https://ast-grep.github.io/guide/rule-config.html"
private def stdinUrl := "https://ast-grep.github.io/guide/tooling-overview.html#parse-code-from-stdin"

private def parseErr (path e : String) : Reply := {
  code := 8
  err := "Error: Cannot parse rule " ++ path ++ "\nHelp: The file is not a valid ast-grep rule. Please refer to doc and fix the error.\nSee also: " ++ configUrl ++ "\n\n✖ Caused by\n╰▻ " ++ e ++ "\n\n"
}

private def filterErr (id : String) : Reply := {
  code := 3
  err := "Error: Rule not found: " ++ id ++ "\nHelp: Rule with id '" ++ id ++ "' not found in project configuration. Please make sure it exists.\nSee also: " ++ stdinUrl ++ "\n\n"
}

private def noStdinRule : Reply := {
  code := 3
  err := "Error: Only one rule can scan code from StdIn.\nHelp: Please use \x60--rule path/to/rule.yml\x60 to choose the rule.\nSee also: " ++ stdinUrl ++ "\n\n"
}

private def globErr (p cause : String) : Reply := {
  code := 9
  err := "Error: Cannot parse glob pattern in config\nHelp: The pattern in files/ignore is not a valid glob. Please refer to doc and fix the error.\nSee also: " ++ configUrl ++ "\n\n✖ Caused by\n╰▻ error parsing glob '" ++ p ++ "': " ++ cause ++ "\n\n"
}

private def regexQuote (c : Char) :=
  (if "^$.()|*?+[]{}\\".toList.contains c then "\\" else "") ++ String.singleton c

private def globRe (s : String) : Except Reply Ag.RuleRegex.Expr := do
  let a := s.toList.toArray
  let mut cls := false
  let mut braces := 0
  let mut skip := 0
  let mut rx := "^"
  for i in List.range a.size do
    if i < skip then continue
    let c := a[i]?.getD ' '
    if c == '\\' then
      let some nxt := a[i+1]? | throw (globErr s "dangling '\x5c'")
      rx := rx ++ regexQuote nxt
      skip := i+2
    else if cls then
      rx := rx.push c
      if c == ']' then cls := false
    else if c == '[' then
      cls := true
      if a[i+1]? == some '!' then
        rx := rx ++ "[^"
        skip := i+2
      else rx := rx ++ "["
    else if c == ']' then rx := rx ++ "\\]"
    else if c == '*' then
      if a[i+1]? == some '*' && a[i+2]? == some '/' then
        rx := rx ++ "(.*/)?"
        skip := i+3
      else
        rx := rx ++ ".*"
        if a[i+1]? == some '*' then skip := i+2
    else if c == '?' then rx := rx.push '.'
    else if c == '{' then
      braces := braces+1
      rx := rx.push '('
    else if c == '}' then
      if braces == 0 then throw (globErr s "unopened alternate group; missing '{' (maybe escape '}' with '[}]'?)")
      braces := braces-1
      rx := rx.push ')'
    else if c == ',' && braces > 0 then rx := rx.push '|'
    else rx := rx ++ regexQuote c
  if cls then throw (globErr s "unclosed character class; missing ']'")
  if braces > 0 then throw (globErr s "unclosed alternate group; missing '}' (maybe escape '{' with '[{]'?)")
  return ← (Ag.RuleRegex.compile (rx ++ "$")).mapError (fun _ => globErr s "invalid glob pattern")

structure Loaded where
  rule : Rule
  rewriters : List Rule
  include? : Option (List Ag.RuleRegex.Expr) := none
  exclude : List Ag.RuleRegex.Expr := []

private def cfgCause (msg : String) (no : Nat) (column := 1) :=
  chain ["Fail to parse yaml as RuleConfig", msg ++ (if (no > 1 || column > 1) && !msg.contains " at line " && !msg.contains ", while parsing" then " at line " ++ toString no ++ " column " ++ toString column else "")]

private def parseOne (opts : Opts) (kinds : Kinds) (canon : String → Option String)
    (path source : String) (no : Nat) (y : Except String Val) : Except Reply Loaded := do
  let inputLines := source.splitOn "\n"
  let first := inputLines[no-1]?.getD ""
  let column := (first.toList.takeWhile (· == ' ')).length + 1
  if (stripL first).startsWith "[" then
    throw (parseErr path (cfgCause (invalid (.arr []) "struct SerializableRuleConfig") no column))
  if let .error _ := y then
    for line in (inputLines.drop (no-1)).takeWhile (fun t => trim t != "---") do
      if line == stripL line then
        let key := String.ofList (line.toList.takeWhile (· != ':'))
        let raw := (line.drop (key.length+1)).toString
        let value := stripL raw
        if ["id","message","note","url"].contains key && (value.startsWith "[" || value.startsWith "{") then
          let pos := no + ((inputLines.drop (no-1)).findIdx (· == line))
          let col := line.length - value.length + 1
          let ty := if value.startsWith "[" then "sequence" else "map"
          let why := key ++ ": invalid type: " ++ ty ++ ", expected a string at line " ++ toString pos ++ " column " ++ toString col
          throw (parseErr path (cfgCause why no))
  let v ← y.mapError (fun e => parseErr path (cfgCause e no column))
  let lang ← (schema v no source canon).mapError (fun e => parseErr path (cfgCause e no column))
  let (r,bounded) ← (checked v lang path kinds).mapError (fun e => parseErr path (chain ["Fail to parse yaml as Rule.",e]))
  let vars := knownVars 128 r.body ++ knownVars 128 r.utils ++ knownVars 128 (v.get "constraints")
  let inherited := vars ++ r.transform.map Trans.var
  let mut rewriters := []
  if let some rw := optVal v "rewriters" then
    for sv in rw.items do
      let id := strField sv "id"
      for f in ["id","rule"] do
        unless sv.has f do throw (parseErr path (cfgCause (missing f) no))
      unless (optVal sv "fix").isSome do throw (parseErr path ("Rewriter rule " ++ tick id ++ " should have \x60fix\x60."))
      let _ ← (shapeRule 128 (sv.get "rule") false).mapError (fun e => parseErr path (cfgCause e no))
      let (sr,_) ← (checked sv lang path kinds inherited).mapError (fun e =>
        parseErr path (chain ["Rewriter rule " ++ tick id ++ " is not configured correctly.",e]))
      rewriters := sr :: rewriters
    for tr in r.transform do
      if tr.op == "rewrite" then
        for id in (tr.args.get "rewriters").items do
          unless rewriters.any (fun sr : Rule => sr.id == id.scalar) do
            throw (parseErr path ("Undefined rewriter " ++ tick id.scalar ++ " used in transform."))
  for (k,_) in (v.get "labels").pairs do
    unless vars.contains k do throw (parseErr path ("Label meta-variable " ++ tick k ++ " must be defined in \x60rule\x60 or \x60constraints\x60."))
  unless bounded do throw (parseErr path unboundedMsg)
  return {rule := {r with severity := overrideSeverity opts r}, rewriters := rewriters.reverse}

private def enabledAt (loaded : Loaded) (path : String) :=
  let path := ((path.dropPrefix "./").toString.dropPrefix "/work/").toString
  loaded.include?.all (fun xs => xs.any (fun re => Ag.RuleRegex.accepts re path)) &&
    !loaded.exclude.any (fun re => Ag.RuleRegex.accepts re path)

private def initialRules (o : Opts) (inputs : List (String × String)) (kinds : Kinds)
    (canon : String → Option String) (stdin : Bool) : Except Reply (List Loaded) := do
  let filterRx ← (valOpt o "filter").mapM (fun s => (Ag.RuleRegex.compile s).mapError (fun e =>
    {code := 2, err := "error: invalid value '" ++ s ++ "' for '--filter <REGEX>': " ++ e ++ "\n\nFor more information, try '--help'.\n"}))
  if stdin && !hasOpt o "rule" && !hasOpt o "inline-rules" && !inputs.any (fun x => x.1 == "INLINE_RULES") then
    throw noStdinRule
  let mut all := []
  for (path,src) in inputs do
    for (no,doc) in Ag.Yaml.documents src do
      let loaded ← parseOne o kinds canon path src no doc
      if filterRx.all (fun re => Ag.RuleRegex.accepts re loaded.rule.id) then all := loaded :: all
  if all.isEmpty && filterRx.isSome then throw (filterErr ((valOpt o "filter").getD ""))
  let mut active := []
  for r in all do
    if stdin then active := r :: active
    else if r.rule.severity != "off" then
      let inc ← r.rule.files.mapM (List.mapM globRe)
      let exc ← r.rule.ignores.mapM globRe
      active := {r with include? := inc,exclude := exc} :: active
  return active

private def addHits (doc : Doc) (hs : List Hit) (rev : List Found) : List Found :=
  if hs.isEmpty then rev else
  match rev with
  | x::xs =>
    if x.doc.path == doc.path && x.doc.lang == doc.lang then {x with hits := x.hits ++ hs} :: xs
    else ⟨doc,hs⟩ :: rev
  | [] => [⟨doc,hs⟩]

def scan (o : Opts) (ruleSrcs : List (String × String)) (files : List Doc)
    (find : String → String → String → String → String → List Hit)
    (kinds : String → String → String → List Hit) (canon : String → Option String)
    (subst : String → String → Hit → String) : Except Reply (List Found) := do
  let stdin := hasOpt o "stdin" || files.any (fun d => d.lang.isEmpty && d.path == "STDIN")
  let rs ← initialRules o ruleSrcs kinds canon stdin
  let render := Ag.RuleEdit.adapt subst
  let maxCount := (valOpt o "max-results").bind String.toNat?
  let mut count := 0
  let mut found := []
  for doc in files do
    if maxCount.any (fun m => count >= m) then break
    let language := (canon doc.lang).getD doc.lang
    for loaded in rs do
      if maxCount.any (fun m => count >= m) then break
      let r := loaded.rule
      unless (stdin && doc.lang.isEmpty) || r.lang == language do continue
      unless stdin || enabledAt loaded doc.path do continue
      let document := {doc with lang := r.lang}
      let ctx := Ag.RuleMatch.mkCtx document r.utils find kinds
      let hits := (Ag.RuleMatch.matchRule ctx r).map (Ag.RuleMatch.expanded ctx r.fixer)
      let limited := match maxCount with | some n => hits.take (n-count) | none => hits
      let aux := Ag.RuleEdit.rewriterEdits ctx loaded.rewriters
      let marked := limited.map (Ag.RuleEdit.annotate r render aux document)
      count := count + marked.length
      found := addHits document marked found
  return found.reverse

end Ag.Rules

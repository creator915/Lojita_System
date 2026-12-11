import Std
import Ag.Types
import Ag.Files
import Ag.Lang
import Ag.Glob
import Ag.Project
import Ag.Regions
import Ag.Yaml
import Ag.RuleRegex
namespace Ag.Engine
open Ag.Types Ag.Files Ag.Project

abbrev Find := String → String → String → String → String → List Hit
abbrev RuleTexts := List (String × String)
structure Backend where
  find : Find
  validate : String → String → Option String → Option Reply
  debug : String → String → String → Option String → Bool → String → String
  warning : String → String → String
  render : Opts → List Found → Reply
  subst : String → String → Hit → String
  scan : Opts → RuleTexts → List Doc → Except Reply (List Found)
  other : Opts → List Doc → String → Reply

def inspecting (o : Opts) := o.get "inspect" "nothing" != "nothing"
def entity (o : Opts) := o.get "inspect" == "entity"

def errBefore (s : String) (r : Reply) : Reply := {r with err := s ++ r.err}

def langOpt (o : Opts) : String := ((o.get? "lang").bind Ag.Lang.canon).getD ""

def runDebug (bk : Backend) (o : Opts) (lang : String) : String :=
  if let some fmt := o.get? "debug-query" then bk.debug lang (o.get "pattern") fmt (o.get? "selector")
    (o.get "color" == "always" || o.get "color" == "ansi" || o.get "color" "auto" == "auto" && o.has "tty" && !o.has "no-color") (o.get "strictness" "smart")
  else ""

def early (bk : Backend) (o : Opts) (cfg : Config) : Option Reply := Id.run do
  if o.cmd == "run" || o.cmd == "new" then
    if let some l := o.get? "lang" then
      if (Ag.Lang.canon l).isNone then return some (invalidLang l)
  if let some r := cfgError cfg then return some r
  if o.cmd == "lsp" && cfg.path.isEmpty then return some noProject
  if !(["run","scan"].contains o.cmd) then return none
  let trace := traceProject o cfg
  let lang := langOpt o
  let deb := if o.cmd == "run" && !lang.isEmpty then runDebug bk o lang else ""
  if o.has "stdin" && o.has "interactive" then return some (errBefore trace stdinInteractive)
  if o.cmd == "run" && !lang.isEmpty then
    if let some e := bk.validate lang (o.get "pattern") (o.get? "selector") then return some (errBefore (trace ++ deb) e)
  if o.has "stdin" then
    if o.has "interactive" then return some (errBefore trace stdinInteractive)
    if o.cmd == "run" && lang.isEmpty then return some (errBefore trace stdinLang)
    if o.cmd == "scan" && !o.has "rule" && !o.has "inline-rules" then return some (errBefore trace stdinRule)
  if o.cmd == "run" then
    if let some r := globError o then return some (errBefore (trace ++ deb) r)
  if o.cmd == "scan" && cfg.path.isEmpty && !o.has "rule" && !o.has "inline-rules" then return some (errBefore trace noProject)
  return none

def findHits (bk : Backend) (o : Opts) (d : Doc) : List Hit :=
  let allHits := bk.find d.lang (o.get "pattern") (o.get "strictness" "smart") (o.get "selector") d.src
  let hits := if !(o.get "pattern").contains "$" && !(bk.warning d.lang (o.get "pattern")).isEmpty then allHits.filter (fun h => (slice d.src h.span).trimAscii == (o.get "pattern").trimAscii) else allHits
  if let some rw := o.get? "rewrite" then hits.map fun h => {h with replacement := some (bk.subst d.src rw h)} else hits

private def regionHit (rs : List Ag.Regions.Region) (h : Hit) :=
  rs.any (fun r => r.span.lo ≤ h.span.lo && h.span.hi ≤ r.span.hi)

def findFile (bk : Backend) (o : Opts) (lang : String) (d : Doc) (stdin : Bool) : List Found :=
  let regions := if stdin then [] else Ag.Regions.injections d
  let base := if lang != "" && lang != d.lang || d.lang.isEmpty || d.src.isEmpty then []
    else if !stdin && lang.isEmpty && (bk.validate d.lang (o.get "pattern") (o.get? "selector")).isSome then []
    else
      let hits := findHits bk o d
      [({ doc := d, hits := if d.lang == "Html" && !regions.isEmpty && lang == "" then hits.filter (!regionHit regions ·) else hits } : Found)]
  let extra := regions.filterMap fun reg =>
    if lang != "" && lang != reg.lang then none else
      let d' := Ag.Regions.project d reg
      let hits := (findHits bk o d').map (Ag.Regions.shift reg.span.lo)
      some ({doc := {d with lang := reg.lang}, hits} : Found)
  base ++ extra

def run (bk : Backend) (o : Opts) (cfg : Config) (ls : Listing) (input : String) : Reply :=
  let lang := langOpt o
  let stdin := o.has "stdin"
  let docs := if stdin then [({path := "STDIN", src := input, lang} : Doc)]
    else selectDocs o cfg ls (if lang.isEmpty then [] else [lang])
  let batches := docs.flatMap (fun d => findFile bk o lang d stdin)
  let r := bk.render o batches
  let trace := traceProject o cfg ++ runDebug bk o lang ++ walkErrors ls
  let files := if !entity o || stdin then "" else String.join (docs.filterMap (fun d =>
    if d.lang.isEmpty then none else some ("sg: entity|file|" ++ d.path ++ ": language=" ++ d.lang ++ "\n")))
  let skipped := if !inspecting o then 0 else (docs.filter (fun d =>
    !d.lang.isEmpty && (d.src.isEmpty || lang.isEmpty && (bk.validate d.lang (o.get "pattern") (o.get? "selector")).isSome))).length
  let summary := if inspecting o then fileSummary (if stdin then 0 else docs.length) (if stdin then 0 else skipped) else ""
  let warning := if !lang.isEmpty && r.code == 1 then bk.warning lang (o.get "pattern") else ""
  {r with err := trace ++ files ++ r.err ++ summary ++ warning, code := if warning.isEmpty then r.code else 0}

structure Info where
  id : String
  lang : String
  severity : String
  files : List String
  ignores : List String

def severity (o : Opts) (id dflt : String) : String :=
  let levels := ["off","hint","info","warning","error"]
  let named := levels.find? fun sev => (o.values sev).contains id
  let all := levels.find? fun sev => !(o.values sev).isEmpty && (o.values sev).all (· == "")
  named.getD (all.getD dflt)

def infoOf (o : Opts) (v : Ag.Yaml.Val) : Info :=
  let id := (v.get "id").scalar
  let lang := (Ag.Lang.canon (v.get "language").scalar).getD ""
  let sev := ((v.get? "severity").map Ag.Yaml.Val.scalar).getD "hint"
  ⟨id,lang,severity o id sev,(v.get "files").items.map Ag.Yaml.Val.scalar,(v.get "ignores").items.map Ag.Yaml.Val.scalar⟩

def applies (i : Info) (d : Doc) :=
  d.lang == i.lang && (i.files.isEmpty || i.files.any (Ag.Glob.matchesPath · d.path)) && !i.ignores.any (Ag.Glob.matchesPath · d.path)

def scanEntities (docs : List Doc) (infos : List Info) : String :=
  String.join (docs.filterMap (fun d =>
    if d.lang.isEmpty || d.src.isEmpty then none else
    let langs := d.lang :: ((Ag.Regions.injections d).map Ag.Regions.Region.lang)
    some (String.join (langs.map fun l =>
      let count := (infos.filter (fun i => applies i {d with lang := l})).length
      "sg: entity|file|" ++ d.path ++ ": language=" ++ l ++ ",appliedRuleCount=" ++ toString count ++ "\n"))))

def applyLimit (n : Nat) (xs : List Found) : List Found :=
  match xs with
  | [] => []
  | x::rest =>
    if n == 0 then [] else
    let hits := x.hits.take n
    {x with hits} :: applyLimit (n-hits.length) rest

private def testRegex (f s : String) : Bool :=
  ((Ag.RuleRegex.compile f).toOption.map (fun e => Ag.RuleRegex.accepts e s)).getD false

def scan (bk : Backend) (o : Opts) (cfg : Config) (ls rl : Listing) (input : String) : Reply := Id.run do
  let trace := traceProject o cfg
  let rr := rulesInput o cfg rl
  let .ok rs := rr | return errBefore trace (match rr with | .error e => e | .ok _ => {})
  let stdin := o.has "stdin"
  let allInfo := (rs.flatMap (fun (_,v) => (Ag.Yaml.docs v).filterMap Except.toOption)).map (infoOf o)
  let infos := allInfo.filter (fun i => i.severity != "off" && (o.get? "filter").all (fun f => testRegex f i.id))
  let phases := if entity o && !stdin then String.join (infos.map fun i => "sg: entity|rule|" ++ i.id ++ ": finalSeverity=" ++ i.severity.capitalize ++ "\n") else ""
  let docs := if stdin then [({path := "STDIN",src := input, lang := ""} : Doc)] else selectDocs o cfg ls (infos.map Info.lang)
  let output := bk.scan o rs docs
  let .ok batches := output | return errBefore trace (match output with | .error e => e | .ok _ => {})
  if let some e := globError o then return errBefore (trace ++ phases) e
  let mut allBatches := batches
  for d in docs do
    for reg in Ag.Regions.injections d do
      let collapsed := bk.scan o rs [Ag.Regions.project d reg]
      if let .ok more := collapsed then
        allBatches := allBatches ++ more.map (fun f => {doc := {d with lang := reg.lang}, hits := f.hits.map (Ag.Regions.shift reg.span.lo)})
  let batches := if let some num := (o.get "max-results").toNat? then applyLimit num allBatches else allBatches
  let r := bk.render o batches
  if stdin then return errBefore trace r
  let entities := if entity o then scanEntities docs infos else ""
  let endTrace := if inspecting o then fileSummary docs.length (docs.filter (fun d => !d.lang.isEmpty && d.src.isEmpty)).length ++
    "sg: summary|rule: effectiveRuleCount=" ++ toString infos.length ++ ",skippedRuleCount=" ++ toString (allInfo.length-infos.length) ++ "\n" else ""
  let errs := trace ++ phases ++ walkErrors ls ++ entities
  let (first,last) := match r.err.splitOn "Error: " with
    | s::rs => (s, if rs.isEmpty then "" else "Error: " ++ String.intercalate "Error: " rs)
    | [] => ("","")
  return {r with err := errs ++ first ++ endTrace ++ last}


def interactiveGroups (bk : Backend) (o : Opts) (cfg : Config) (ls rl : Listing) : Except Reply (List Found) := do
  if o.cmd == "run" then
    let lang := langOpt o
    let docs := selectDocs o cfg ls (if lang.isEmpty then [] else [lang])
    return docs.flatMap (fun d => findFile bk o lang d false)
  let rs ← rulesInput o cfg rl
  let infos := ((rs.flatMap (fun (_,s) => (Ag.Yaml.docs s).filterMap Except.toOption)).map (infoOf o)).filter (fun i => i.severity != "off")
  let docs := selectDocs o cfg ls (infos.map Info.lang)
  let mut result ← bk.scan o rs docs
  if let some e := globError o then throw e
  for d in docs do
    for reg in Ag.Regions.injections d do
      if let .ok more := bk.scan o rs [Ag.Regions.project d reg] then
        result := result ++ more.map (fun f => {doc := {d with lang := reg.lang},hits := f.hits.map (Ag.Regions.shift reg.span.lo)})
  return result

def finish (bk : Backend) (o : Opts) (cfg : Config) (ls rl : Listing) (stdin : Option String) : Reply :=
  if ["run","scan"].contains o.cmd && o.has "stdin" && stdin.isNone then
    {code := 1, err := traceProject o cfg ++ "Error: stream did not contain valid UTF-8\n"}
  else if o.cmd == "run" then run bk o cfg ls (stdin.getD "")
  else if o.cmd == "scan" then scan bk o cfg ls rl (stdin.getD "")
  else
    let extras := if cfg.path.isEmpty || ls.docs.any (fun d => d.path == cfg.path) then []
      else [({path := cfg.path,src := cfg.yaml, lang := "Yaml"} : Doc)]
    let dirs := ls.dirs.map fun d => ({path := d ++ "/",src := ""} : Doc)
    let o := {o with kv := o.kv ++ ls.dirs.map (fun d => ("dir",d))}
    bk.other o (ls.docs ++ extras ++ dirs) (stdin.getD "")

end Ag.Engine

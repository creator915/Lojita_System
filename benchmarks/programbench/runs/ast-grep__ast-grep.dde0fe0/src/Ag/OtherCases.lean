import Ag.Types
import Ag.OtherBase
import Ag.OtherYaml
import Ag.OtherMatch
import Ag.OtherSnapshot
namespace Ag.OtherCases

open Ag.Types Ag.OtherYaml Ag.OtherBase Ag.OtherSnapshot

structure RuleInfo where
  id : String
  yaml : Doc
  tree : Val
  lang : String
  deriving Inhabited

structure CaseInfo where
  id : String
  dir : String
  valid : List String
  invalid : List String
  deriving Inhabited

abbrev Baseline := List (String × Shot)
structure Suite where
  tests : List CaseInfo := []
  snaps : List (String × Baseline) := []
  deriving Inhabited

def notFoundRule (re : String) := fmtError 3 ("Rule not found: " ++ re)
  ("Rule with id '" ++ re ++ "' not found in project configuration. Please make sure it exists.") "guide/tooling-overview.html#parse-code-from-stdin"

def ruleError (p : String) (causes : List String) := fmtError 8 ("Cannot parse rule " ++ p)
  "The file is not a valid ast-grep rule. Please refer to doc and fix the error." "guide/rule-config.html" causes
def testError (p why : String) := fmtError 8 ("Cannot parse test case " ++ p)
  "The file is not a valid ast-grep test case. Please refer to doc and fix the error." "guide/test-rule.html" [why]
def dirError (p : String) (util : Bool) :=
  fmtError 6 ("Cannot read rule directory " ++ (if util then "" else p)) "The rule directory cannot be read or traversed" ""
    [p ++ ": IO error for operation on " ++ p ++ ": " ++ osMissing]

def yamlFile (p : String) := p.endsWith ".yaml" || p.endsWith ".yml"

def ignoreBy (pat p : String) : Bool :=
  if pat.isEmpty || pat.startsWith "#" || pat.startsWith "!" then false else
  let p' := (p.splitOn "/").getLastD p
  let first := (pat.splitOn "*").headD ""
  let last := (pat.splitOn "*").getLastD ""
  if pat.contains "*" then p'.startsWith first && p'.endsWith last else p == pat || p' == pat || p.startsWith (join pat "")

def dirDocs (o : Opts) (fs : List Doc) (dir : String) (util := false) : Except Reply (List Doc) := do
  if !hasDir o fs dir && (docAt? o fs dir).isNone then throw (dirError dir util)
  let base := absPath o dir
  let ignored := fs.filter (fun d => (d.path.splitOn "/").getLast? == some ".ignore")
  return (filesIn o fs dir).filterMap (fun d => Id.run do
    if !yamlFile d.path then return none
    let a := absPath o d.path
    for ign in ignored do
      let rel := join (absPath o (parent ign.path)) ""
      if a.startsWith rel && (lines ign.src).any (fun pat => ignoreBy pat ((a.drop rel.length).toString)) then return none
    let path := if a == base then dir else join dir ((a.drop (join base "").length).toString)
    return some { d with path })

def loadUtils (o : Opts) (fs : List Doc) (p : Project) : Except Reply (List String) := do
  let mut ids := []
  for dir in p.utilDirs do
    for d in ← dirDocs o fs (projectDir p dir) true do
      for part in docParts d.src do
        let v := parse part
        for k in ["id","language","rule"] do
          if !v.has k then throw (errorReply 1 ("Error: missing field `" ++ k ++ "`\n"))
        ids := v.get "id" :: ids
  return ids

def expectedRule := "`pattern`, `kind`, `regex`, `nthChild`, `range`, `inside`, `has`, `precedes`, `follows`, `all`, `any`, `not`, `matches`"

def loadRule (d : Doc) (utils : List String) : Except Reply RuleInfo := do
  let v := parse d.src
  let bad := fun s => ruleError d.path ["Fail to parse yaml as RuleConfig",s]
  let invalid := fun cs => ruleError d.path (["Fail to parse yaml as Rule.","`rule` is not configured correctly."] ++ cs)
  match v with
  | .arr _ | .atom _ => throw (bad ("invalid type: " ++ typeText v ++ ", expected struct SerializableRuleConfig"))
  | _ => pure ()
  if !v.has "language" then throw (bad "missing field `language`")
  let some lang := canonicalLang (v.get "language") | throw (bad "data did not match any variant of untagged enum SgLang")
  if !v.has "rule" then throw (bad "missing field `rule`")
  let r := v.field "rule"
  for (k,_) in r.pairs do
    if !["pattern","kind","regex","nthChild","range","inside","has","precedes","follows","all","any","not","matches"].contains k then
      throw (bad ("unknown field `" ++ k ++ "`, expected one of " ++ expectedRule))
  if !["error","warning","info","hint","off"].contains (v.get "severity" "hint") then
    throw (bad ("severity: unknown variant `" ++ v.get "severity" ++ "`, expected one of `hint`, `info`, `warning`, `error`, `off`" ++ valLoc d.src "severity"))
  if r.pairs.isEmpty then throw (invalid ["Rule must have one positive matcher."])
  if r.has "matches" then
    let m := r.get "matches"
    if !(utils.contains m || (v.field "utils").has m) then throw (invalid ["Rule contains invalid matches reference.","Rule `" ++ m ++ "` is not defined."])
  let kind := r.get "kind"
  if kind.contains "invalid" || kind.contains "nonexistent" || kind.contains "not_a_" || kind == "foo" then
    throw (invalid ["Rule contains invalid kind matcher.","Invalid Kind","Kind `" ++ kind ++ "` is invalid."])
  let pat := r.get "pattern"
  if pat == "Your Rule Pattern here..." || (!pat.isEmpty && Ag.OtherMatch.metavar pat) ||
      !(["kind","pattern","all","any","matches"].any r.has) then
    throw (ruleError d.path ["Rule must specify a set of AST kinds to match. Try adding `kind` rule."])
  if (pat.splitOn ";").length > 2 && !pat.contains "{" then
    throw (invalid ["Rule contains invalid pattern matcher.","Multiple AST nodes are detected. Please check the pattern source `" ++ pat ++ "`."])
  let filename := (d.path.splitOn "/").getLastD ""
  let id := v.get "id" (String.intercalate "." ((filename.splitOn ".").dropLast))
  return { id, yaml := d, tree := v, lang }

def rules (o : Opts) (fs : List Doc) (p : Project) : Except Reply (List RuleInfo) := do
  let utils ← loadUtils o fs p
  let mut results : List RuleInfo := []
  for dir in p.ruleDirs do
    for d in ← dirDocs o fs (projectDir p dir) do
      for part in docParts d.src do
        let r ← loadRule {d with src := part} utils
        if (o.get? "filter").isSome && !(Ag.OtherMatch.regex (o.get "filter") r.id) then continue
        if results.any (fun a => a.id == r.id) then throw (fmtError 8 ("Duplicate rule id `" ++ r.id ++ "` is found")
          "Multiple rule files have the same id. Please add a unique `id` field to each rule." "guide/rule-config.html")
        results := r :: results
  if results.isEmpty && o.has "filter" then throw (notFoundRule (o.get "filter"))
  return results.filter fun r => o.has "include-off" || r.tree.get "severity" != "off"

def testCases (o : Opts) (fs : List Doc) (p : Project) : Except Reply Suite := do
  let tests := match o.get? "test-dir" with
    | some t => [(join (cwd o) t, o.get "snapshot-dir" "__snapshots__")]
    | none => p.tests.map (fun (t,s) => (projectDir p t,s))
  let mut ret : Suite := {}
  for (dir,snapDir) in tests do
    let snap := join dir snapDir
    for d in ← dirDocs o fs dir do
      for part in docParts d.src do
        let v := parse part
        let isSnap := (absPath o d.path).startsWith (join (absPath o snap) "")
        let err := testError d.path
        match v with
        | .obj _ | .nil => pure ()
        | _ => throw (err ("invalid type: " ++ typeText v ++ ", expected struct " ++ (if isSnap then "TestSnapshots" else "TestCase")))
        for (key, fld) in v.pairs do
          if (v.pairs.filter (fun a => a.1 == key)).length > 1 && ["id","valid","invalid","snapshots"].contains key then
            throw (err ("duplicate field `" ++ key ++ "`"))
          if key == "id" then
            match fld with
            | .obj _ | .arr _ => throw (err ("id: invalid type: " ++ typeText fld ++ ", expected a string" ++ valLoc part key))
            | _ => pure ()
          if !isSnap && (key == "valid" || key == "invalid") then
            match fld with
            | .arr ls =>
              for (x,i) in ls.zipIdx do
                match x with
                | .arr _ | .obj _ => throw (err (key ++ "[" ++ toString i ++ "]: invalid type: " ++ typeText x ++ ", expected a string" ++ valLoc part key true))
                | _ => pure ()
            | .nil => pure ()
            | _ => throw (err (seqErr part key fld))
        if !v.has "id" then throw (err "missing field `id`")
        let id := v.get "id"
        if isSnap then
          if !v.has "snapshots" then throw (err "missing field `snapshots`")
          for (k,shot) in (v.field "snapshots").pairs do
            if !shot.has "labels" then throw (err ("snapshots." ++ k ++ ": missing field `labels`" ++ valLoc part k))
          let baseline := (v.field "snapshots").pairs.map fun (k,x) => (k, fromTree x)
          ret := {ret with snaps := (id,baseline)::ret.snaps}
        else if !o.has "filter" || Ag.OtherMatch.regex (o.get "filter") id then
          ret := {ret with tests := ⟨id,snap,(v.field "valid").strings,(v.field "invalid").strings⟩ :: ret.tests}
  return { ret with tests := ret.tests.reverse }

end Ag.OtherCases

import Ag.Yaml
namespace Ag.RuleSchema
open Ag.Yaml

def tick (s : String) := "\x60" ++ s ++ "\x60"
def chain (xs : List String) := String.intercalate "\n╰▻ " xs
def untag (name : String) := "data did not match any variant of untagged enum " ++ name
def missing (s : String) := "missing field " ++ tick s

def typeName : Val → String
  | .obj _ => "map" | .arr _ => "sequence" | .nil => "unit value"
  | .str s => "string " ++ reprStr s
  | .atom s => if s.toLower == "null" || s == "~" then "unit value" else
    (if s.toInt?.isSome then "integer " else if ["true","false"].contains s.toLower then "boolean " else "floating point ") ++ tick s.toLower

def invalid (v : Val) (expect : String) := "invalid type: " ++ typeName v ++ ", expected " ++ expect
def optVal (v : Val) (k : String) := (v.get? k).filter (fun x => !x.null?)
def strField (v : Val) (k : String) (d := "") := ((v.get? k).map Val.scalar).getD d
def relations := ["inside","has","precedes","follows"]
def fields := ["pattern","kind","regex","nthChild","range"] ++ relations ++ ["all","any","not","matches"]
def asRule (v : Val) : Val := if v.seq? then .obj (fields.zip v.items) else v

def unknownField (k : String) :=
  "unknown field " ++ tick k ++ ", expected one of " ++ String.intercalate ", " (fields.map tick)
def sevNames := ["hint","info","warning","error","off"]

def duplicate? (keys : List String) := Id.run do
  let mut seen : List String := []
  for k in keys do
    if seen.contains k then return some ("duplicate field " ++ tick k)
    seen := k :: seen
  return none

def patSrc (p : Val) := p.string?.getD (strField p "context")
def patSel (p : Val) := strField p "selector"
def patStrict (p : Val) := strField p "strictness" "smart"
def onlyFields (p : Val) (names : List String) := p.pairs.all (fun kv => names.contains kv.1)
def okPattern (p : Val) :=
  p.string?.isSome || p.map? && (p.get "context").string?.isSome &&
    onlyFields p ["context","selector","strictness"] &&
    (optVal p "selector").all (fun t => t.string?.isSome) &&
    (optVal p "strictness").all (fun t => ["smart","cst","ast","relaxed","signature","template"].contains t.scalar)

def position (v : Val) : Option (Nat × Nat) :=
  let vs := if v.map? then [v.get "line",v.get "column"] else v.items
  match vs with
  | [a,b] => do return (← a.scalar.toNat?, ← b.scalar.toNat?)
  | _ => none

def nthPos (v : Val) := if v.map? then v.get "position" else v

def cutRelations (v : Val) : Val := .obj (v.pairs.filter (fun p => fields.contains p.1))

def shapeRule : Nat → Val → Bool → Except String Unit
  | 0,_,_ => .error "rule nesting limit exceeded"
  | n+1,v,rel => do
    let v := if rel then v else asRule v
    unless v.map? do throw (invalid v (if rel then "struct Relation" else "struct SerializableRule"))
    if let some err := duplicate? (v.pairs.map Prod.fst) then throw err
    for (k,t) in v.pairs do
      if fields.contains k && t.null? then throw "Maybe field cannot be null."
      if k == "pattern" then
        unless okPattern t do throw (untag "PatternStyle")
      else if ["kind","regex","matches"].contains k || rel && k == "field" then
        unless t.string?.isSome do throw (invalid t "a string")
      else if ["any","all"].contains k then
        unless t.seq? do throw (invalid t "a sequence")
        for p in t.items do shapeRule n p false
      else if k == "not" then shapeRule n t false
      else if relations.contains k then shapeRule n t true
      else if k == "range" then
        unless t.map? do throw (invalid t "struct SerializableRange")
        for idx in ["start","end"] do
          let some p := t.get? idx | throw (missing idx)
          if !(p.map? || p.seq?) then throw (invalid p "struct SerializablePosition")
          if p.map? && !p.has "line" then throw (missing "line")
          if p.map? && !p.has "column" then throw (missing "column")
          let vals := if p.seq? then p.items else [p.get "line",p.get "column"]
          for item in vals do
            if item.string?.isSome || item.scalar.toInt?.isNone then throw (invalid item "usize")
            if item.scalar.startsWith "-" then throw ("invalid value: " ++ typeName item ++ ", expected usize")
          if (position p).isNone then throw (invalid p "struct SerializablePosition")
      else if k == "nthChild" then
        let p := nthPos t
        if p.string?.isNone && p.scalar.toNat?.isNone then throw (untag "SerializableNthChild")
        if let some ofr := t.get? "ofRule" then shapeRule n ofr false
      else if k == "stopBy" && rel then
        if t.map? then shapeRule n t false
        else if t.string?.isNone then throw (invalid t "\x60neighbor\x60, \x60end\x60 or a rule object")
        else unless ["neighbor","end"].contains t.scalar do
          throw ("unknown variant " ++ tick t.scalar ++ ", expected \x60neighbor\x60, \x60end\x60 or a rule object")
      else unless rel do throw (unknownField k)

def transforms := ["substring","replace","convert","rewrite"]
def casesAllowed := ["lowerCase","upperCase","capitalize","camelCase","snakeCase","kebabCase","pascalCase"]

def okTrans (t : Val) := Id.run do
  if t.string?.isSome then return true
  let [(k,d)] := t.pairs | return false
  if !transforms.contains k || (d.get "source").string?.isNone then return false
  if k == "convert" then
    if !casesAllowed.contains (strField d "toCase") then return false
    if let some sep := optVal d "separatedBy" then
      return sep.seq? && sep.items.all (fun v => ["dash","dot","slash","space","underscore","caseChange"].contains v.scalar)
  if k == "replace" then return (d.get "replace").string?.isSome && (d.get "by").string?.isSome
  if k == "substring" then
    for f in ["startChar","endChar"] do
      if let some pt := optVal d f then
        if pt.string?.isSome || pt.scalar.toInt?.isNone then return false
  if k == "rewrite" then return (d.get "rewriters").seq? && (d.get "rewriters").items.all (fun x : Val => x.string?.isSome)
  return true

def okFix (t : Val) := t.string?.isSome || (t.get "template").string?.isSome ||
  t.seq? && t.items.all (fun v : Val => (v.get "template").string?.isSome)
def fixText (t : Val) := t.string?.orElse (fun _ => (t.get "template").string?)

private def topLocation (lines : List String) (start : Nat) (k : String) :=
  let ls := (lines.drop (start-1)).takeWhile (fun s => Ag.Yaml.trim s != "---")
  let idx := ls.findIdx (fun s => (Ag.Yaml.stripL s).startsWith (k++":"))
  let l := ls[idx]?.getD ""
  let col := (l.toList.takeWhile (· != ':')).length + 1
  let val := (l.drop col).toString
  let more := (val.toList.takeWhile (· == ' ')).length
  if val.trimAscii.isEmpty && idx+1 < ls.length then
    let next := ls[idx+1]?.getD ""
    " at line " ++ toString (start+idx+1) ++ " column " ++ toString ((next.toList.takeWhile (· == ' ')).length+1)
  else " at line " ++ toString (start+idx) ++ " column " ++ toString (col+more+1)


def labelLoc (src : String) (start : Nat) (name key : String) : String := Id.run do
  let ls := src.splitOn "\n"
  let hasKey := fun (k l : String) => (l.splitOn (k ++ ":")).length > 1
  let part := (ls.drop (start-1)).dropWhile (!hasKey "labels" ·)
  let rest := part.dropWhile (!hasKey name ·)
  let rest := if key.isEmpty then rest else rest.dropWhile (!hasKey key ·)
  let some line := rest.head? | return ""
  let k := if key.isEmpty then name else key
  let tail := String.intercalate (k ++ ":") ((line.splitOn (k ++ ":")).drop 1)
  let loc := if tail.trimAscii.isEmpty && rest.length > 1 then
    (ls.length - rest.length + 2, ((rest.getD 1 "").toList.takeWhile (· == ' ')).length+1)
    else (ls.length-rest.length+1, line.length-tail.trimAsciiStart.toString.length+1)
  return " at line " ++ toString loc.1 ++ " column " ++ toString loc.2

def topFields := ["id","message","url","severity","note","files","ignores","metadata","labels","rewriters"]

def schema (v : Val) (start : Nat) (src : String) (canon : String → Option String) : Except String String := do
  if !(match v with | .obj _ | .nil => true | _ => false) then throw (invalid v "struct SerializableRuleConfig")
  if let some err := duplicate? (v.pairs.map Prod.fst) then throw err
  for (k,p) in v.pairs do
    if topFields.contains k then
      let bad := match k with
        | "severity" => if !sevNames.contains p.scalar then some (if p.string?.isSome then
            "unknown variant " ++ tick p.scalar ++ ", expected one of " ++ String.intercalate ", " (sevNames.map tick)
          else invalid p "enum Severity") else none
        | "files" | "ignores" | "rewriters" => if !p.seq? && !p.null? then some (invalid p "a sequence") else none
        | "metadata" | "labels" => if !p.map? && !p.null? then some (invalid p "a map") else none
        | _ => if p.map? || p.seq? then some (invalid p "a string") else none
      if let some e := bad then throw (k ++ ": " ++ e ++ topLocation (src.splitOn "\n") start k)
  for (name,m) in (v.get "labels").pairs do
    let ctx := "labels." ++ name
    let where_ := labelLoc src start name
    unless m.map? do throw (ctx ++ ": " ++ invalid m "struct LabelConfig" ++ where_ "")
    let some typ := m.get? "style" | throw (ctx ++ ": " ++ missing "style" ++ where_ "")
    unless ["primary","secondary"].contains typ.scalar do
      throw (ctx ++ ".style: unknown variant " ++ tick typ.scalar ++ ", expected " ++ tick "primary" ++ " or " ++ tick "secondary" ++ where_ "style")
    if let some msg := optVal m "message" then
      if msg.seq? || msg.map? then throw (ctx ++ ".message: " ++ invalid msg "a string" ++ where_ "message")
  let some language := v.get? "language" | throw (missing "language")
  let some lang := canon language.scalar | throw (untag "SgLang")
  let some rule := v.get? "rule" | throw (missing "rule")
  shapeRule 128 rule false
  for key in ["constraints","utils"] do
    if let some d := optVal v key then
      unless d.map? do throw (invalid d "a map")
      for (_,expr) in d.pairs do shapeRule 128 expr false
  if let some d := optVal v "transform" then
    unless d.map? do throw (invalid d "a map")
    for (_,t) in d.pairs do unless okTrans t do throw (untag "Transformation")
  if let some f := optVal v "fix" then unless okFix f do throw (untag "SerializableFixer")
  return lang

end Ag.RuleSchema

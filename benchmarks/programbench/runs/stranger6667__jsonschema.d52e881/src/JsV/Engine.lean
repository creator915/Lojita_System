import JsV.Types
import JsV.Reference
namespace JsV.Engine
open JsV.Types JsV.Reference

def keyOrder := ["type","const","enum","minimum","maximum","exclusiveMinimum","exclusiveMaximum","multipleOf",
  "minLength","maxLength","minItems","maxItems","minProperties","maxProperties","required","dependentRequired",
  "pattern","format","contentEncoding","contentMediaType","uniqueItems","properties","patternProperties","additionalProperties",
  "propertyNames","items","prefixItems","additionalItems","contains","dependencies","dependentSchemas","allOf",
  "anyOf","oneOf","not","if","unevaluatedProperties","unevaluatedItems","$ref","$recursiveRef","$dynamicRef"]

def known (draft : Nat) (k : String) : Bool :=
  if k == "id" then draft == 4
  else if k == "$id" then draft != 4
  else if ["const","contains","propertyNames"].contains k then draft >= 6
  else if ["contentEncoding","contentMediaType"].contains k then draft == 6 || draft == 7
  else if ["if","then","else"].contains k then draft >= 7
  else if ["$recursiveAnchor","$recursiveRef"].contains k then draft >= 2019
  else if ["$dynamicAnchor","$dynamicRef"].contains k then draft == 2020
  else if ["$anchor","$defs","minContains","maxContains","dependentSchemas","dependentRequired",
      "unevaluatedItems","unevaluatedProperties","prefixItems"].contains k then draft >= 2019
  else keyOrder.contains k || k == "$schema"
def annotations (cfg : Cfg) (s : J) (onlyRef : Bool) : Option J :=
  let xs := s.members.filter (fun (k,_) => if onlyRef then k != "$ref" else !known cfg.draft k)
  if xs.isEmpty then none else some (.obj xs)

def comb (go : Recur) (s i : J) (l : Loc) (k : String) : Option Node := Id.run do
  let v := s.get k
  let loc := l.kw k
  if k == "not" then
    let n := go v i loc
    return some (leaf loc k (if n.valid then [v.render ++ " is not allowed for " ++ i.render] else []))
  if k == "if" then
    if !(s.has "then" || s.has "else") then return none
    let test := go v i loc
    let branchName := if test.valid then "then" else "else"
    let ns := (if test.valid then [test] else []) ++
      (match s.get? branchName with
      | none => []
      | some b => [go b i (l.kw branchName)])
    return some (group loc ns)
  if !["allOf","anyOf","oneOf"].contains k then return none
  let branches := v.elems.zipIdx.map fun (j,idx) => go j i (loc.kw (toString idx))
  if k == "allOf" then return some (group loc branches)
  let wins := branches.filter (·.valid)
  if wins.isEmpty then
    let msg := i.render ++ " is not valid under any of the schemas listed in the '" ++ k ++ "' keyword"
    return some { loc, valid := false, kids := branches, msgs := [msg] }
  if k == "oneOf" && wins.length != 1 then
    let msg := i.render ++ " is valid under more than one of the schemas listed in the 'oneOf' keyword"
    return some { loc, valid := false, kids := wins, msgs := [msg], errors := [(k,["more than one subschema succeeded"])] }
  return some (group loc (if k == "anyOf" then wins.take 1 else wins))

abbrev Apply := Cfg → Recur → J → J → Loc → String → Option Node

def resolveDynamic (docs : Table) (scope : List String) (ref k : String) (t : Target) : Target := Id.run do
  if k == "$dynamicRef" && ref.contains '#' && !t.ptr.startsWith "/" && t.sch.has "$dynamicAnchor" then
    let frag := (splitFirst ref "#").2
    for a in scope do
      if let some j := docs.lookup (a ++ "#" ++ frag) then
        return ⟨j,parentAt docs (a ++ "#" ++ frag) a,""⟩
  if k == "$recursiveRef" && (t.sch.get "$recursiveAnchor").render == "true" then
    for a in scope do
      if let some j := docs.lookup a then
        if (j.get "$recursiveAnchor").render == "true" then return ⟨j,parentAt docs a a,""⟩
  return t

def runGo (applyK : Apply) (cfg : Cfg) (docs : Table) : Nat → Nat → List String → List (String × String) → Recur
  | 0, _, _, _, _, _, l => { loc := l }
  | n+1, dialect, scope, visited, s, i, parent => Id.run do
    let dialect := (embeddedDraft s).getD dialect
    let cfg := if parent.ev.isEmpty then cfg else {cfg with draft := (embeddedDraft s).getD cfg.draft}
    let l := {parent with base := schemaBase cfg.draft parent.base s}
    if let .bool b := s then
      return if b then {loc := l} else leaf l "falseSchema" ["False schema does not allow " ++ i.render]
    let scope := if scope.contains l.base then scope else scope ++ [l.base]
    let onlyRef := cfg.draft < 2019 && s.has "$ref"
    let mut kids := []
    for k in (if onlyRef then ["$ref"] else keyOrder) do
      if !s.has k || !known cfg.draft k then continue
      if cfg.draft ≥ 2019 && dialect < 2019 && !(refKeys cfg.draft).contains k then continue
      if cfg.draft == 2020 && dialect == 2019 && ["unevaluatedItems","unevaluatedProperties"].contains k then continue
      if (refKeys cfg.draft).contains k then
        let r := (s.get k).asStr
        if let .ok t₀ := target docs l.base r cfg.draft then
          let t := resolveDynamic docs scope r k t₀
          let tag := (schemaBase cfg.draft t.base t.sch ++ "#" ++ t.ptr ++ (if r.contains '#' && t.ptr == "" then (splitFirst r "#").2 else ""),l.inst)
          if r == "#" && l.ptr.isEmpty && k == "$ref" || visited.contains tag then continue
          let lr := {(l.kw k) with ptr := t.ptr, base := t.base}
          let node := runGo applyK cfg docs n cfg.draft scope (tag::visited) t.sch i lr
          kids := {node with loc := {node.loc with base := l.base}}::kids
      else
        let recur := runGo applyK cfg docs n dialect scope visited
        let opt := if ["if","not","allOf","anyOf","oneOf"].contains k then comb recur s i l k
          else applyK cfg recur s i l k
        if let some child := opt then kids := child :: kids
    return {group l kids.reverse with ann := annotations cfg s onlyRef}

def evaluate (a : Apply) (cfg : Cfg) (docs : Table) (s i : J) (base : String) : Node :=
  runGo a cfg docs 1024 cfg.draft [] [] s i { base }

end JsV.Engine

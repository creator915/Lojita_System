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
    return some {group loc ns with marks := ns.flatMap (·.marks)}
  if !["allOf","anyOf","oneOf"].contains k then return none
  let branches := v.elems.zipIdx.map fun (j,idx) => go j i (loc.kw (toString idx))
  let wins := branches.filter (·.valid)
  let marks := wins.flatMap (·.marks)
  if k == "allOf" then return some {group loc branches with marks}
  if wins.isEmpty then
    let msg := i.render ++ " is not valid under any of the schemas listed in the '" ++ k ++ "' keyword"
    return some { loc, valid := false, kids := branches, msgs := [msg] }
  if k == "oneOf" && wins.length != 1 then
    let msg := i.render ++ " is valid under more than one of the schemas listed in the 'oneOf' keyword"
    return some { loc, valid := false, kids := wins, msgs := [msg], errors := [(k,["more than one subschema succeeded"])] }
  return some {group loc (if k == "anyOf" then wins.take 1 else wins) with marks}

abbrev Apply := Cfg → Recur → J → J → Loc → String → List String → Option Node

def resolveDynamic (docs : Table) (scope : List String) (ref k : String) (t : Target) : Target := Id.run do
  let frag := normPercent (splitFirst ref "#").2
  if !frag.isEmpty && t.ptr.isEmpty && (t.sch.get "$dynamicAnchor").asStr == frag then
    for a in scope do
      if let some j := docs.lookup (a ++ "#" ++ frag) then
        if (j.get "$dynamicAnchor").asStr == frag then
          let p := if j.has "$id" then parentAt docs (a ++ "#" ++ frag) a else schemaBase 2020 t.base t.sch
          return ⟨j,p,""⟩
  if k == "$recursiveRef" && (t.sch.get "$recursiveAnchor").render == "true" then
    for a in scope do
      if let some j := docs.lookup a then
        if (j.get "$recursiveAnchor").render == "true" then return ⟨j,parentAt docs a a,""⟩
  return t

-- These keywords cover a whole domain (including when their schema is
-- simply true), or an initial tuple. The mark set is internal to evaluation.
def trueSchema : J → Bool | .bool true => true | _ => false

def startMarks (d : Nat) (s i : J) : List String :=
  if d < 2019 then [] else
  match i with
  | .obj ps =>
    if s.has "additionalProperties" || trueSchema (s.get "unevaluatedProperties")
    then ps.map Prod.fst else []
  | .arr xs =>
    let tuple := (s.get "items").kind == "array"
    let all := trueSchema (s.get "unevaluatedItems") ||
      (s.has "items" && (!tuple || (d == 2019 && s.has "additionalItems")))
    let pre := max (s.get "prefixItems").elems.length (s.get "items").elems.length
    (List.range (if all then xs.length else min xs.length pre)).map toString
  | _ => []

def runGo (applyK : Apply) (cfg : Cfg) (docs : Table) : Nat → Nat → List String → List (String × String) → Recur
  | 0, _, _, _, _, _, l => { loc := l }
  | n+1, dialect, scope, visited, s, i, parent => Id.run do
    let dialect := if parent.ev.isEmpty then (embeddedDraft s).getD dialect else dialect
    let cfg := if parent.ev.isEmpty then cfg else {cfg with draft := (embeddedDraft s).getD cfg.draft}
    let l := {parent with base := schemaBase cfg.draft parent.base s}
    if let .bool b := s then
      return if b then {loc := l} else leaf l "falseSchema" ["False schema does not allow " ++ i.render]
    let scope := if scope.contains l.base then scope else scope ++ [l.base]
    let onlyRef := cfg.draft < 2019 && s.has "$ref"
    let mut kids : List Node := []
    let mut refs : List Node := []
    let mut marks := startMarks cfg.draft s i
    -- Evaluate references before unevaluated*, but keep their original
    -- output positions. A ref contributes even if a local assertion fails.
    let delayed := ["unevaluatedProperties", "unevaluatedItems"]
    let order := if onlyRef then ["$ref"] else keyOrder.filter (fun k => !delayed.contains k) ++ delayed
    for k in order do
      if !s.has k || !known cfg.draft k then continue
      if cfg.draft ≥ 2019 && dialect < 2019 && k != "format" && !(refKeys cfg.draft).contains k then continue
      if cfg.draft == 2020 && dialect == 2019 && ["unevaluatedItems","unevaluatedProperties"].contains k then continue
      if (refKeys cfg.draft).contains k then
        let r := refText k (s.get k).asStr
        if k != "$recursiveRef" && (r == "#" ++ l.ptr || (r.isEmpty && l.ptr.isEmpty) ||
            r == l.base ++ "#" ++ l.ptr) then continue
        if let .ok t₀ := target docs l.base r cfg.draft then
          let t := resolveDynamic docs scope r k t₀
          let tag := (schemaBase cfg.draft t.base t.sch ++ "#" ++ t.ptr ++ (if r.contains '#' && t.ptr == "" then (splitFirst r "#").2 else ""),l.inst)
          let lr := {(l.kw k) with ptr := t.ptr, base := t.base}
          -- Cyclic same-instance references retain their boundary in
          -- structured output. Descending to another instance resets the guard.
          let node := if visited.count tag ≥ 2 then ({loc := lr} : Node)
            else runGo applyK cfg docs n ((embeddedDraft t.sch).getD cfg.draft) scope (tag::visited) t.sch i lr
          refs := {node with loc := {node.loc with base := l.base}}::refs
          marks := node.marks ++ marks
      else
        let recur := runGo applyK cfg docs n dialect scope visited
        if k == "if" && cfg.draft ≥ 2019 && !s.has "then" && !s.has "else" then
          let cond := recur (s.get k) i (l.kw k)
          if cond.valid then marks := cond.marks ++ marks
          continue
        let opt := if ["if","not","allOf","anyOf","oneOf"].contains k then comb recur s i l k
          else applyK cfg recur s i l k marks
        if let some child := opt then
          marks := child.marks ++ marks
          kids := child :: kids
    return {group l (kids.reverse ++ refs.reverse) with ann := annotations cfg s onlyRef, marks}

def evaluate (a : Apply) (cfg : Cfg) (docs : Table) (s i : J) (base : String) : Node :=
  runGo a cfg docs 1024 cfg.draft [] [] s i { base }

end JsV.Engine

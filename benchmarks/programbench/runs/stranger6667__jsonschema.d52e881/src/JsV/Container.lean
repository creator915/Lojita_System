import JsV.Types
import Std.Data.HashSet.Basic
namespace JsV.Container

open JsV.Types

private def indexed {α : Type} (start : Nat) : List α → List (Nat × α)
  | [] => []
  | x :: xs => (start, x) :: indexed (start + 1) xs

private def num (i : Nat) : J := .num (toString i)
private def names (ks : List String) : J := .arr (ks.map J.str)
private def isFalse : J → Bool | .bool false => true | _ => false
private def isObj : J → Bool | .obj _ => true | _ => false
private def isArr : J → Bool | .arr _ => true | _ => false

private def withErrors (n : Node) (k : String) (es : List String) : Node :=
  if es.isEmpty then n
  else { n with valid := false, errors := n.errors ++ [(k, es)], msgs := n.msgs ++ es }

private def unexpected (what : String) (parts : List String) : String :=
  what ++ " are not allowed (" ++ String.intercalate ", " parts ++
    (if parts.length == 1 then " was unexpected)" else " were unexpected)")

private def singleQuoted (s : String) : String := "'" ++ s ++ "'"

private def missing (needed instanceVal : J) : List String :=
  if !isObj instanceVal then [] else
  needed.elems.filterMap fun
    | .str k => if instanceVal.has k then none else some (quote k ++ " is a required property")
    | _ => none

-- In the combined validator the children's paths are still paths in the
-- original schema. In particular they are not prefixed by additionalProperties.
private def usesAdditional (s : J) : Bool :=
  match s.get? "additionalProperties" with
  | some (.bool false) | some (.obj _) => true
  | _ => false

private def closedRequired (s : J) : Bool :=
  isFalse (s.get "additionalProperties") && isObj (s.get "properties") &&
  !s.has "patternProperties" && (s.get "required").elems.length == 1

private structure Field where
  key : String
  val : J
  named : Option J
  pats : List (String × J)

private def Field.covered (f : Field) : Bool := f.named.isSome || !f.pats.isEmpty

-- Use the same regex semantics for patternProperties as for the scalar
-- pattern keyword, without interpreting a pattern as a literal substring.
private def fields (go : Recur) (props pats : J) (l : Loc)
    (ps : List (String × J)) : List Field :=
  let patterns := sortPairs pats.members
  (sortPairs ps).map fun (key, val) =>
    let hits := patterns.filter fun (pat, _) =>
      (go (.obj [("pattern", .str pat)]) (.str key) l).valid
    {key, val, named := props.get? key, pats := hits}

private def Field.children (go : Recur) (l : Loc) (f : Field) : List Node :=
  let atVal := l.atI f.key
  let ks := f.named.toList.map fun sub => go sub f.val ((atVal.kw "properties").kw f.key)
  ks ++ f.pats.map fun (pat, sub) => go sub f.val ((atVal.kw "patternProperties").kw pat)

private def propertyNode (go : Recur) (key : String) (s v : J) (l : Loc) : Node := Id.run do
  let kw := l.kw key
  let .obj ps := v | return leaf kw key
  let fs := fields go (if key == "patternProperties" then .nul else s.get "properties")
    (if key == "properties" then .nul else s.get "patternProperties") l ps
  let sub := s.get key
  if key == "patternProperties" then
    let rows := (sortPairs sub.members).flatMap fun (pat,sc) =>
      fs.filterMap fun f => if f.pats.any (fun p => p.1 == pat) then
        some (f.key, go sc f.val ((kw.kw pat).atI f.key)) else none
    return {group kw (rows.map Prod.snd) with ann := some (names (rows.map Prod.fst))}
  if key != "additionalProperties" then
    let matched := fs.filter Field.covered
    return { group kw (matched.flatMap (Field.children go l)) with
      ann := some (names (matched.map Field.key)) }
  -- With no properties/patternProperties map, a lone false additional
  -- schema reports just the first value, at the keyword's instance location.
  if isFalse sub && !s.has "properties" && !s.has "patternProperties" then
    match fs with
    | [] => return leaf kw key
    | f :: _ => return leaf kw "falseSchema" ["False schema does not allow " ++ f.val.render]
  let extras := fs.filter fun f => !f.covered
  let kids := fs.flatMap fun f =>
    if f.covered then f.children go l
    else if isFalse sub then [] else [go sub f.val (kw.atI f.key)]
  let base := group kw kids
  if isFalse sub then
    let extraErr := if extras.isEmpty then [] else
      [unexpected "Additional properties" (extras.map fun f => singleQuoted f.key)]
    return withErrors (withErrors base key extraErr) "required"
      (if closedRequired s then missing (s.get "required") (.obj (ps.filter (fun p => (s.get "properties").has p.1))) else [])
  return { base with ann := some (names (extras.map Field.key)) }

private def dependencyNode (go : Recur) (key : String) (sub v : J) (kw : Loc) : Node :=
  if !isObj v then leaf kw key else
  group kw <| (sortPairs sub.members).filterMap fun (trigger, dep) =>
    if !v.has trigger then none else
    if isArr dep then
      some (group kw [leaf (kw.kw "0") "required" (missing dep v)])
    else some (go dep v (kw.kw trigger))

private def nameNode (go : Recur) (sub v : J) (kw : Loc) : Node :=
  group kw ((sortPairs v.members).map fun p => go sub (.str p.1) kw)

private def tupleNode (go : Recur) (prefixMode : Bool) (sub v : J) (kw : Loc) : Node :=
  let pairs := indexed 0 (sub.elems.zip v.elems)
  let n := group kw (pairs.map fun (i, sc, item) =>
    let ix := toString i
    go sc item ((kw.kw ix).atI ix))
  if !prefixMode || pairs.isEmpty then n else
  {n with ann := some (if pairs.length == v.elems.length then .bool true else num (pairs.length - 1))}

private def soleType : J → Option String
  | .obj [("type", .str t)] => if ["string","integer","number","boolean"].contains t then some t else none
  | _ => none

private def tailNode (go : Recur) (compactType : Bool) (sub v : J) (kw : Loc)
    (start : Nat) : Node :=
  let tailItems := indexed start (v.elems.drop start)
  let ann := if isArr v then some (J.bool (!tailItems.isEmpty)) else none
  let results := tailItems.map fun (i, item) => (i, item, go sub item (kw.atI (toString i)))
  match (if compactType then soleType sub else none) with
  | some t =>
    let bad := results.filter fun p => !p.2.2.valid
    let errs := bad.map fun (i, item, _) =>
      item.render ++ " at index " ++ toString i ++ " is not of type " ++ quote t
    let msgs := bad.flatMap fun (_, item, n) =>
      if n.msgs.isEmpty then [item.render ++ " is not of type " ++ quote t] else n.msgs
    {leaf kw "type" errs with ann, msgs}
  | none => {group kw (results.map fun p => p.2.2) with ann}

private def containsNode (cfg : Cfg) (go : Recur) (s v : J) (kw : Loc) : Node :=
  let sub := s.get "contains"
  let hits := (indexed 0 v.elems).filterMap fun (i, item) =>
    let n := go sub item (kw.atI (toString i))
    if n.valid then some (i, n) else none
  let minC := if cfg.draft >= 2019 && s.has "minContains" then (s.get "minContains").asNat else 1
  let over := cfg.draft >= 2019 && s.has "maxContains" && hits.length > (s.get "maxContains").asNat
  if hits.length < minC || over then
    leaf kw "contains" ["None of " ++ v.render ++ " are valid under the given schema"]
  else if cfg.draft ≥ 2019 && (s.has "maxContains" || s.has "minContains") then leaf kw "contains" else
    {group kw (hits.map Prod.snd) with ann := some (.arr (hits.map (fun p => num p.1)))}

private def itemStart (cfg : Cfg) (s : J) : Nat :=
  if cfg.draft >= 2020 then (s.get "prefixItems").elems.length else 0

private def msgKey : Nat → Node → String → Option String
  | 0, _, _ => none
  | n+1, v, m =>
    if !v.msgs.contains m then none else
    let tag := (v.loc.ev.splitOn "/").getLast?.getD ""
    if ["anyOf","oneOf","not"].contains tag then some tag else
    match v.errors.find? (fun (_,es) => es.contains m) with
    | some (k,_) => some k
    | none => (v.kids.findSome? (fun c => msgKey n c m)) <|> (v.errors.head?.map Prod.fst)

private def appendError (xs : List (String × List String)) (k m : String) : List (String × List String) :=
  if xs.any (fun p => p.1 == k) then xs.map fun (a,ls) => (a,if a == k then ls ++ [m] else ls)
  else (k,[m]) :: xs

private def additionalItemNode (go : Recur) (s v : J) (kw : Loc) : Node :=
  let start := (s.get "items").elems.length
  let extra := v.elems.drop start
  let sub := s.get "additionalItems"
  if isFalse sub then
    leaf kw "additionalItems" (if extra.isEmpty then [] else
      [unexpected "Additional items" (extra.map J.render)])
  else
    let xs := (indexed start extra).map fun (i,j) => go sub j (kw.atI (toString i))
    let all := xs.flatMap fun n => n.msgs.map fun m => ((msgKey 512 n m).getD "additionalItems",m)
    {loc := kw, valid := all.isEmpty, msgs := all.map Prod.snd,
     errors := all.foldl (fun acc (k,m) => appendError acc k m) []}

private abbrev MarkSet := Std.HashSet String

private def addKeys (m : MarkSet) (ks : List String) : MarkSet :=
  ks.foldl (fun a k => a.insert k) m

private def domain : J → List (String × J)
  | .obj ps => sortPairs ps
  | .arr xs => (indexed 0 xs).map fun (i, v) => (toString i, v)
  | _ => []

private def localMarks (cfg : Cfg) (go : Recur) (s v : J) (l : Loc)
    (dom : List (String × J)) : List String := Id.run do
  if isObj v then
    if s.has "additionalProperties" then return dom.map Prod.fst
    if !s.has "properties" && !s.has "patternProperties" then return []
    let fs := fields go (s.get "properties") (s.get "patternProperties") l v.members
    return (fs.filter Field.covered).map Field.key
  if !isArr v then return []
  let items := s.get? "items"
  let front := if cfg.draft >= 2020 then (s.get "prefixItems").elems.length
               else (s.get "items").elems.length
  if items.isSome && !isArr (s.get "items") then return dom.map Prod.fst
  if cfg.draft < 2020 && isArr (s.get "items") && s.has "additionalItems" then return dom.map Prod.fst
  let pre := (dom.take front).map Prod.fst
  if !s.has "contains" || front >= dom.length then return pre
  return pre ++ (dom.drop front).filterMap (fun (k,j) =>
    if (go (s.get "contains") j ((l.kw "contains").atI k)).valid then some k else none)

-- Ref resolution (including base URIs and dynamic scope) belongs to recur.
-- Read the annotations and immediate item/property visits on its result.
-- Do not collect a neighbouring instance's or a failed branch's annotations.
private def childToken (atInst ptr : String) : Option String :=
  if !ptr.startsWith (atInst ++ "/") then none else
  let suffix := (ptr.drop (atInst.length + 1)).toString
  if suffix.contains "/" then none else some ((suffix.replace "~1" "/").replace "~0" "~")

private def traceAnn (obj : Bool) (tag : String) (ann : Option J)
    (dom : List (String × J)) (m : MarkSet) : MarkSet :=
  match ann with
  | some (.arr xs) => addKeys m <| xs.filterMap fun
    | .str k => if obj then some k else none
    | .num k => if obj then none else some k
    | _ => none
  | some (.bool true) => if obj then m else addKeys m (dom.map Prod.fst)
  | some (.num i) =>
    if !obj && tag == "prefixItems" then addKeys m ((dom.take (i.toNat?.getD 0 + 1)).map Prod.fst)
    else m
  | _ => m

mutual
  private def traceMarks (obj : Bool) (atInst : String) (dom : List (String × J)) :
      Node → MarkSet → MarkSet
    | ⟨nl, valid, _, ann, kids, _⟩, m =>
      if nl.inst != atInst then m else
      let tag := (nl.ev.splitOn "/").getLast?.getD ""
      if tag == "propertyNames" || tag == "not" || (!valid && ["oneOf","anyOf"].contains tag) then m else
      let producer := if obj then
          ["properties", "patternProperties", "additionalProperties", "unevaluatedProperties"].contains tag
        else ["prefixItems", "items", "additionalItems", "contains", "unevaluatedItems"].contains tag
      let m := if producer then
          let a := traceAnn obj tag ann dom m
          kids.foldl (fun acc k => match childToken atInst k.loc.inst with
            | some t => acc.insert t | none => acc) a
        else m
      traceChildren obj atInst dom kids m
  private def traceChildren (obj : Bool) (atInst : String) (dom : List (String × J)) :
      List Node → MarkSet → MarkSet
    | [], m => m
    | n :: ns, m => traceChildren obj atInst dom ns (traceMarks obj atInst dom n m)
end

-- Only descend into syntactic children. Measuring the actual tree avoids
-- imposing a second, arbitrary recursion cutoff on nested applicators.
mutual
  private def height : J → Nat
    | .arr xs => 1 + arrayHeight xs
    | .obj ps => 1 + memberHeight ps
    | _ => 1
  private def arrayHeight : List J → Nat
    | [] => 0
    | v :: vs => max (height v) (arrayHeight vs)
  private def memberHeight : List (String × J) → Nat
    | [] => 0
    | (_, v) :: ps => max (height v) (memberHeight ps)
end

private def covered (cfg : Cfg) (go : Recur) (v : J) (dom : List (String × J))
    (uk : String) : Nat → Bool → J → Loc → MarkSet → MarkSet
  | 0, _, _, _, m => m
  | d+1, inValidChild, s, l, m => Id.run do
    -- A successfully validated nested unevaluated* keyword closes the
    -- domain there. The outer keyword must not count its own annotation.
    if inValidChild && s.has uk then return addKeys m (dom.map Prod.fst)
    let mut m := addKeys m (localMarks cfg go s v l dom)
    let full := fun (a : MarkSet) => dom.all (fun p => a.contains p.1)
    if full m then return m
    let enter := fun (a : MarkSet) (sub : J) (sl : Loc) => covered cfg go v dom uk d true sub sl a
    let tryEnter := fun (a : MarkSet) (sub : J) (sl : Loc) =>
      if !full a && (go sub v sl).valid then enter a sub sl else a
    for k in ["$ref", "$dynamicRef", "$recursiveRef"] do
      if let some refVal := s.get? k then
        let n := go (.obj [(k, refVal)]) v l
        m := traceMarks (isObj v) l.inst dom n m
    if full m then return m
    for k in ["allOf", "anyOf", "oneOf"] do
      if let some (.arr xs) := s.get? k then
        let kw := l.kw k
        let good := (indexed 0 xs).filterMap fun (i, sub) =>
          let sl := kw.kw (toString i)
          if (go sub v sl).valid then some (sub, sl) else none
        if (k != "oneOf" || good.length == 1) then
          m := good.foldl (fun a p => if full a then a else enter a p.1 p.2) m
    if full m then return m
    if let some cond := s.get? "if" then
      let cl := l.kw "if"
      if (go cond v cl).valid then
        m := enter m cond cl
        if let some yes := s.get? "then" then m := tryEnter m yes (l.kw "then")
      else if let some no := s.get? "else" then m := tryEnter m no (l.kw "else")
    if isObj v && !full m then
      for k in ["dependentSchemas", "dependencies"] do
        for (name, sub) in (s.get k).members do
          if !isArr sub && v.has name then m := tryEnter m sub ((l.kw k).kw name)
    return m

private def unevaluatedNode (cfg : Cfg) (go : Recur) (key : String) (s v : J) (l : Loc) : Node :=
  let kw := l.kw key
  let obj := key == "unevaluatedProperties"
  if !(if obj then isObj v else isArr v) then leaf kw key else
  let dom := domain v
  let used := covered cfg go v dom key (height s) false s l {}
  let checked := dom.filterMap fun (k, value) =>
    if used.contains k then none else some (k, value, go (s.get key) value (kw.atI k))
  let bad := checked.filter fun p => !p.2.2.valid
  let kids := bad.map fun p => p.2.2
  if !bad.isEmpty then
    let what := if obj then "Unevaluated properties" else "Unevaluated items"
    let labels := bad.map fun (k, value, _) => singleQuoted (if obj then k else value.render)
    {(leaf kw key [unexpected what labels]) with kids}
  else
    leaf kw key

def applyKey (cfg : Cfg) (recur : Recur) (schema inst : J) (loc : Loc)
    (key : String) : Option Node :=
  let kw := loc.kw key
  let sub := schema.get key
  if !schema.has key then none else
  match key with
  | "required" => if closedRequired schema then none else some (leaf kw key (missing sub inst))
  | "properties" | "patternProperties" =>
    if usesAdditional schema then none else some (propertyNode recur key schema inst loc)
  | "additionalProperties" =>
    if usesAdditional schema then some (propertyNode recur key schema inst loc) else none
  | "propertyNames" =>
    if cfg.draft < 6 || sub.render == "true" then none
    else if isFalse sub then some (leaf kw "falseSchema" (if inst.members.isEmpty then [] else ["False schema does not allow " ++ inst.render]))
    else some (nameNode recur sub inst kw)
  | "dependentRequired" | "dependentSchemas" =>
    if cfg.draft < 2019 then none else some (dependencyNode recur key sub inst kw)
  | "dependencies" => some (dependencyNode recur key sub inst kw)
  | "items" =>
    if isArr sub then
      if cfg.draft >= 2020 then none else some (tupleNode recur false sub inst kw)
    else if sub.render == "true" then none else some (tailNode recur (itemStart cfg schema == 0) sub inst kw (itemStart cfg schema))
  | "prefixItems" =>
    if cfg.draft < 2020 then none else some (tupleNode recur true sub inst kw)
  | "additionalItems" =>
    if sub.render == "true" || cfg.draft >= 2020 || !isArr (schema.get "items") then none
    else some (additionalItemNode recur schema inst kw)
  | "contains" =>
    if cfg.draft < 6 then none else
    some (if isArr inst then containsNode cfg recur schema inst kw else if cfg.draft ≥ 2019 && (schema.has "minContains" || schema.has "maxContains") then leaf kw key else {leaf kw key with ann := some (.arr [])})
  | "unevaluatedProperties" | "unevaluatedItems" =>
    if cfg.draft < 2019 || sub.render == "true" then none else some (unevaluatedNode cfg recur key schema inst loc)
  | _ => none

end JsV.Container

import Yq.Types
import Yq.Expr
namespace Yq.Eval
open Yq.Types Yq.Expr

-- An address distinguishes the key node of a mapping entry from its value.
-- Item.path, the public path seen by the hooks, names both by the same key.
private inductive Edge where
  | field (k : Val)
  | key (k : Val)

private def Edge.label : Edge → Val
  | .field k | .key k => k

private def sameKey (a b : Val) : Bool :=
  match a, b with
  | .scalar x _, .scalar y _ => x == y
  | _, _ => valEq a b

private def sameEdge : Edge → Edge → Bool
  | .field a, .field b | .key a, .key b => sameKey a b
  | _, _ => false

private structure Place where
  it : Item
  origin : Val := emptyV
  -- A merge or alias can give a logical path a different write address.
  physical : Option (List Edge) := none
  -- Nearest parent first. Store the actual parent items, including synthetic
  -- collections assembled by array and object constructors.
  parents : List Item := []
  doc : Nat
  route : List Edge := []
  facet : String := ""
  cell : String := ""
  liveRef : Bool := false
  -- A computed value at path [] is not the input document itself.
  located : Bool := true

private structure Hit extends Place where
  bindings : List (String × List Place) := []

private abbrev Ans := Except String (List Hit)

private structure Ctx where
  hooks : Hooks
  fixMerge : Bool := false
  existingOnly : Bool := false

private abbrev Filter := Ctx → List Hit → Ans

private def address (h : Hit) := h.physical.getD h.route

private def withVal (h : Hit) (v : Val) : Hit :=
  { h with it := { h.it with v := v }, facet := "", located := false }

private def down (h : Hit) (edge : Edge) (v : Val) : Hit :=
  { h with it := { h.it with path := h.it.path ++ [edge.label], v := v },
           parents := h.it :: h.parents, route := h.route ++ [edge],
           physical := h.physical.map (· ++ [edge]), facet := "" }

private def atEdge (v : Val) (s : Edge) : Option Val :=
  match s with
  | .field k => match v with
    | .obj kv _ => (kv.find? (fun p => sameKey p.1 k)).map Prod.snd
    | _ => lookup? v k
  | .key k => match v with
    | .obj kv _ => (kv.find? (fun p => sameKey p.1 k)).map Prod.fst
    | _ => none

private def follow (v : Val) : List Edge → Option Val
  | [] => some v
  | e :: es => (atEdge v e).bind (follow · es)

private def descend (h : Hit) (route : List Edge) : Hit :=
  route.foldl (fun p e => down p e ((atEdge p.it.v e).getD nullV)) h

private def relative : List Edge → List Edge → Option (List Edge)
  | [], bs => some bs
  | a :: as', b :: bs => if sameEdge a b then relative as' bs else none
  | _ :: _, [] => none

-- Index anchors in the raw tree. Looking up a name must not itself traverse an
-- alias. Keep the raw address so writes through aliases can target the source.
private structure Slot where
  v : Val
  route : List Edge

private structure AnchorIndex where
  names : List (String × Slot) := []
  count : Nat := 0
  simple : Bool := true

private def aliasName (v : Val) : String :=
  if v.ann.alias != "" then v.ann.alias
  else if v.tag == "!!alias" then v.text else ""

private def isMergeKey (k : Val) : Bool :=
  k.tag == "!!merge" || (k.text == "<<" && k.ann.tag.isEmpty && k.ann.style.isEmpty)

mutual
  private def indexVal (r : List Edge) (idx : AnchorIndex) (v : Val) : AnchorIndex :=
    let a := v.ann.anchor
    let names := if a.isEmpty then idx.names else (a,⟨v,r.reverse⟩) :: idx.names
    let simple := idx.simple && a.isEmpty && (aliasName v).isEmpty && !isMergeKey v
    let idx' : AnchorIndex := { names, count := idx.count + 1, simple }
    match v with
    | .obj kv _ => indexMap r idx' kv
    | .seq vs _ => indexSeq r 0 idx' vs
    | .scalar .. => idx'
  private def indexMap (r : List Edge) (idx : AnchorIndex) : List (Val × Val) → AnchorIndex
    | [] => idx
    | (k,v) :: kv => indexMap r (indexVal (.field k :: r) (indexVal (.key k :: r) idx k) v) kv
  private def indexSeq (r : List Edge) (i : Nat) (idx : AnchorIndex) : List Val → AnchorIndex
    | [] => idx
    | v :: vs => indexSeq r (i+1) (indexVal (.field (num i) :: r) idx v) vs
end

private def anchorAt (idx : AnchorIndex) (a : String) : Option Slot :=
  (idx.names.find? fun p => p.1 == a).map Prod.snd

private abbrev KVs (α : Type) := List (Val × α)

private def putKV {α} (kv : KVs α) (p : Val × α) : KVs α :=
  let i := kv.findIdx fun e => sameKey e.1 p.1
  if i < kv.length then kv.set i p else kv ++ [p]

private def putMissing {α} (kv : KVs α) (p : Val × α) : KVs α :=
  if kv.any (fun e => sameKey e.1 p.1) then kv else kv ++ [p]

-- Merge sequences give earlier sources precedence. In spec mode explicit
-- entries always win. The legacy merge applies overrides in lexical order.
private def joinParts {α} (fix : Bool) (parts : List (Bool × KVs α)) : KVs α :=
  if !parts.any Prod.fst then parts.flatMap Prod.snd else
  let explicit := (parts.filter (fun p => !p.1)).flatMap fun p => p.2.map Prod.fst
  parts.foldl (fun out (inherited,kv) =>
    if fix && inherited then kv.foldl (fun z p =>
      if explicit.any (sameKey p.1) then z else putMissing z p) out
    else kv.foldl putKV out) []

private def inherited (v : Val) : KVs Val :=
  match v with
  | .obj kv _ => kv
  | .seq vs _ => vs.foldl (fun out w =>
      match w with | .obj kv _ => kv.foldl putMissing out | _ => out) []
  | _ => []

-- Each visit consumes shared fuel, including across siblings: a diamond of
-- repeated aliases cannot reset the budget at each branch.
private abbrev GraphM := StateT Nat (Except Unit)

private def visit : GraphM Unit := fun
  | 0 => .error ()
  | n+1 => .ok ((),n)

private def clearAnchor (v : Val) : Ann := { v.ann with anchor := "", alias := "" }

private def expandAt (fix : Bool) (idx : AnchorIndex) : Nat → List String → Val → GraphM Val
  | 0, _, _ => pure nullV
  | n+1, seen, v => do
    visit
    let a := aliasName v
    if a != "" then
      if seen.contains a then return nullV
      let some target := anchorAt idx a | return nullV
      return ← expandAt fix idx n (a :: seen) target.v
    let m := clearAnchor v
    let below := if v.ann.anchor.isEmpty then seen else v.ann.anchor :: seen
    match v with
    | .scalar s _ => return .scalar s m
    | .seq vs _ => return .seq (← vs.mapM (expandAt fix idx n below)) m
    | .obj kv _ =>
      let parts ← kv.mapM fun (k,w) => do
        let w' ← expandAt fix idx n below w
        if isMergeKey k then pure (true,inherited w') else
          let k' ← expandAt fix idx n below k
          pure (false,[(k',w')])
      return .obj (joinParts fix parts) m

private def graphBudget (idx : AnchorIndex) := idx.count + 65536

private def expanded (fix : Bool) (idx : AnchorIndex) (v : Val) : Val :=
  if idx.simple && (indexVal [] {} v).simple then v
  else (((expandAt fix idx 512 [] v).run (graphBudget idx)).toOption.map Prod.fst).getD nullV

/-- Copy a subtree with aliases resolved in the document's anchor scope. Strip
anchor/alias annotations and inline merge entries without mutating the raw
document. Unresolved or cyclic links yield null. A 512-level recursion limit
and shared document-size-plus-65536 visit budget bound alias amplification;
budget exhaustion yields null instead of a partially expanded document. -/
def expandAliases (fix : Bool) (root v : Val) : Val :=
  expanded fix (indexVal [] {} root) v

private def childSlot (p : Slot) (k v : Val) : Slot := ⟨v,p.route ++ [.field k]⟩

-- The traversal view unfolds just merge sources, never their field values.
-- In particular selecting an alias slot still returns the alias, not a copy.
private def fieldView (fix : Bool) (idx : AnchorIndex) : Nat → List String → Slot → GraphM (KVs Slot)
  | 0, _, _ => pure []
  | n+1, seen, p => do
    visit
    let a := aliasName p.v
    if a != "" then
      if seen.contains a then return []
      let some target := anchorAt idx a | return []
      return ← fieldView fix idx n (a :: seen) target
    let below := if p.v.ann.anchor.isEmpty then seen else p.v.ann.anchor :: seen
    match p.v with
    | .obj kv _ =>
      let parts ← kv.mapM fun (k,w) => do
        visit
        let child := childSlot p k w
        if isMergeKey k then return (true,← fieldView fix idx n below child)
        else return (false,[(k,child)])
      return joinParts fix parts
    | .seq vs _ =>
      let parts ← vs.zipIdx.mapM fun (v,i) => fieldView fix idx n below (childSlot p (num i) v)
      return parts.foldl (fun out kv => kv.foldl putMissing out) []
    | _ => return []

private def deref (idx : AnchorIndex) : Nat → List String → Slot → Slot
  | 0, _, p => { p with v := nullV }
  | n+1, seen, p =>
    let a := aliasName p.v
    if a.isEmpty then p else if seen.contains a then { p with v := nullV } else
    match anchorAt idx a with
    | some target => deref idx n (a :: seen) target
    | none => { p with v := nullV }

private def hasMerges : Val → Bool
  | .obj kv _ => kv.any fun (k,_) => isMergeKey k
  | _ => false

private def peek (ctx : Ctx) (h : Hit) : Hit × Option (KVs Slot) :=
  if (aliasName h.it.v).isEmpty && !hasMerges h.it.v then (h,none) else
  let idx := indexVal [] {} h.origin
  let p := deref idx 512 [] ⟨h.it.v,address h⟩
  let base := { h with it := { h.it with v := p.v }, physical := some p.route }
  if hasMerges p.v then
    let fields := ((fieldView ctx.fixMerge idx 512 [] p).run (graphBudget idx)).toOption.map Prod.fst
    (base,some (fields.getD []))
  else (base,none)

private def inheritedHit (h : Hit) (k : Val) (p : Slot) : Hit :=
  { (down h (.field k) p.v) with physical := some p.route }

private def children (h : Hit) : List Hit :=
  match h.it.v with
  | .seq vs _ => vs.zipIdx.map fun (v,i) => down h (.field (num i)) v
  | .obj kv _ => kv.map fun (k,v) => down h (.field k) v
  | _ => []

private def visibleChildren (ctx : Ctx) (h : Hit) : List Hit :=
  let (base,fields) := peek ctx h
  match fields with
  | some kv => kv.map fun (k,p) => inheritedHit base k p
  | none => children base

private def badIndex (k : Val) : String :=
  "cannot index array with '" ++ k.text ++ "' (strconv.ParseInt: parsing \"" ++ k.text ++ "\": invalid syntax)"

private def checkedIndex (k : Val) (size : Nat) : Except String Nat := do
  let some n := k.text.toInt? | throw (badIndex k)
  if n < -9223372036854775808 || n > 9223372036854775807 then
    throw ("cannot index array with '" ++ k.text ++ "' (strconv.ParseInt: parsing \"" ++ k.text ++ "\": value out of range)")
  let some i := idx? k.text size |
    throw ("index [" ++ k.text ++ "] out of range, array size is " ++ toString size)
  return i

private def access (ctx : Ctx) (h : Hit) (k : Val) : Ans :=
  let (h,fields) := peek ctx h
  let missing (_ : Unit) := if ctx.existingOnly then [] else [down h (.field k) nullV]
  match fields with
  | some kv =>
    let wildcard := k.tag == "!!str" && (k.text.contains '*' || k.text.contains '?')
    let hits := kv.filterMap fun (key,p) =>
      if (if wildcard then globText k.text key.text else sameKey k key) then
        some (inheritedHit h key p) else none
    return if hits.isEmpty then missing () else hits
  | none => match h.it.v with
    | .obj kv _ =>
      let wildcard := k.tag == "!!str" && (k.text.contains '*' || k.text.contains '?')
      let hits := kv.filterMap fun (key,v) =>
        if (if wildcard then globText k.text key.text else sameKey k key) then
          some (down h (.field key) v) else none
      return if hits.isEmpty then missing () else hits
    | .seq vs _ => do
      let i ← checkedIndex k vs.length
      match vs[i]? with
      | some v => return [down h (.field (num i)) v]
      | none => return if ctx.existingOnly then [] else [down h (.field (num i)) nullV]
    | .scalar _ _ =>
      if h.it.v.tag == "!!null" then return missing () else return []

private def asContainer (k : Val) (v : Val) : Val :=
  if v.tag != "!!null" then v
  else
    let m := { v.ann with tag := "" }
    if k.tag == "!!int" then .seq [] m else .obj [] m

-- Walk only the addressed branch, retaining the container annotation, key
-- annotations, entry order and every sibling not selected by the expression.
private def modifyAt (v : Val) : List Edge → (Val → Except String Val) → Except String Val
  | [], f => f v
  | e :: es, f => do
    let k := e.label
    match asContainer k v with
    | .obj kv m =>
      let i := kv.findIdx fun p => sameKey p.1 k
      let (oldKey,oldVal) := kv[i]?.getD (k,nullV)
      let pair ← match e with
        | .field _ => do let w ← modifyAt oldVal es f; pure (oldKey,w)
        | .key _ => do let w ← modifyAt oldKey es f; pure (w,oldVal)
      return .obj (if i < kv.length then kv.set i pair else kv ++ [pair]) m
    | .seq vs m =>
      let i ← checkedIndex k vs.length
      let w ← modifyAt (vs[i]?.getD nullV) es f
      return .seq (if i < vs.length then vs.set i w
                   else vs ++ List.replicate (i - vs.length) nullV ++ [w]) m
    | _ => throw ("cannot traverse scalar at " ++ k.text)

private def subpaths (e : Edge) (ps : List (List Edge)) : List (List Edge) :=
  ps.filterMap fun
    | [] => none
    | a :: as' => if sameEdge a e then some as' else none

-- Delete against the original indices in one pass. Repeated and overlapping
-- locations need no special casing, and array index shifts cannot redirect a deletion.
private def erasePaths : Nat → Val → List (List Edge) → Option Val
  | _, v, [] => some v
  | n, v, ps =>
    if ps.any List.isEmpty then none else
    match n, v with
    | n+1, .seq vs m =>
      some (.seq (vs.zipIdx.filterMap fun (w,i) =>
        erasePaths n w (subpaths (.field (num i)) ps)) m)
    | n+1, .obj kv m =>
      some (.obj (kv.filterMap fun (k,w) => do
        let k' ← erasePaths n k (subpaths (.key k) ps)
        let w' ← erasePaths n w (subpaths (.field k) ps)
        return (k',w')) m)
    | _, _ => some v

private def nestDepth (paths : List (List Edge)) : Nat :=
  paths.foldl (fun n p => max n p.length) 0

private def refreshedParents (v : Val) : List Edge → List Item → List Item
  | e :: es, p :: ps =>
    let w := (modifyAt p.v [e] fun _ => pure v).toOption.getD p.v
    { p with v := w } :: refreshedParents w es ps
  | _, ps => ps

private def outValue (h : Hit) (v : Val) : Hit :=
  let origin := if h.located then (modifyAt h.origin (address h) fun _ => pure v).toOption.getD h.origin else h.origin
  { (withVal h v) with parents := refreshedParents v h.route.reverse h.parents, located := h.located, origin }

private def perHit (xs : List Hit) (f : Hit → Ans) : Ans := do
  return (← xs.mapM f).flatten

private def preserve (old rhs : Val) (clobber : Bool) : Val :=
  let a := old.ann
  let b := rhs.ann
  let prefer := fun (s t : String) => if s.isEmpty then t else s
  rhs.withAnn { b with
    tag := if !clobber && !a.tag.isEmpty && !a.tag.startsWith "!!" then a.tag else b.tag
    head := prefer a.head b.head, line := prefer a.line b.line, foot := prefer a.foot b.foot
    anchor := prefer a.anchor b.anchor
    style := if old.kind == rhs.kind then prefer a.style b.style else b.style }

private def facetOf : String → String
  | "style" => "style"
  | "tag" => "tag"
  | "anchor" => "anchor"
  | "alias" => "alias"
  | "headComment" | "head_comment" => "head"
  | "lineComment" | "line_comment" => "line"
  | "footComment" | "foot_comment" => "foot"
  | "comments" | "comment" => "comments"
  | _ => ""

private def getFacet (v : Val) : String → String
  | "style" => v.ann.style
  | "tag" => v.tag
  | "anchor" => v.ann.anchor
  | "alias" => v.ann.alias
  | "head" => v.ann.head
  | "line" => v.ann.line
  | "foot" => v.ann.foot
  | _ => ""

private def setFacet (v : Val) (facet t : String) : Val :=
  let a := v.ann
  v.withAnn (match facet with
    | "tag" => { a with tag := t }
    | "style" => { a with style := t }
    | "anchor" => { a with anchor := t }
    | "alias" => { a with alias := t }
    | "head" => { a with head := t }
    | "line" => { a with line := t }
    | "foot" => { a with foot := t }
    | "comments" => { a with head := t, line := t, foot := t }
    | _ => a)

mutual
  private def walkVal (inclKeys : Bool) (h : Hit) : Val → List Hit
    | .seq vs _ => h :: walkSeq inclKeys h 0 vs
    | .obj kv _ => h :: walkMap inclKeys h kv
    | .scalar .. => [h]
  private def walkSeq (inclKeys : Bool) (h : Hit) (i : Nat) : List Val → List Hit
    | [] => []
    | v :: vs => walkVal inclKeys (down h (.field (num i)) v) v ++ walkSeq inclKeys h (i+1) vs
  private def walkMap (inclKeys : Bool) (h : Hit) : List (Val × Val) → List Hit
    | [] => []
    | (k,v) :: kv =>
      (if inclKeys then walkVal inclKeys (down h (.key k) k) k else []) ++
        walkVal inclKeys (down h (.field k) v) v ++ walkMap inclKeys h kv
end

private def varKey (s : String) := if s.startsWith "$" then (s.drop 1).toString else s

private def readVar (h : Hit) (s : String) : Option (List Hit) := do
  let (_,ps) ← h.bindings.find? fun (k,_) => k == varKey s
  return ps.map fun p =>
    let p := if p.liveRef && p.doc == h.doc then
      {p with it := {p.it with v := (follow h.origin (p.physical.getD p.route)).getD p.it.v}, origin := h.origin}
      else p
    { toPlace := p, bindings := h.bindings }

private def bindVar (h : Hit) (s : String) (vs : List Hit) (refMode := false) : Hit :=
  let k := varKey s
  let ps := vs.map fun h => {h.toPlace with cell := if refMode then "" else k, liveRef := refMode}
  { h with bindings := (k,ps) :: (h.bindings.filter fun p => p.1 != k) }

private def keyHit (h : Hit) : Hit :=
  match h.route.getLast? with
  | none => withVal h (h.it.path.getLast?.getD nullV)
  | some edge =>
    let key := withVal h edge.label
    if h.parents.head?.any (fun p => (asContainer edge.label p.v).kind == "map") then
      { key with route := h.route.dropLast ++ [.key edge.label], located := h.located,
                 physical := h.physical.map (fun r => r.dropLast ++ [.key edge.label]) }
    else key

private def ancestor (h : Hit) (n : Nat) : List Hit :=
  if n == 0 then [h] else
  (h.parents[n-1]?.map fun it =>
    { h with it, route := h.route.take (h.route.length - n), parents := h.parents.drop n, physical := none, facet := "" }).toList

private def keysOf : Val → List Val
  | .obj kv _ => kv.map Prod.fst
  | .seq vs _ => (List.range vs.length).map fun (i : Nat) => num i
  | _ => []

private def fallback (h : Hit) (op : String) : Ans := do
  let facet := facetOf op
  if facet != "" then return [{ (withVal h (str (getFacet h.it.v facet))) with facet }]
  let v := h.it.v
  match op with
  | "." | "identity" => return [h]
  | "empty" => return []
  | "path" => return [withVal h (arr h.it.path)]
  | "kind" => return [withVal h (str v.kind)]
  | "fileIndex" | "file_index" | "fi" => return [withVal h (num h.it.fi)]
  | "documentIndex" | "document_index" | "di" => return [withVal h (num h.it.di)]
  | "filename" => return [withVal h (str h.it.file)]
  | "line" => return [withVal h (num h.it.v.ann.row)]
  | "column" => return [withVal h (num h.it.v.ann.col)]
  | "keys" | "keys_unsorted" => return [withVal h (arr (keysOf v))]
  | "length" => return [withVal h (num (match v with
      | .obj kv _ => kv.length
      | .seq vs _ => vs.length
      | .scalar t _ => if v.tag == "!!null" then 0 else t.length))]
  | "true" => return [withVal h (boolV true)]
  | "false" => return [withVal h (boolV false)]
  | "null" => return [withVal h nullV]
  | "not" => return [withVal h (boolV (!truth v))]
  | _ => throw ("unknown operator: " ++ op)

private def basic (ctx : Ctx) (h : Hit) (op : String) (args : List (List Item)) : Ans :=
  let input := if ["to_json","tojson","@json"].contains op then
    { h.it with v := expandAliases ctx.fixMerge h.origin h.it.v } else h.it
  match ctx.hooks.basic op input args with
  | some r => do return (← r).map fun i =>
      let it := if i.path.isEmpty && ["fileIndex","file_index","fileindex","fi","documentIndex",
        "document_index","documentindex","di","filename","keys","length","line","column","kind","tag","path"].contains op
        then {i with file := "", fi := 0, di := 0} else i
      { h with it, facet := facetOf op, located := false }
  | none => fallback h op

private def named (op : String) : Filter := fun ctx xs =>
  if op.startsWith "$" then
    -- An eval-all scope holds one binding stream, shared by its document
    -- candidates. Replay the binding once, not once for every candidate.
    pure ((xs.head?.bind (fun h => readVar h op)).getD [])
  else perHit xs fun h => match op with
    | ".." | "recurse" => pure (walkVal false h h.it.v)
    | "..." => pure (walkVal true h h.it.v)
    | "parent" => pure (ancestor h 1)
    | "parents" => pure [withVal h (arr (h.parents.map Item.v))]
    | "first" => match h.it.v with
      | .obj ((k,_) :: _) _ => pure [down h (.key k) k]
      | .seq (v :: _) _ => pure [down h (.field (num 0)) v]
      | _ => pure []
    | "key" => pure [keyHit h]
    | "is_key" => pure [withVal h (boolV (match h.route.getLast? with | some (.key _) => true | _ => false))]
    | _ => basic ctx h op []

private def literal (v : Val) : Filter := fun _ xs =>
  pure (xs.map fun h =>
    {h with it := {v}, origin := v, parents := [], route := [], physical := none, facet := "", cell := "", liveRef := false, located := false})

private def project (base key : Filter) : Filter := fun ctx xs => do
  let bs ← base ctx xs
  perHit bs fun b => do
    let origin := (xs.find? (fun h => h.doc == b.doc)).orElse (fun _ => xs.head?)
    let ks ← key { ctx with existingOnly := false } origin.toList
    perHit ks (fun k => access ctx b k.it.v)

private def spread (base : Filter) : Filter := fun ctx xs => do
  return (← base ctx xs).flatMap (visibleChildren ctx)

private def sliceBound (ctx : Ctx) (h : Hit) (bound : Option Filter) (n d : Nat) : Except String Nat := do
  let some f := bound | return d
  let some r := (← f ctx [h]).head? | return d
  if r.it.v.tag == "!!null" then return d
  let some i := r.it.v.text.toInt? | throw "slice index must be an integer"
  return min n ((if i < 0 then (n : Int) + i else i).toNat)

private def slicePlan (base : Filter) (lo hi : Option Filter) : Filter := fun ctx xs => do
  let bs ← base ctx xs
  perHit bs fun raw => do
    let b := (peek ctx raw).1
    let h := ((xs.find? (fun x => x.doc == b.doc)).orElse (fun _ => xs.head?)).getD raw
    let size := match b.it.v with
      | .seq vs _ => vs.length | .scalar s _ => s.length | _ => 0
    let a ← sliceBound ctx h lo size 0
    let z ← sliceBound ctx h hi size size
    match b.it.v with
    | .seq vs _ => return [withVal b (arr ((vs.drop a).take (z-a)))]
    | .scalar s m =>
      if b.it.v.tag == "!!null" then return [b]
      return [withVal b (.scalar (String.ofList ((s.toList.drop a).take (z-a))) m)]
    | _ => throw "cannot slice a map"

private def arrayPlan (inside : Option Filter) : Filter := fun ctx xs => do
  let some h := xs.head? | return []
  let ys ← match inside with | none => pure [] | some f => perHit xs fun x => f ctx [x]
  let h := if h.it.path.isEmpty then {h with it := {}} else h
  return [withVal h (arr (ys.map fun y => y.it.v))]

private def putPair (ps : List (Val × Val)) (p : Val × Val) : List (Val × Val) :=
  let i := ps.findIdx fun e => sameKey e.1 p.1
  if i < ps.length then ps.set i p else ps ++ [p]

private def objectPlan (entries : List (Filter × Filter)) : Filter := fun ctx xs =>
  if entries.isEmpty then literal (obj []) ctx (xs.take 1) else perHit xs fun h => do
    let mut spec : List (List (Val × Val)) := [[]]
    for (kf,vf) in entries do
      let ks ← kf ctx [h]
      let vs ← vf ctx [h]
      spec := spec.flatMap fun kv => ks.flatMap fun k => vs.map fun v => putPair kv (k.it.v,v.it.v)
    return spec.map fun kv => withVal h (.obj kv {})

private def joinedDocs (xs : List Hit) : Bool :=
  match xs with
  | [] => false
  | h :: hs => h.route.isEmpty && hs.all (fun t => t.route.isEmpty) && hs.any (fun t => h.doc != t.doc)

private def pipePlan (a b : Filter) : Filter := fun ctx xs => do
  let ys ← a ctx xs
  if joinedDocs ys then b ctx ys else perHit ys fun h => b ctx [h]

private def asPlan (a : Filter) (varName : String) (refMode : Bool) : Filter := fun ctx xs => do
  let vs ← a ctx xs
  if let [h] := xs then return vs.map fun v => bindVar h varName [v] refMode
  return xs.map fun h => bindVar h varName vs refMode

private def reducePlan (a : Filter) (varName : String) (init step : Filter) : Filter :=
  fun ctx xs => do
    let inputs ← a ctx xs
    let start ← init ctx xs
    inputs.foldlM (fun acc i =>
      perHit acc fun h => do
        let rs ← step ctx [bindVar h varName [i]]
        return rs.map fun r => { r with bindings := h.bindings }) start

private def addressed (original target : Hit) : Option (List Edge) :=
  if original.doc == target.doc then relative (address original) (address target) else none

private def deletePlan (sel : Filter) : Filter := fun ctx xs => do
  let targets ← sel { ctx with existingOnly := true } xs
  return xs.filterMap fun h =>
    let paths := targets.filterMap (addressed h)
    if paths.isEmpty then some h
    else (erasePaths (nestDepth paths) h.it.v paths).map (outValue h)

private def assignment (op : String) (lhs rhs : Filter) : Filter := fun ctx xs => do
  let ts ← lhs ctx xs
  if ts.isEmpty then return xs
  let relativeRhs := op == "|=" || op == "|=c"
  let plain := op == "=" || op == "=c" || relativeRhs
  let ordinary := { ctx with existingOnly := false }
  let shared ← if relativeRhs then pure [] else rhs ordinary xs
  perHit xs fun h => do
    let mut tree := h.it.v
    let mut bindings := h.bindings
    for t in ts do
      if let some r := addressed h t then
        let bound := !t.cell.isEmpty && t.cell != h.cell
        let old := if bound then t.it.v else (follow tree r).getD nullV
        let reading := if t.facet.isEmpty then old else str (getFacet old t.facet)
        if op != "//=" || !truth reading then
          let rs ← if relativeRhs then
            let focus := descend (outValue h tree) r
            rhs ordinary [{ (withVal focus reading) with bindings := t.bindings }]
            else pure shared
          if let some b := rs.head? then
            let w ← if plain || op == "//=" then pure b.it.v
                    else ctx.hooks.onItems (op.dropEnd 1).toString {t.it with v := reading} b.it
            let change := fun v => pure (if t.facet.isEmpty then preserve v w (op.endsWith "c") else setFacet v t.facet w.text)
            if bound then
              bindings ← bindings.mapM fun (name, ps) => do
                if name != t.cell then return (name,ps)
                let newPs ← ps.mapM fun p => do
                  if t.doc != p.doc then return p
                  let some sub := relative (p.physical.getD p.route) (address t) | return p
                  let v ← modifyAt p.it.v sub change
                  return {p with it := {p.it with v}}
                return (name,newPs)
            else tree ← modifyAt tree r change
    return [{(outValue h tree) with bindings}]

private def explodePlan (sel : Filter) : Filter := fun ctx xs => do
  let targets ← sel ctx xs
  perHit xs fun h => do
    -- Snapshot first: exploding an anchor in one of the selected locations
    -- must not prevent the remaining selected aliases from resolving to it.
    let idx := indexVal [] {} h.origin
    let mut tree := h.it.v
    for t in targets do
      if let some r := addressed h t then
        tree ← modifyAt tree r fun w => pure (expanded ctx.fixMerge idx w)
    return [outValue h tree]

private def ordinaryBin (op : String) (a b : Filter) : Filter := fun ctx xs => do
  let arithmetic := ["+","-","/","%"].contains op || op.startsWith "*"
  let selectCtx := if arithmetic then {ctx with existingOnly := true} else ctx
  let ls ← a selectCtx xs
  let rs ← b selectCtx xs
  if op == "+" then
    if ls.isEmpty then return rs
    if rs.isEmpty then return ls
  perHit ls fun l => perHit rs fun r => do
    let v ← ctx.hooks.onItems op l.it r.it
    return [withVal l v]

private def alternative (a b : Filter) : Filter := fun ctx xs => do
  let vs := (← a ctx xs).filter fun h => truth h.it.v
  if vs.isEmpty then b ctx xs else return vs

private def selectPlan (cond : Filter) : Filter := fun ctx xs =>
  perHit xs fun h => do
    let rs ← cond { ctx with existingOnly := false } [h]
    return if rs.any (fun r => truth r.it.v) then [h] else []

private def mapPlan (keepMap : Bool) (f : Filter) : Filter := fun ctx xs =>
  perHit xs fun h => do
    let (source,fields) := peek ctx h
    let cs := match fields with
      | some kv => kv.map fun (k,p) => inheritedHit source k p
      | none => children source
    if keepMap then
      if let .obj _ m := source.it.v then
        let mut kv := []
        for c in cs do
          if let some v := (← f ctx [c]).head? then
            kv := (c.it.path.getLast?.getD nullV,v.it.v) :: kv
        return [withVal h (.obj kv.reverse m)]
    let rs ← perHit cs fun c => f ctx [c]
    let style := source.it.v.ann.style
    return [withVal h (.seq (rs.map fun r => r.it.v) { style })]

private def quantify (allMode : Bool) (cond : Filter) : Filter := fun ctx xs =>
  perHit xs fun h => do
    for c in visibleChildren ctx h do
      let vs ← cond ctx [c]
      let yes := vs.any (fun r => truth r.it.v)
      if yes != allMode then return [withVal h (boolV yes)]
    return [withVal h (boolV allMode)]

private def entryParts (e : Val) : Except String (Val × Val) := do
  let k := (["key","Key","name","Name"] : List String).findSome? fun s => lookup? e (str s)
  let v := (["value","Value"] : List String).findSome? fun s => lookup? e (str s)
  let some key := k | throw "entry has no key"
  return (key,v.getD nullV)

private def withEntries (f : Filter) : Filter := fun ctx xs =>
  perHit xs fun h => do
    let es ← perHit (visibleChildren ctx h) fun c => do
      let k := c.it.path.getLast?.getD nullV
      f ctx [withVal c (obj [("key",k),("value",c.it.v)])]
    let ps ← es.mapM fun e => entryParts e.it.v
    return [withVal h (.obj (ps.foldl putPair []) {})]

private def lessVal (ctx : Ctx) (a b : Val) : Bool :=
  match ctx.hooks.binary "<" a b with
  | .ok v => truth v
  | .error _ =>
    match a.text.toInt?, b.text.toInt? with
    | some x, some y => if a.tag == "!!int" && b.tag == "!!int" then x < y else a.text < b.text
    | _, _ => a.text < b.text

private def leKeys (ctx : Ctx) : List Val → List Val → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => if valEq x y then leKeys ctx xs ys else lessVal ctx x y

private def sameKeys : List Val → List Val → Bool
  | [], [] => true
  | x :: xs, y :: ys => valEq x y && sameKeys xs ys
  | _, _ => false

private abbrev Score := List Val × Val

private def addGroup (gs : List (List Val × List Val)) (p : Score) : List (List Val × List Val) :=
  match gs with
  | [] => [(p.1,[p.2])]
  | (k,vs) :: rest =>
    if sameKeys k p.1 then (k,p.2 :: vs) :: rest else (k,vs) :: addGroup rest p

private def orderPlan (op : String) (fs : List Filter) : Filter := fun ctx xs =>
  perHit xs fun raw => do
    let h := (peek ctx raw).1
    let .seq _ m := h.it.v | throw (op ++ " only supports arrays")
    let ps ← (children h).mapM fun c => do
      let keys ← fs.mapM fun f => f ctx [c]
      pure (keys.flatten.map (fun k => k.it.v),c.it.v)
    if op == "group_by" || op == "unique_by" then
      let groups := ps.foldl addGroup []
      let values := if op == "group_by" then groups.map (fun g => arr g.2.reverse)
                    else groups.filterMap (fun g => g.2.getLast?)
      return [withVal h (.seq values (if op == "group_by" then {} else m))]
    let sorted := ps.mergeSort fun a b => leKeys ctx a.1 b.1
    if op == "min_by" || op == "max_by" then
      let p := if op == "min_by" then sorted.head? else sorted.getLast?
      return [withVal h ((p.map Prod.snd).getD nullV)]
    return [withVal h (.seq (sorted.map Prod.snd) m)]

private def sortAt (f : Filter) : Filter :=
  assignment "|=" f fun ctx hs =>
    pure (hs.map fun h => match h.it.v with
      | .obj kv m =>
        withVal h (.obj (kv.mergeSort fun a b => sameKey a.1 b.1 || lessVal ctx a.1 b.1) m)
      | _ => h)

private def pathPlan (f : Filter) : Filter := fun ctx xs => do
  return (← f ctx xs).map fun h => withVal h (arr h.it.path)

private def getPath (keys : Filter) : Filter := fun ctx xs =>
  perHit xs fun h => do
    let paths ← keys ctx [h]
    perHit paths fun p => do
      let .seq steps _ := p.it.v | throw "path must be an array"
      steps.foldlM (fun hs k => perHit hs fun x => access ctx x k) [h]

private def pathsPlan (test : Option Filter) : Filter := fun ctx xs =>
  perHit xs fun h => do
    let cs := (walkVal false h h.it.v).drop 1
    let cs' ← match test with
      | none => pure cs
      | some f => selectPlan f ctx cs
    return cs'.map fun c => withVal c (arr c.it.path)

private def callBasic (op : String) (args : List Filter) : Filter := fun ctx xs =>
  perHit xs fun h => do
    let vs ← args.mapM fun f => do return (← f ctx [h]).map fun r => r.it
    basic ctx h op vs

private def firstMatch (f : Filter) : Filter := fun ctx xs => perHit xs fun h => do
  for c in visibleChildren ctx h do
    if (← f ctx [c]).any (fun a => truth a.it.v) then return [c]
  return []

private def pivot (h : Hit) : Ans := do
  let .seq rows _ := h.it.v | throw ("cannot pivot node of type " ++ h.it.v.tag)
  let ty := ((rows.head?).map Val.tag).getD ""
  if let some r := rows.find? (fun r => r.tag != ty) then
    throw ("sequence contains elements of " ++ ty ++ " and " ++ r.tag ++ " types")
  match ty with
  | "!!seq" =>
    let width := rows.foldl (fun n v => match v with | .seq vs _ => max n vs.length | _ => n) 0
    return [withVal h (arr ((List.range width).map fun (i : Nat) => arr (rows.map fun r => (lookup? r (num i)).getD emptyV)))]
  | "!!map" =>
    let keys := (rows.flatMap keysOf).foldl (fun (ks : List Val) k => if ks.any (sameKey k) then ks else ks ++ [k]) []
    return [withVal h (.obj (keys.map fun k => (k,arr (rows.map fun r => (lookup? r k).getD emptyV))) {})]
  | _ => throw ("can only pivot elements of !!seq or !!map types, received " ++ ty)

private def parentPlan (n : Filter) : Filter := fun ctx xs =>
  perHit xs fun h => do
    let some r := (← n ctx [h]).head? | return []
    let some depth := r.it.v.text.toNat? | throw "parent distance must be a nonnegative integer"
    return ancestor h depth

private def callPlan (op : String) (raw : List E) (args : List Filter) : Filter :=
  match op, args with
  | "select", [f] => selectPlan f
  | "map", [f] => mapPlan false f
  | "filter", [f] => mapPlan false (selectPlan f)
  | "collect", [f] => arrayPlan (some f)
  | "map_values", [f] => mapPlan true f
  | "del", [f] => deletePlan f
  | "explode", [f] => explodePlan f
  | "with", [s,f] => assignment "|=" s f
  | "with_entries", [f] => withEntries f
  | "any_c", [f] | "any", [f] => quantify false f
  | "all_c", [f] | "all", [f] => quantify true f
  | "sort_by", fs | "group_by", fs | "unique_by", fs | "min_by", fs | "max_by", fs =>
    orderPlan op fs
  | "sort_keys", [f] | "sortKeys", [f] => sortAt f
  | "first", [f] => firstMatch f
  | "path", [f] => pathPlan f
  | "paths", [f] => pathsPlan (some f)
  | "paths", [] => pathsPlan none
  | "getpath", [f] => getPath f
  | "setpath", [p,v] => assignment "=" (getPath p) v
  | "delpaths", [ps] => deletePlan (getPath (spread ps))
  | "parent", [n] => parentPlan n
  | "if", [cond,yes,no] => fun ctx xs => perHit xs fun h => do
      let rs ← cond ctx [h]
      if rs.any (fun r => truth r.it.v) then yes ctx [h] else no ctx [h]
  | "env", [_] | "strenv", [_] =>
    -- A bare NAME in env(NAME) is the name itself, not a filter, variable
    -- reference, or invocation of a builtin that happens to have that name.
    match raw with
    | [.name key] => callBasic op [literal (str key)]
    | _ => callBasic op args
  | _, [] => named op
  | _, _ => callBasic op args

private def rawName : E → String
  | .name s => s
  | .lit v => v.text
  | _ => ""

private def isAssign (op : String) : Bool :=
  ["=","=c","|=","|=c","+=","-=","/=","%=","//="].contains op ||
    (op.startsWith "*" && op.endsWith "=")

private def inputRoot (h : Hit) : Bool := h.located && h.route.isEmpty

-- Union reports a document only once. A right-hand update sees the document
-- returned by a left-hand update. Field matches and computed literals remain
-- genuine stream elements, even when their values happen to compare equal.
private def unionPlan (a b : Filter) : Filter := fun ctx xs => do
  let left ← a ctx xs
  let advanced := xs.map fun h =>
    if inputRoot h then (left.find? fun m => inputRoot m && m.doc == h.doc).getD h else h
  let right ← b ctx advanced
  let both := left ++ right
  let finalRoots := (both.filter inputRoot).reverse
  if finalRoots.isEmpty then return both
  let mut seen : List Nat := []
  let mut out := []
  for t in both do
    if !inputRoot t then out := t :: out
    else if !seen.contains t.doc then
      seen := t.doc :: seen
      out := (finalRoots.find? (fun r => r.doc == t.doc)).getD t :: out
  return out.reverse

private def binaryPlan (op : String) (rhs : E) (a b : Filter) : Filter :=
  if op == "|" then pipePlan a b
  else if op == "," then unionPlan a b
  else if op == "as" || op == "ref" then asPlan a (rawName rhs) (op == "ref")
  else if isAssign op then assignment op a b
  else if op == "//" then alternative a b
  else ordinaryBin op a b

private def optionalPlan (f : Filter) : Filter := fun ctx xs =>
  perHit xs fun h => match f ctx [h] with | .error _ => pure [] | ok => ok

mutual
  private def compile : E → Filter
    | .here => fun _ xs => pure xs
    | .lit v => literal v
    | .name "pivot" => fun _ xs => perHit xs pivot
    | .name s => named s
    | .get b k => project (compile b) (compile k)
    | .iter b => spread (compile b)
    | .optional e => optionalPlan (compile e)
    | .slice b l r => slicePlan (compile b) (compileOpt l) (compileOpt r)
    | .array b => arrayPlan (compileOpt b)
    | .object es => objectPlan (compilePairs es)
    | .call op es => callPlan op es (compileArgs es)
    | .bin op l r => binaryPlan op r (compile l) (compile r)
    | .reduce a varName init step => reducePlan (compile a) varName (compile init) (compile step)
  private def compileOpt : Option E → Option Filter
    | none => none
    | some e => some (compile e)
  private def compileArgs : List E → List Filter
    | [] => []
    | e :: es => compile e :: compileArgs es
  private def compilePairs : List (E × E) → List (Filter × Filter)
    | [] => []
    | (k,v) :: es => (compile k,compile v) :: compilePairs es
end

/-- Evaluate an expression on a stream of documents. Each initial document has
its own address space; paths, file/document identity and bindings survive pipes.
The recursive evaluator is compiled from the expression without an AST fuel limit. -/
def runWith (fix : Bool) (hooks : Hooks) (e : E) (xs : List Item) : Results := do
  let inputs : List Hit := xs.zipIdx.map fun (it,doc) => { it, doc, origin := it.v }
  let hits ← compile e { hooks, fixMerge := fix } inputs
  return hits.map fun h => h.it

def run (hooks : Hooks) (e : E) (xs : List Item) : Results := runWith false hooks e xs

end Yq.Eval

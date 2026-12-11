import Xq.Types
namespace Xq.XNav

open Xq.Types

-- The owner index is in document preorder. Attributes have identity even when
-- their values coincide; they are not children in the XPath tree.
structure Loc where
  id : Nat := 0
  att : Option Nat := none
  deriving BEq, Ord, Hashable, Inhabited, Repr

structure Entry where
  n : Node
  up : List Nat
  kids : List Nat
  limit : Nat
  deriving Inhabited

abbrev Index := Array Entry

def xmlPI : Node :=
  .mk {kind := .pi, name := "xml", value := "version=\"1.0\"", raw := "<?xml version=\"1.0\"?>"} []

def white (c : Char) : Bool :=
  let k := c.toNat
  c.isWhitespace || k == 11 || k == 12 || k == 133 || k == 160 || k == 5760 ||
    (8192 ≤ k && k ≤ 8202) || k == 8232 || k == 8233 || k == 8239 || k == 8287 || k == 12288

def blankText (n : Node) := n.kind == .txt && n.value.toList.all white

def declaration (n : Node) : Bool :=
  n.kind == .pi && (n.name == "xml" || (n.tok.raw.startsWith "<?xml" &&
    (n.tok.raw.drop 5).toString.toList.head?.any white))

def elementLike (n : Node) :=
  n.kind == .start || (n.kind == .pi && !declaration n)

def withDeclaration (n : Node) : Node :=
  let cs := if n.kind == .doc then n.kids else [n]
  -- The document navigator starts at a declaration. With an implicit one,
  -- prologue text/comments before the first element are not on its sibling chain.
  let top := cs.dropWhile fun c => !(declaration c || c.kind == .start)
  let top := if top.head?.any declaration then top else xmlPI :: top
  .mk (if n.kind == .doc then n.tok else { kind := .doc }) top

mutual
def indexNode (up : List Nat) : Node → Index → Index
  | .mk t cs, a =>
    let i := a.size
    -- Keep unpruned children for InnerText and XML rendering. Only the
    -- navigation links omit whitespace-only text reached via next-sibling.
    let shell : Entry := ⟨.mk t cs, up, [], i + 1⟩
    let (b, ids) := indexChildren (i :: up) true cs (a.push shell)
    b.setIfInBounds i {shell with kids := ids, limit := b.size}
def indexChildren (up : List Nat) (first : Bool) : List Node → Index → Index × List Nat
  | [], a => (a, [])
  | n :: ns, a =>
    if !first && blankText n then indexChildren up false ns a else
    let i := a.size
    let b := indexNode up n a
    let (c, ids) := indexChildren up false ns b
    (c, i :: ids)
end

def build (n : Node) : Index := indexNode [] (withDeclaration n) #[]

def entry (a : Index) (l : Loc) := a[l.id]?.getD default

def kv (a : Index) (l : Loc) := ((entry a l).n.attrs[l.att.getD 0]?).getD ("", "")

def qname (a : Index) (l : Loc) : String :=
  if l.att.isSome then (kv a l).1 else (entry a l).n.name

def value (a : Index) (l : Loc) : String :=
  if l.att.isSome then (kv a l).2 else
  let n := (entry a l).n
  match n.kind with
  | .start => n.text
  | .txt | .comment => n.value
  | _ => ""

def innerText (a : Index) (l : Loc) : String :=
  if l.att.isSome then (kv a l).2 else (entry a l).n.text

def cdataParts (v : String) : List Node :=
  let parts := v.splitOn "]]>"
  let size := parts.length
  parts.zipIdx.map fun (s, i) =>
    let val := (if i == 0 then "" else ">") ++ s ++ (if i+1 == size then "" else "]]")
    .mk {kind := .cdata, value := val, raw := "<![CDATA[" ++ val ++ "]]>"} []

def renderNode (a : Index) (l : Loc) : Node :=
  if l.att.isNone then (entry a l).n else
  let (k, v) := kv a l
  let cs : List Node := if v.isEmpty then [] else
    if v.contains '&' || v.contains '<' || v.contains '>' then
      cdataParts v
    else [.mk {kind := .txt, value := v, raw := v} []]
  .mk {kind := .start, name := localName k, single := v.isEmpty} cs

-- A selected text with decoded XML delimiters is serialized as CDATA before
-- pretty-printing. Do not change the raw nodes used by string(), -e or predicates.
mutual
def displayParts : Node → List Node
  | .mk t cs =>
    if t.kind == .txt && (t.value.contains '&' || t.value.contains '<' || t.value.contains '>') then
      cdataParts (String.ofList ((t.value.toList.reverse.dropWhile white).reverse))
    else [.mk t (displayChildren cs)]
def displayChildren : List Node → List Node
  | [] => []
  | c :: cs => displayParts c ++ displayChildren cs
end

def forDisplay (n : Node) : Node :=
  match displayParts n with
  | [one] => one
  | parts => .mk {kind := .doc} parts

inductive Axis where
  | child | desc | descSelf | parent | self | anc | ancSelf | attr | afterSib | beforeSib
  | following | preceding | ns
  deriving BEq, Repr

inductive Test where
  | name (q : String) | node | text | comment | pi (target : Option String)
  deriving Repr

def axisName : String → Option Axis
  | "child" => some .child
  | "descendant" => some .desc
  | "descendant-or-self" => some .descSelf
  | "self" => some .self
  | "parent" => some .parent
  | "ancestor" => some .anc
  | "ancestor-or-self" => some .ancSelf
  | "attribute" => some .attr
  | "following-sibling" => some .afterSib
  | "preceding-sibling" => some .beforeSib
  | "following" => some .following
  | "preceding" => some .preceding
  | "namespace" => some .ns
  | _ => none

def loc (i : Nat) : Loc := ⟨i, none⟩

def axisLocs (a : Index) (l : Loc) (axis : Axis) : List Loc := Id.run do
  let e := entry a l
  let bare := l.att.isNone
  let parents := if bare then e.up else l.id :: e.up
  match axis with
  | .self => return [l]
  | .parent => return parents.take 1 |>.map loc
  | .anc => return parents.map loc
  | .ancSelf => return l :: parents.map loc
  | .attr | .ns =>
    if !bare || e.n.kind != .start then return []
    let ls := (List.range e.n.attrs.length).map (fun i => {l with att := some i})
    if axis == .ns then
      return ls.filter (fun p => let k := (kv a p).1; k == "xmlns" || k.startsWith "xmlns:")
    return ls
  | .child => return if bare then e.kids.map loc else []
  | .desc | .descSelf =>
    let ds := if bare then (List.range' (l.id + 1) (e.limit - (l.id + 1))).map loc else []
    return if axis == .descSelf then l :: ds else ds
  | .afterSib | .beforeSib =>
    let some p := parents.head? | return []
    if !bare then return []
    let sibs := (entry a (loc p)).kids
    if axis == .afterSib then return (sibs.filter (· > l.id)).map loc
    return ((sibs.filter (· < l.id)).reverse).map loc
  | .following =>
    let i := if bare then e.limit else l.id + 1
    return (List.range' i (a.size - i)).map loc
  | .preceding =>
    return ((List.range l.id).reverse.filter fun i => !parents.contains i).map loc

def matchesName (q n : String) : Bool :=
  q == "*" || q == n

def testLoc (a : Index) (axis : Axis) (t : Test) (l : Loc) : Bool :=
  let n := (entry a l).n
  match t with
  | .node => true
  | .text => l.att.isNone && (n.kind == .txt || n.kind == .cdata)
  | .comment => l.att.isNone && n.kind == .comment
  | .pi none => l.att.isNone && elementLike n
  | .pi (some target) => l.att.isNone && n.kind == .pi && target == n.name
  | .name q =>
    (if axis == .attr || axis == .ns then l.att.isSome else l.att.isNone && elementLike n)
    && matchesName q (qname a l)

def namespaceURI (a : Index) (l : Loc) : String := Id.run do
  let q := qname a l
  if q.isEmpty then return ""
  let pref := (q.splitOn ":").headD ""
  if pref == "xml" && q.contains ':' then return "http://www.w3.org/XML/1998/namespace"
  if l.att.isSome && !q.contains ':' then return ""
  let key := if q.contains ':' then "xmlns:" ++ pref else "xmlns"
  for i in l.id :: (entry a l).up do
    if let some (_, v) := (entry a (loc i)).n.attrs.find? (fun p => p.1 == key) then return v
  return ""

end Xq.XNav

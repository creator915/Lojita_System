import Htmlq.Types
import Htmlq.CssParse
namespace Htmlq.Css

open Htmlq.Types Htmlq.CssParse

abbrev Selectors := Htmlq.CssParse.Selectors

/-- Compile a comma-separated selector list, failing the whole list on a syntax error. -/
def parseSelectors? (s : String) : Option Selectors := Htmlq.CssParse.parse s

private def isHtml (n : Node) := n.ns == "html" || n.ns == "http://www.w3.org/1999/xhtml"

private def field? (n : Node) (key : String) : Option String :=
  (n.attrs.find? fun p => p.1 == key || (isHtml n && lower p.1 == key)).map Prod.snd

private def hasWord (value word : String) : Bool :=
  !word.isEmpty && ((value.map fun c => if asciiWhite c then ' ' else c).splitOn " ").contains word

-- HTML Standard §4.16.2: the default applies to the attribute name, not
-- to arbitrary data, class or id values; i/s override it either way.
private def foldedByDefault (k : String) : Bool :=
  ["accept", "accept-charset", "align", "alink", "axis", "bgcolor", "charset",
   "checked", "clear", "codetype", "color", "compact", "declare", "defer",
   "dir", "direction", "disabled", "enctype", "face", "frame", "hreflang",
   "http-equiv", "lang", "language", "link", "media", "method", "multiple",
   "nohref", "noresize", "noshade", "nowrap", "readonly", "rel", "rev",
   "rules", "scope", "scrolling", "selected", "shape", "target", "text",
   "type", "valign", "valuetype", "vlink"].contains k

private def attrValue (op : AttrOp) (v q : String) : Bool :=
  match op with
  | .present => true
  | .eq => v == q
  | .includes => hasWord v q
  | .dash => v == q || v.startsWith (q ++ "-")
  | .starts => !q.isEmpty && v.startsWith q
  | .ends => !q.isEmpty && v.endsWith q
  | .contains => !q.isEmpty && v.contains q

-- Types stores qualified attribute names as strings. The HTML foreign
-- attribute adjustments only introduce the xml, xmlns and xlink namespaces.
private def matchAttr (n : Node) (anyNS : Bool) (key : String) (op : AttrOp)
    (val : String) (mode : CaseMode) : Bool :=
  let html := isHtml n
  let key' := if html then lower key else key
  let foldVal := mode == .insensitive || (mode == .auto && html && foldedByDefault key')
  n.attrs.any fun (name, v) =>
    let sameKey := if html then key' == lower name else
      match adjustedLocal? name with
      | some localName => anyNS && key == localName
      | none => key == name
    sameKey && (op == .present ||
      if foldVal then attrValue op (lower v) (lower val) else attrValue op v val)

private def isElement (d : Doc) (i : Nat) := (node d i).kind == .element

-- Confirm the forward edge too. A detached root may still carry 0 or an
-- old parent index, but must not inherit that node's ancestors or siblings.
private def parent? (d : Doc) (i : Nat) : Option Nat :=
  let p := (node d i).parent
  if p != i && (node d p).children.contains i then some p else none

private def parentElement? (d : Doc) (i : Nat) : Option Nat :=
  (parent? d i).filter (isElement d)

private def splitSiblings (i : Nat) : List Nat → List Nat → List Nat × List Nat
  | [], _ => ([], [])
  | j :: js, rev => if i == j then (rev, js) else splitSiblings i js (j :: rev)

private def siblings (d : Doc) (i : Nat) : List Nat × List Nat :=
  let p := (node d i).parent
  if i == p then ([], [])
  else splitSiblings i (node d p).children.toList []

private def sameKind (d : Doc) (n : Node) (ofType : Bool) (j : Nat) : Bool :=
  let m := node d j
  m.kind == .element && (!ofType || (m.ns == n.ns && m.tag == n.tag))

private def positionMatches (pos : Nat) (a b : Int) : Bool :=
  let delta := (pos : Int) - b
  if a == 0 then delta == 0 else delta % a == 0 && delta / a ≥ 0

private def matchAtom (d : Doc) (i : Nat) (n : Node) : Atom → Bool
  | .tag emptyNS key =>
    (!emptyNS || n.ns == "") && (match key with
      | none => true
      | some k => if isHtml n then lower n.tag == lower k else n.tag == k)
  | .id s => field? n "id" == some s
  | .cls s => (field? n "class").any (hasWord · s)
  | .attr anyNS key op val mode => matchAttr n anyNS key op val mode
  | .root => (parent? d i).any fun p => (node d p).kind == .document
  | .empty => !n.children.any fun j =>
    let c := node d j
    c.kind == .element || (c.kind == .text && !c.data.isEmpty)
  | .link => isHtml n && (["a", "area", "link"].contains (lower n.tag)) && (field? n "href").isSome
  | .never => false
  | .nth ofType fromEnd a b =>
    let (left, right) := siblings d i
    let side := if fromEnd then right else left
    positionMatches (side.countP (sameKind d n ofType) + 1) a b
  | .only ofType =>
    let (left, right) := siblings d i
    let counts := sameKind d n ofType
    !left.any counts && !right.any counts

private def compoundAt (d : Doc) (i : Nat) (c : Compound) : Bool :=
  let n := node d i
  n.kind == .element && c.all fun t => matchAtom d i n t.atom != t.negated

private def ancestorSatisfies (d : Doc) (ok : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => false
  | k+1, i =>
    match parentElement? d i with
    | none => false
    | some p => ok p || ancestorSatisfies d ok k p

-- Search right to left. For existential hops, test the *whole* remaining
-- chain at each candidate; committing to the closest match would be unsound.
private def matchesLeft (d : Doc) : List (Rel × Compound) → Nat → Bool
  | [], _ => true
  | (rel, c) :: rest, i =>
    let ok := fun j => compoundAt d j c && matchesLeft d rest j
    match rel with
    | .child => (parentElement? d i).any ok
    | .descendant => ancestorSatisfies d ok d.size i
    | .adjacent => ((siblings d i).1.find? (isElement d)).any ok
    | .sibling => (siblings d i).1.any ok

/-- Test one current element (also usable inside an already detached subtree). -/
def «matches» (d : Doc) (selectors : Selectors) (i : Nat) : Bool :=
  selectors.any fun s => compoundAt d i s.subject && matchesLeft d s.left i

/-- Union of the groups, once per element, in current document preorder. -/
def query (d : Doc) (s : String) : Option (List Nat) := do
  let selectors ← parseSelectors? s
  return (elementIds d).filter («matches» d selectors)

end Htmlq.Css



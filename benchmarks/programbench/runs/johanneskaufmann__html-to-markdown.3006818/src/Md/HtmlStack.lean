import Md.Types
namespace Md.HtmlStack
open Md.Types

inductive Phase where
  | beforeHtml | beforeHead | head | afterHead | main | afterBody | afterFrames
  deriving Inhabited, BEq

inductive Zone where
  | body | table | section | row | cell | caption | cols | selectBox | templateBox | frames
  deriving Inhabited, BEq

inductive Kind where
  | html | svg | math
  deriving Inhabited, BEq

/-- Finished children and a pending run of adjacent character tokens, both reversed. -/
structure Kids where
  rev : List Node := []
  chunks : List String := []
  deriving Inhabited

def Kids.revNodes (k : Kids) : List Node :=
  match k.chunks with
  | [] => k.rev
  | [s] => .txt s :: k.rev
  | ss => .txt (String.join ss.reverse) :: k.rev

def Kids.put (k : Kids) (n : Node) : Kids :=
  match n with
  | .txt s => if s.isEmpty then k else { k with chunks := s :: k.chunks }
  | .el .. => { rev := n :: k.revNodes }

def Kids.empty (k : Kids) : Bool := k.rev.isEmpty && k.chunks.isEmpty

structure Frame where
  tag : String
  attrs : Attrs := []
  key : Nat := 0
  kids : Kids := {}
  before : Kids := {}
  hadComment : Bool := false
  retiredForm : Bool := false
  fostered : Bool := false
  kind : Kind := .html
  zone : Zone := .body
  pOpen : Bool := false
  tmpl : Bool := false
  deriving Inhabited

def Frame.node (f : Frame) := Node.el f.tag f.attrs f.kids.revNodes.reverse

inductive Active where
  | marker (key : Nat)
  | fmt (key : Nat) (tag : String) (attrs : Attrs)
  deriving Inhabited

structure Tree where
  stack : List Frame := [{tag := "head"}]
  active : List Active := []
  serial : Nat := 1
  phase : Phase := .beforeHtml
  htmlAttrs : Attrs := []
  headNode : Node := .el "head" [] []
  between : Kids := {}
  formKey : Option Nat := none
  quirks : Bool := true
  framesOK : Bool := true
  deriving Inhabited

def current (s : Tree) : Frame := s.stack.headD {tag := "body"}
def zone (s : Tree) : Zone := (current s).zone

def isTableParent (t : String) : Bool := ["table","tbody","thead","tfoot","tr"].contains t
def sectionTag (t : String) : Bool := ["tbody","thead","tfoot"].contains t
def cellTag (t : String) : Bool := t == "td" || t == "th"

def tablePart (t : String) : Bool :=
  cellTag t || sectionTag t || ["caption","col","colgroup","tr"].contains t

def markerTag (t : String) : Bool :=
  cellTag t || ["applet","caption","marquee","object","template"].contains t

def scopeWall (t : String) : Bool :=
  markerTag t || ["table","html","foreignObject","desc","title","annotation-xml","mi","mo","mn","ms","mtext"].contains t

def selectZone (t : String) (z : Zone) : Zone :=
  match t with
  | "table" => .table
  | "thead" | "tfoot" | "tbody" => .section
  | "tr" => .row
  | "td" | "th" => .cell
  | "caption" => .caption
  | "colgroup" => .cols
  | "select" => .selectBox
  | "template" => .templateBox
  | "frameset" => .frames
  | _ => z

def newFrame (p : Frame) (t : String) (as : Attrs) (id : Nat) (k : Kind) (foster : Bool) : Frame :=
  { tag := t, attrs := as, key := id, kind := k,
    fostered := foster && p.kind == .html && isTableParent p.tag,
    pOpen := t == "p" || (p.pOpen && !(scopeWall t || t == "button")),
    tmpl := p.tmpl || (k == .html && t == "template"),
    zone := if k == .html then selectZone t p.zone else p.zone }

def push (s : Tree) (t : String) (as : Attrs) (foster := false) (k := Kind.html) : Tree :=
  let f := newFrame (current s) t as s.serial k foster
  { s with
    stack := f :: s.stack
    serial := s.serial + 1
    active := if k == .html && markerTag t then .marker f.key :: s.active else s.active }

private def appendTo (k : Kids) (seqn : List Node) (n : Node) := (seqn.foldl Kids.put k).put n

private def insertBefore (seqn : List Node) (n : Node) : List Frame → List Frame
  | [] => []
  | p :: ps =>
    if p.tag == "table" then {p with before := appendTo p.before seqn n} :: ps
    else if p.tag == "template" || ps.isEmpty then {p with kids := appendTo p.kids seqn n} :: ps
    else p :: insertBefore seqn n ps

private def insertNodes (fs : List Frame) (seqn : List Node) (n : Node) (pre : Bool) : List Frame :=
  match fs with
  | [] => []
  | p :: ps =>
    if pre then insertBefore seqn n fs
    else {p with kids := appendTo p.kids seqn n} :: ps

def put (s : Tree) (n : Node) (foster := false) : Tree :=
  {s with stack := insertNodes s.stack [] n (foster && isTableParent (current s).tag)}

private def dropMarker (k : Nat) : List Active → List Active
  | [] => []
  | .marker id :: es => if k == id then es else dropMarker k es
  | _ :: es => dropMarker k es

private def popOne (s : Tree) : Tree :=
  match s.stack with
  | c :: p :: ps =>
    {s with
      stack := insertNodes (p :: ps) c.before.revNodes.reverse c.node c.fostered,
      active := if c.kind == .html && markerTag c.tag then dropMarker c.key s.active else s.active }
  | _ => s

private def popPhysical : Nat → Tree → Tree
  | 0, s => s
  | n+1, s => popPhysical n (popOne s)

private def finishRetired (s : Tree) : Tree :=
  if (current s).retiredForm then popPhysical (s.stack.takeWhile Frame.retiredForm).length s else s

def pop (s : Tree) := finishRetired (popOne s)
def popN (n : Nat) (s : Tree) := finishRetired (popPhysical n s)

def rootNode (s : Tree) : Node := (current (popN s.stack.length s)).node

def distance (found wall : Frame → Bool) : List Frame → Nat → Option Nat
  | [], _ => none
  | f :: fs, n =>
    if found f then some n else if wall f then none else distance found wall fs (n+1)

def depthWhere (s : Tree) (p : String → Bool) (wall : String → Bool := fun _ => false) : Option Nat :=
  distance (fun f => !f.retiredForm && f.kind == .html && p f.tag) (fun f => !f.retiredForm && wall f.tag) s.stack 0

def trimWhere (s : Tree) (p : String → Bool) (wall : String → Bool) (incl := true) : Tree :=
  match depthWhere s p wall with
  | none => s
  | some n => popN (if incl then n+1 else n) s

def closeNamed (s : Tree) (t : String) (wall : String → Bool := scopeWall) : Tree :=
  trimWhere s (· == t) wall

def closeP (s : Tree) : Tree :=
  if (current s).pOpen then closeNamed s "p" (fun t => scopeWall t || t == "button") else s

def mergeAttrs (old extra : Attrs) : Attrs :=
  old ++ extra.filter (fun p => !(old.any (fun q => p.1 == q.1)))

def mergeBody (fs : List Frame) (as : Attrs) : List Frame := match fs with
  | [] => []
  | [f] => [if f.tag == "body" then {f with attrs := mergeAttrs f.attrs as} else f]
  | f :: g :: gs => f :: mergeBody (g :: gs) as

def activeId (name : String) : List Active → Option Nat
  | .fmt id tag _ :: es => if name == tag then some id else activeId name es
  | _ => none

def removeActive (es : List Active) (k : Nat) := es.filter fun
  | .fmt id _ _ => id != k
  | _ => true

private def splitMissing (fs : List Frame) : List Active → List Active → List Active × List Active
  | [], acc => (acc, [])
  | .marker x :: rest, acc => (acc, .marker x :: rest)
  | .fmt id tag as :: es, acc =>
    if fs.any (fun f => f.key == id) then (acc, .fmt id tag as :: es)
    else splitMissing fs es (.fmt id tag as :: acc)

def pushFmt (s : Tree) (name : String) (as : Attrs) (foster := false) : Tree :=
  let s' := push s name as foster
  {s' with active := .fmt s.serial name as :: s.active}

def reconstruct (s : Tree) (foster := false) : Tree :=
  match s.active with
  | .fmt _ _ _ :: _ =>
    let (missing, keep) := splitMissing s.stack s.active []
    missing.foldl (fun st e => match e with
      | .fmt _ name as => pushFmt st name as foster
      | _ => st) {s with active := keep}
  | _ => s

end Md.HtmlStack

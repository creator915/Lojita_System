import Htmlq.Types
namespace Htmlq.Traverse
open Htmlq.Types

abbrev Predicate := Doc → Nat → Bool
abbrev Record := Doc → Nat → Option String

private def append (acc : String) : Option String → String
  | some s => (acc ++ s).push '\n'
  | none => acc

/-- The iterator keeps its pending edge when the document is edited. A
    snapshot list of selected IDs would incorrectly continue into siblings
    even after the subtree containing the next edge is detached. -/
inductive Edge where
  | enter (id : Nat)
  | leave (id : Nat)

structure Walk where
  doc : Doc
  sibling : Array Nat
  edge : Edge
  out : String := ""

def indexSiblings (d : Doc) : Array Nat := d.foldl (init := Array.replicate d.size d.size)
  fun a n => (n.children.foldl (init := (a, d.size)) fun (links,p) c =>
    (if p == d.size then links else links.set! p c, c)).1

private def detach (d : Doc) (links : Array Nat) (i : Nat) : Doc × Array Nat :=
  let n := node d i
  let p := n.parent
  if p >= d.size || p == i then (d, links) else
    let parent := node d p
    let prev := ((parent.children.toList.takeWhile (· != i)).getLast?)
    let next := links[i]?.getD d.size
    let links := match prev with | some prevId => links.set! prevId next | none => links
    let d := d.set! p { parent with children := parent.children.filter (· != i) }
    (d.set! i { n with parent := d.size }, links.set! i d.size)

private def orphanChildren (d : Doc) (i : Nat) : Doc :=
  (node d i).children.foldl (fun doc c => doc.set! c { node doc c with parent := d.size }) d

def visit (test removeTest : Predicate) (emit : Record) : Nat → Walk → String
  | 0, w => w.out
  | k+1, w =>
    let d := w.doc
    match w.edge with
    | .leave i =>
      let next := w.sibling[i]?.getD d.size
      if next < d.size then visit test removeTest emit k { w with edge := .enter next }
      else
        let p := (node d i).parent
        if i == 0 || p >= d.size then w.out
        else visit test removeTest emit k { w with edge := .leave p }
    | .enter i =>
      let n := node d i
      let first := n.children[0]?
      let edge := match first with | some c => Edge.enter c | none => Edge.leave i
      let (doc, links, out) :=
        if n.kind == .element && test d i then
          match (subtree d i).find? (fun j => (node d j).kind == .element && removeTest d j) with
          | some bad => let (doc, links) := detach d w.sibling bad; (doc, links, w.out)
          | none => (d, w.sibling, append w.out (emit d i))
        else (d, w.sibling, w.out)
      let doc := if first.isSome && (node doc i).parent >= doc.size then orphanChildren doc i else doc
      visit test removeTest emit k { doc, sibling := links, out, edge }

/-- Plain queries can walk a stable preorder. In removal mode, finding a
    removable node skips that output record, then iteration continues on the
    mutated tree, using the edge saved before processing the record. -/
def records (d : Doc) (sel : Predicate) (rem : Option Predicate) (emit : Record) : String :=
  match rem with
  | none => (elementIds d).foldl (fun acc i => if sel d i then append acc (emit d i) else acc) ""
  | some r => visit sel r emit (2 * d.size + 1) { doc := d, sibling := indexSiblings d, edge := .enter 0 }

end Htmlq.Traverse

import Htmlq.Types
import Htmlq.TreeBuilder
namespace Htmlq.Formatting

open Htmlq.Types Htmlq.TreeBuilder

private def insertBefore {α : Type} [BEq α] (xs : List α) (anchor x : α) : List α :=
  xs.flatMap fun a => if a == anchor then [x,a] else [a]

-- Move, rather than copy, an existing subtree. Child order and the parent
-- backlink are updated together; a newly allocated clone starts unattached.
private def move (s : State) (id p : Nat) (before : Option Nat := none) : State :=
  let old := (s.atId id).parent
  let d := s.doc.modify old fun n => {n with children := n.children.filter (· != id)}
  let d := d.modify p fun n =>
    let kids := match before with
      | none => n.children.push id
      | some b => (insertBefore n.children.toList b id).toArray
    {n with children := kids}
  {s with doc := d.modify id fun n => {n with parent := p}}

private structure Chain where
  tree : State
  last : Nat
  bookmark : Option Nat
  count : Nat := 0

private def extend (c : Chain) (id : Nat) : Chain :=
  let s := c.tree
  let count := c.count + 1
  let fs := if count > 3 then s.formatting.erase (some id) else s.formatting
  if !fs.contains (some id) then
    {c with count, tree := {s with formatting := fs, stack := s.stack.erase id}}
  else
    let fresh := s.doc.size
    let clone := {s.atId id with parent := 0, children := #[]}
    let fs := fs.map (fun i => if i == some id then some fresh else i)
    let stk := s.stack.map (fun i => if i == id then fresh else i)
    let s := {s with doc := s.doc.push clone, formatting := fs, stack := stk}
    {last := fresh, tree := move s c.last fresh, bookmark := some (c.bookmark.getD fresh), count}

private def splice (s : State) (fmt block : Nat) : State :=
  let ancestor := ((s.stack.dropWhile (· != fmt)).drop 1).headD s.htmlId
  let between := ((s.stack.dropWhile (· != block)).drop 1).takeWhile (· != fmt)
  let chain := between.foldl extend {tree := s, last := block, bookmark := none}
  let s := chain.tree
  let (p,b) := s.placeAt ancestor
  let s := move s chain.last p b
  let fresh := s.doc.size
  let kids := (s.atId block).children
  let clone := {s.atId fmt with parent := block, children := kids}
  let d := s.doc.modify block fun n => {n with children := #[fresh]}
  let d := kids.foldl (fun (acc : Doc) k => acc.modify k fun n => {n with parent := fresh}) d
  let fs := match chain.bookmark with
    | none => s.formatting.map fun i => if i == some fmt then some fresh else i
    | some m => insertBefore (s.formatting.erase (some fmt)) (some m) (some fresh)
  {s with doc := d.push clone, formatting := fs, stack := insertBefore (s.stack.erase fmt) block fresh}

private def agency (subject : String) : Nat → State → State
  | 0, s => s
  | rounds+1, s =>
    match s.active subject with
    | none => s.closeScoped [subject] special
    | some fmt =>
      let inner := s.stack.takeWhile (· != fmt)
      if !s.stack.contains fmt then {s with formatting := s.formatting.erase (some fmt)}
      else if inner.any (fun i => scopeBarrier (s.atId i)) then s
      else
        match inner.reverse.find? (fun i => special (s.atId i)) with
        | none => {s.popThrough fmt with formatting := s.formatting.erase (some fmt)}
        | some block => agency subject rounds (splice s fmt block)

def finish (s : State) (subject : String) : State :=
  if s.here subject && !s.formatting.contains (some s.top) then s.pop else agency subject 8 s

end Htmlq.Formatting


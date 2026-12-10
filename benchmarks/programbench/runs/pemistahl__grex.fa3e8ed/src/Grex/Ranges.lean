import Grex.Types
import Grex.Automaton
import Std.Data.HashMap
namespace Grex.Ranges

open Grex.Types

-- Only the outer repetition participates; e.g. three successive literal
-- pieces are not a single edge with the body of a three-piece repetition.
private structure Run where
  body : Piece
  lo : Nat
  hi : Nat

private def asRun : Piece → Run
  | .rep p lo hi => ⟨p, lo, hi⟩
  | p => ⟨p, 1, 1⟩

-- Node 0 is the root. Every other node stores its incoming edge. Indices
-- are stable: allocation only appends, and relabeling keeps the children.
private structure Node where
  label : Piece
  children : List Nat := []
  accepting : Bool := false
  deriving Inhabited

private def spelling : Piece → String
  | .lit s => s
  | .cls c => "\\" ++ String.singleton c
  | .cat a b => spelling a ++ spelling b
  | .cluster p => spelling p
  | .rep p lo _ => String.join (List.replicate lo (spelling p))

private def sameSymbol (a b : Piece) : Bool :=
  a.equal b || spelling a == spelling b

private def advance (trie : Array Node) (parent : Nat) (p : Piece) : Array Node × Nat :=
  let siblings := (trie.getD parent default).children
  let existing := fun i => asRun (trie.getD i default).label
  let incoming := asRun p
  -- Inspect newest siblings first. An increasing interval can only be
  -- reused at its current upper endpoint or extended by one.
  match siblings.find? (fun i =>
      let old := existing i
      sameSymbol old.body incoming.body && (incoming.hi == old.hi || incoming.hi == old.hi + 1)) with
  | some i =>
    if (existing i).hi == incoming.hi then (trie, i)
    else
      let trie := trie.modify i fun n =>
        let old := asRun n.label
        { n with label := .rep incoming.body old.lo incoming.hi }
      (trie, i)
  | none =>
    let i := trie.size
    let trie := trie.modify parent fun n => { n with children := i :: n.children }
    (trie.push { label := p }, i)

-- Keep the state identities, even where two distinct siblings have grown
-- to the same range. Their continuations may be different.
def build (xs : List (List Piece)) : Grex.Automaton.Trie := Id.run do
  let mut ns : Array Node := #[default]
  for word in xs do
    let mut i := 0
    for p in word do
      let (ns', j) := advance ns i p
      ns := ns'
      i := j
    ns := ns.modify i (fun n => { n with accepting := true })
  let mut alphabet := #[]
  let mut labels : Std.HashMap String Nat := {}
  let mut codes := #[0]
  for i in [1:ns.size] do
    let p := ns[i]!.label
    let k := Grex.Automaton.symbolKey p
    let code := labels.getD k alphabet.size
    if code == alphabet.size then
      labels := labels.insert k code
      alphabet := alphabet.push p
    codes := codes.push code
  let nodes := ns.map fun n =>
    { finalState := n.accepting, edges := n.children.map fun i => (codes[i]!,i) : Grex.Automaton.Node }
  return {nodes, alphabet, symbols := labels}

end Grex.Ranges

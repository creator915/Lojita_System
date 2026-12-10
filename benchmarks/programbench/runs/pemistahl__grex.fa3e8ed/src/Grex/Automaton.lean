import Grex.Types
import Std.Data.HashMap
namespace Grex.Automaton
open Grex.Types

-- Symbols, rather than their printed spellings, are the alphabet of the DFA.
def symbolKey : Piece → String
  | .lit s => "l" ++ toString s.utf8ByteSize ++ ":" ++ s
  | .cls c => "s" ++ String.singleton c
  | .cluster p => "g" ++ symbolKey p
  | .cat a b => "c" ++ symbolKey a ++ symbolKey b
  | .rep p l h => "r" ++ toString l ++ "," ++ toString h ++ ";" ++ symbolKey p

structure Node where
  finalState : Bool := false
  edges : List (Nat × Nat) := []
  deriving Inhabited

structure Trie where
  nodes : Array Node := #[{}]
  alphabet : Array Piece := #[]
  symbols : Std.HashMap String Nat := {}

def addPath (t : Trie) (word : List Piece) : Trie := Id.run do
  let mut state := 0
  let mut t := t
  for p in word do
    let key := symbolKey p
    let sym := t.symbols.getD key t.alphabet.size
    if sym == t.alphabet.size then
      t := { t with symbols := t.symbols.insert key sym, alphabet := t.alphabet.push p }
    let n := t.nodes[state]!
    match n.edges.find? (fun kv => kv.1 == sym) with
    | some (_, dest) => state := dest
    | none =>
      let next := t.nodes.size
      let nodes := (t.nodes.set! state {n with edges := (sym, next) :: n.edges}).push {}
      t := {t with nodes}
      state := next
  return {t with nodes := t.nodes.modify state (fun n => {n with finalState := true})}

-- Intern right languages bottom-up. Children of a trie node have greater indices;
-- two residual states are equivalent iff acceptance and their labeled
-- transitions into already-canonical residual states agree.
def minimize (ns : Array Node) : Array Node × Nat := Id.run do
  let mut ids := Array.replicate ns.size 0
  let mut states : Array Node := #[]
  let mut bySig : Std.HashMap (Bool × List (Nat × Nat)) Nat := {}
  for off in [:ns.size] do
    let i := ns.size - (off+1)
    let node := ns[i]!
    let edges := node.edges.map (fun (k,d) => (k, ids[d]!))
    let sig := (node.finalState, edges.mergeSort (fun a b => a.1 ≤ b.1))
    let idx := bySig.getD sig states.size
    if idx == states.size then
      states := states.push {node with edges := edges}
      bySig := bySig.insert sig idx
    ids := ids.set! i idx
  return (states, ids[0]!)

def visit (states : Array Node) : Nat → List Nat → Array Bool → Array Nat → Array Nat
  | 0, _, _, order => order
  | _+1, [], _, order => order
  | k+1, i::rest, seen, order =>
    if seen[i]! then visit states k rest seen order
    else
      visit states k ((states[i]!.edges.map Prod.snd) ++ rest)
        (seen.set! i true) (order.push i)

structure Row where
  edges : List (Nat × Regex) := []
  rhs : Option Regex := none
  deriving Inhabited

abbrev Join := Regex → Regex → Regex

def joinEdge (union : Join) (dest : Nat) (r : Regex) : List (Nat × Regex) → List (Nat × Regex)
  | [] => [(dest,r)]
  | e::es => if dest == e.1 then (dest, union e.2 r)::es else e :: joinEdge union dest r es

structure Equations where
  rows : Array Row
  incoming : Array (List Nat)

def putEdge (union : Join) (st : Equations) (src dest : Nat) (r : Regex) : Equations :=
  let row := st.rows[src]!
  let incoming := if row.edges.any (fun kv => kv.1 == dest) then st.incoming
    else st.incoming.modify dest (fun ks => src :: ks)
  {rows := st.rows.set! src {row with edges := joinEdge union dest r row.edges}, incoming}

def initRows (union : Join) (ns : Array Node) (order : Array Nat) (alph : Array Piece) : Equations := Id.run do
  let mut ids := Array.replicate ns.size 0
  for j in [:order.size] do
    ids := ids.set! order[j]! j
  let mut st : Equations := ⟨Array.replicate order.size {}, Array.replicate order.size []⟩
  for j in [:order.size] do
    let n := ns[order[j]!]!
    if n.finalState then
      st := {st with rows := st.rows.modify j (fun r => {r with rhs := some .eps})}
    for (k,d) in n.edges.reverse do
      st := putEdge union st j ids[d]! (.atom alph[k]!)
  return st

-- Sparse elimination in reverse DFS order. Incoming references to state i
-- are replaced by its remaining linear equation; there are no cycles.
def eliminate (union concat : Join) (st : Equations) : Regex := Id.run do
  let count := st.rows.size
  let mut st := st
  for offset in [:count-1] do
    let i := count - 1 - offset
    let row := st.rows[i]!
    for j in st.incoming[i]! do
      if j < i then
        let parent := st.rows[j]!
        if let some (_,lbl) := parent.edges.find? (fun kv => kv.1 == i) then
          let rhs := match row.rhs with
            | none => parent.rhs
            | some x =>
              let y := concat lbl x
              some (match parent.rhs with | none => y | some v => union v y)
          let remaining := parent.edges.filter (fun kv => kv.1 != i)
          st := {st with rows := st.rows.set! j ⟨remaining, rhs⟩}
          for (k,next) in row.edges do
            st := putEdge union st j k (concat lbl next)
    st := {st with rows := st.rows.set! i {}, incoming := st.incoming.set! i []}
  return st.rows[0]!.rhs.getD .eps

def solve (union concat : Join) (trie : Trie) (reduce : Bool) : Regex :=
  let (states, root) := if reduce then minimize trie.nodes else (trie.nodes, 0)
  let edgeCount := states.foldl (fun n s => n + s.edges.length) 0
  let ordering := if reduce then states else states.map (fun n => { n with edges := n.edges.reverse })
  let order := visit ordering (edgeCount + 2) [root] (Array.replicate states.size false) #[]
  eliminate union concat (initRows union states order trie.alphabet)

def compile (union concat : Join) (xs : List (List Piece)) (reduce : Bool := true) : Regex :=
  match xs with
  | [] => .eps
  | [w] => w.foldr (fun p r => concat (.atom p) r) .eps
  | _ =>
    let trie := xs.foldl addPath {}
    solve union concat trie reduce

end Grex.Automaton

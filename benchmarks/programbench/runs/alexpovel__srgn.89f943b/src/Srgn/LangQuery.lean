import Srgn.Types
import Srgn.LangLex
import Srgn.LangModel
import Srgn.LangPattern
namespace Srgn.LangQuery

open Srgn.Types Srgn.LangLex Srgn.LangModel Srgn.LangPattern

def earlier (a b : Span) := a.start < b.start || (a.start == b.start && a.stop ≥ b.stop)

def union (ss : List Span) : List Span := Id.run do
  let mut acc : List Span := []
  for s in ss.mergeSort earlier do
    if s.start ≥ s.stop then continue
    if let p :: ps := acc then
      if s.start ≤ p.stop then
        acc := {p with stop := max p.stop s.stop} :: ps
        continue
    acc := s :: acc
  return acc.reverse

def subtract (ss mask : List Span) : List Span := Id.run do
  let mut neg := union mask
  let mut acc := []
  for s in union ss do
    let mut i := s.start
    neg := neg.dropWhile (fun t => t.stop ≤ i)
    for h in neg do
      if h.start ≥ s.stop then break
      if i < h.start then acc := (⟨i,h.start⟩ : Span) :: acc
      i := max i h.stop
      if i ≥ s.stop then break
    if i < s.stop then acc := ⟨i,s.stop⟩ :: acc
  return acc.reverse

structure Item where
  n : Node
  parent : Span
  deriving Inhabited

def indexNodes (ns : Nodes) (sentinel : Nat) : Array Item := Id.run do
  let xs := (ns.toList.filter fun n => !n.typ.isEmpty && n.start < n.stop).mergeSort
    (fun n m => earlier n.toSpan m.toSpan)
  let mut stack : List Span := []
  let mut out := #[]
  let noParent : Span := ⟨sentinel,sentinel⟩
  for n in xs do
    let s := n.toSpan
    stack := stack.dropWhile (fun p => p == s || !containsSpan p s)
    out := out.push ⟨n,stack.head?.getD noParent⟩
    stack := s :: stack
  return out

structure Binding where
  caps : List (String × Span) := []
  conds : List (List Form) := []
  deriving Inhabited

def Binding.plus (a b : Binding) : Binding := ⟨a.caps ++ b.caps, a.conds ++ b.conds⟩
def Binding.capt (b : Binding) (t : Term) (n : Node) : Binding :=
  {b with caps := (t.caps.map fun s => (s,n.toSpan)) ++ b.caps}

def direct (p : Node) (c : Item) (field : String) :=
  if !field.isEmpty then p.fields.any (fun (k,s) => k == field && s == c.n.toSpan)
  else containsSpan p.toSpan c.n.toSpan && ((c.n.toSpan == p.toSpan && p.typ != c.n.typ) ||
    c.parent == p.toSpan || p.fields.any (fun (_,s) => s == c.n.toSpan && p.typ != c.n.typ))

def named (n : Node) := !n.typ.startsWith "="

def intervene (kids : Array Item) (lo hi : Nat) :=
  kids.any fun c => named c.n && lo ≤ c.n.start && c.n.stop ≤ hi

def nameFits (k : String) (n : Node) :=
  let k := splitType k
  n.typ == k || (k == "_" && named n)

def runChildren (items : Array Item) (p : Node) (ts : Terms)
    (ev : Form → Item → List Binding) (pastStart : Option Nat := none) : List Binding := Id.run do
  if ts.absent.any (fun name => p.fields.any (·.1 == name)) then return []
  if ts.pats.isEmpty then return [⟨[],ts.conditions⟩]
  let kids := items.filter (fun c => direct p c "")
  let mut states := #[(pastStart.getD p.start, (default : Binding))]
  for t in ts.pats do
    let candidates := if t.field.isEmpty then kids else items.filter (fun c => direct p c t.field)
    let mut next := #[]
    for (past,b) in states do
      let mut ok := false
      for c in candidates do
        if c.n.start < past || (t.anchored && intervene kids past c.n.start) then continue
        for found in ev t.form c do
          ok := true
          next := next.push (c.n.stop,b.plus (found.capt t c.n))
      if !ok && ["?","*"].contains t.quant then next := next.push (past,b)
    states := next
    if states.isEmpty then break
  let mut out := []
  for (past,b) in states do
    if !ts.anchorEnd || !intervene kids past p.stop then out := {b with conds := ts.conditions ++ b.conds} :: out
  return out

def evalForm (cs : Chars) (items : Array Item) : Nat → Form → Item → List Binding
  | 0, _, _ => []
  | fuel+1, form, it => Id.run do
    let n := it.n
    match form with
    | .atom a =>
      if a.quoted then
        if substr cs n.start n.stop == a.val then return [default] else return []
      if a.val == "_" || nameFits a.val n then return [default] else return []
    | .tree _ alt fs =>
      let some head := fs.head? | return []
      let recur := evalForm cs items fuel
      if alt || head.key.isEmpty then
        let ts := terms fs
        let opts := if alt then ts.pats else ts.pats.take 1
        let mut out := []
        for t in opts do
          for b in recur t.form it do
            let b := b.capt t n
            if !alt && ts.pats.length > 1 then
              let parentNode := node it.parent ""
              let rest := {ts with pats := ts.pats.drop 1}
              for more in runChildren items parentNode rest recur (some n.stop) do out := b.plus more :: out
            else out := {b with conds := ts.conditions ++ b.conds} :: out
        return out
      if !nameFits head.key n then return []
      return runChildren items n (terms (fs.drop 1)) recur

def argText (cs : Chars) (b : Binding) (f : Form) : Option String :=
  match f with
  | .atom a =>
    if !a.quoted && a.val.startsWith "@" then
      (b.caps.find? (·.1 == uncap a.val)).map fun (_,s) => substr cs s.start s.stop
    else some a.val
  | _ => none

def predicate (testName : String → String → Bool) (cs : Chars) (b : Binding) (args : List Form) : Bool := Id.run do
  let h :: x :: rest := args | return true
  let op := h.key
  let neg := op.contains "not-"
  let some s := argText cs b x | return false
  let vs := rest.filterMap (argText cs b)
  let v := vs.head?.getD ""
  if op.contains "eq?" then return (s == v) != neg
  if op.contains "match?" then return testName v s != neg
  if op.contains "any-of?" then return vs.contains s != neg
  return true

def execute (testName : String → String → Bool) (cs : Chars) (ns : Nodes) (q : Terms) (fuel : Nat) : List Span := Id.run do
  let items := indexNodes ns (cs.size+1)
  let mut positives := []
  let mut negatives := []
  for t in q.pats do
    for it in items do
      for b in evalForm cs items fuel t.form it do
        let b := b.capt t it.n
        if b.conds.all (predicate testName cs b) then
          for (name,s) in b.caps do
            if name.startsWith "_SRGN_IGNORE" then negatives := s :: negatives
            else positives := s :: positives
  return subtract positives negatives

end Srgn.LangQuery

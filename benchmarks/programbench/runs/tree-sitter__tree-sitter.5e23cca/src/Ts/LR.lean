import Ts.Types
import Ts.Emit
import Ts.Format
namespace Ts.LR
open Ts.Types Ts.Emit

-- Lower a grammar to a finite production system. Repetitions get their own
-- hidden nonterminal and language-preserving left-recursive productions.
abbrev Rhs := List String
abbrev Productions := List (String × Rhs)
structure Syntax where
  terminals : List Token := []
  variables : List Token := []
  prods : Productions := []
  deriving Inhabited

def lexical (j : J) := ["STRING","PATTERN","TOKEN","IMMEDIATE_TOKEN"].contains (kind j)

def simple (spec : J) (root : String) : Bool :=
  let rules := spec.get "rules"
  let start := rules.get root
  let rep := ["REPEAT","REPEAT1"].contains (kind start)
  let inner := if rep then start.get "content" else start
  let seq := kind inner == "SEQ"
  let pieces := if seq || kind inner == "CHOICE" then parts inner else [inner]
  !(rep && seq) && pieces.all fun p =>
    (kind p == "SYMBOL" && lexical (rules.get (p.string "name"))) ||
    (kind p == "BLANK" && !seq) || ["STRING","PATTERN"].contains (kind p)

def product (a b : List Rhs) :=
  ((a.take 256).flatMap fun x => (b.take 256).map (x ++ ·)).take 1024

def lower (rules : J) (owner : String) : Nat → Syntax → J → Syntax × List Rhs
  | 0, sys, _ => (sys,[])
  | n+1, sys, j => Id.run do
    let tag := kind j
    if tag == "BLANK" then return (sys,[[]])
    if tag == "SYMBOL" then
      let k := j.string "name"
      if !lexical (rules.get k) then return (sys,[["sym_" ++ ident k]])
    if tag == "SYMBOL" || lexical j then
      let t := token owner rules (sys.terminals.length+1) j
      if sys.terminals.any (·.id == t.id) then return (sys,[[t.id]])
      return ({sys with terminals := sys.terminals ++ [t]},[[t.id]])
    if tag == "CHOICE" || tag == "SEQ" then
      let mut rhs := if tag == "CHOICE" then [] else [[]]
      let mut acc := sys
      for child in parts j do
        let (s,alts) := lower rules owner n acc child
        acc := s
        rhs := if tag == "CHOICE" then rhs ++ alts else product rhs alts
      return (acc,rhs)
    let (acc,rhs) := lower rules owner n sys (j.get "content")
    if tag == "REPEAT" || tag == "REPEAT1" then
      let name := owner ++ "_repeat" ++ toString acc.variables.length
      let id := "aux_sym_" ++ ident name
      let v : Token := {id,name,visible := false}
      let ps := (rhs.filter (!·.isEmpty)).flatMap fun x => [(id,x),(id,id::x)]
      return ({acc with variables := acc.variables ++ [v],prods := acc.prods ++ ps},
        if tag == "REPEAT" then [[id],[]] else [[id]])
    return (acc,rhs)

def system (spec : J) (root : String) : Syntax := Id.run do
  let rules := spec.get "rules"
  let mut sys : Syntax := {prods := [("",["sym_" ++ ident root])]}
  for (k,v) in rules.fields do
    if k != root && lexical v then continue
    let id := "sym_" ++ ident k
    let (acc,rhs) := lower rules k 128 sys v
    let nt : Token := {id,name := k,named := true,visible := !k.startsWith "_"}
    sys := {acc with variables := acc.variables ++ [nt], prods := acc.prods ++ rhs.map (id,·)}
  return sys

-- An LR item is a production index and its cursor. Sort items before
-- interning states so graph equality is independent of traversal order.
abbrev Item := Nat × Nat
abbrev Items := List Item

def after (ps : Productions) (i : Item) := ((ps[i.1]?.getD ("",[])).2)[i.2]?

def closure (ps : Productions) (kernel : Items) : Items := Id.run do
  let mut seen := kernel
  let mut done : List String := []
  for _ in [:ps.length+1] do
    let n := seen.length
    for it in seen do
      if let some k := after ps it then
        if done.contains k then continue
        done := k::done
        for ((lhs,_),j) in ps.zipIdx do
          if k == lhs && !seen.contains (j,0) then seen := (j,0)::seen
    if seen.length == n then break
  return seen.mergeSort fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2)

structure Node where
  items : Items
  edges : List (String × Nat)

def automaton (ps : Productions) : List Node := Id.run do
  let mut states := #[closure ps [(0,0)]]
  let mut rows := []
  for k in [:4096] do
    let some items := states[k]? | break
    let mut edges := []
    for x in (items.filterMap (after ps)).eraseDups do
      let moved := items.filterMap fun i =>
        if after ps i == some x then some (i.1,i.2+1) else none
      let next := closure ps moved
      let pos := states.findIdx (· == next)
      if pos == states.size then states := states.push next
      edges := (x,pos+1)::edges
    rows := (⟨items,edges⟩ : Node)::rows
  return rows.reverse

-- Follow sets flow right to left; nullable productions pass the
-- lookahead through. Iterate until the finite sets stop changing.
abbrev Sets := List (String × List String)
def extendSet (s : Sets) (k : String) (xs : List String) : Sets :=
  let old := (s.lookup k).getD []
  let merged := (old ++ xs).eraseDups
  if old.length == merged.length then s else (k,merged)::s

def lookaheads (sys : Syntax) : Sets := Id.run do
  let mut first : Sets := sys.terminals.map (fun t => (t.id,[t.id]))
  let mut follow : Sets := [("",[eof.id])]
  let mut nullable : List String := []
  for _ in [:2 * sys.prods.length + 2] do
    let count := first.length + follow.length + nullable.length
    for (lhs,rhs) in sys.prods do
      let mut next := (follow.lookup lhs).getD []
      let mut heads := []
      let mut empty := true
      for x in rhs.reverse do
        follow := extendSet follow x next
        let starts := (first.lookup x).getD []
        let skip := nullable.contains x
        heads := if skip then (starts ++ heads).eraseDups else starts
        next := if skip then (starts ++ next).eraseDups else starts
        empty := empty && skip
      if empty && !nullable.contains lhs then nullable := lhs::nullable
      first := extendSet first lhs heads
    if first.length + follow.length + nullable.length == count then break
  return follow

def renderTables (sys : Syntax) (rows : List Node) : String := Id.run do
  let tokens := eof::sys.terminals
  let follows := lookaheads sys
  let mut big := row 0 (shifts tokens 1)
  let mut entries := actionEntry 0 0 "" ++ actionEntry 1 1 "RECOVER()"
  let mut index := 3
  let mut pool := []
  for (node,i) in rows.zipIdx 1 do
    let mut line := ""
    for nt in sys.variables do
      if let some dest := node.edges.lookup nt.id then line := line ++ entry nt (state dest)
    for t in tokens do
      let mut actions : List String := []
      for it in node.items do
        let (lhs,rhs) := sys.prods[it.1]?.getD ("",[])
        if rhs.length == it.2 && ((follows.lookup lhs).getD []).contains t.id then
          if lhs == "" then actions := " ACCEPT_INPUT()"::actions
          else actions := ("REDUCE(" ++ lhs ++ ", " ++ toString rhs.length ++ ", 0, 0)")::actions
      if let some dest := node.edges.lookup t.id then actions := actions ++ ["SHIFT(" ++ toString dest ++ ")"]
      if actions.isEmpty then continue
      let key := String.intercalate ", " actions
      let idx := (pool.lookup key).getD index
      if idx == index then
        entries := entries ++ actionEntry index actions.length key
        pool := (key,index)::pool
        index := index + actions.length + 1
      line := line ++ entry t (act idx)
    big := big ++ row i line
  return table "uint16_t ts_parse_table[LARGE_STATE_COUNT][SYMBOL_COUNT]" big ++
    table "uint16_t ts_small_parse_table[]" "  0,\n" ++ table "uint32_t ts_small_parse_table_map[]" "  0,\n" ++
    table "TSParseActionEntry ts_parse_actions[]" entries

def generate (c : Ctx) (spec : J) (root dir : String) (abi : Nat) : Assoc := Id.run do
  if simple spec root then return Emit.generate c spec root dir abi
  let sys := system spec root
  let rows := automaton sys.prods
  let base := analyze spec root
  let size := rows.length + 1
  let longest := sys.prods.foldl (fun n p => max n p.2.length) 1
  let g := {base with size,longest,tokens := sys.terminals,repeated := false, more := sys.variables.filter (·.id != base.root.id)}
  let version := (((c.json "tree-sitter.json").getD .null).get "metadata").string "version"
  let output := preamble g abi ++ lexer g abi ++ renderTables sys rows ++ entryPoint g abi version
  return (join dir "parser.c",output) :: Format.headers.map fun (p,s) => (join (join dir "tree_sitter") p,s)

end Ts.LR

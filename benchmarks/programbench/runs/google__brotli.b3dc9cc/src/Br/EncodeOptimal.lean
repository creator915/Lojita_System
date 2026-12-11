import LojitaCtx.Posix.Types
import Br.Types
import Br.EncodeCommand
import Br.EncodeMath
import Br.EncodeLZ
namespace Br.EncodeOptimal

open Br.Types Br.EncodeCommand Br.EncodeLZ Br.EncodeMath

private structure Model where
  lits : Array Float
  cmd : Array Float
  dist : Array Float

/-- Cumulative literal costs with a centered local frequency window. -/
private def litCosts (s : Octets) (start n : Nat) : Array Float := Id.run do
  let radius := 2000
  let mut hs := Array.replicate 256 0
  let mut sum := min radius n
  for i in [start:start+sum] do hs := hs.modify s[i]!.toNat (·+1)
  let mut out := #[0.0]
  let mut cost := 0.0
  for i in [0:n] do
    if i ≥ radius then
      hs := hs.modify s[start+i-radius]!.toNat (·-1)
      sum := sum-1
    if i+radius < n then
      hs := hs.modify s[start+i+radius]!.toNat (·+1)
      sum := sum+1
    let b := lg sum - lg hs[s[start+i]!.toNat]!
    cost := cost + (if b < 1 then 0.5*b+0.5 else b) + 0.029
    out := out.push cost
  return out

private def initialModel (src : Octets) (start n : Nat) : Model :=
  ⟨litCosts src start n, (Array.range 704).map fun i => lg (11+i),
    (Array.range 140).map fun i => lg (20+i)⟩

private def recost (h : Array Nat) : Array Float :=
  let total := h.foldl (·+·) 0
  let absent := h.foldl (fun n c => if c == 0 then n+1 else n) 0
  let bits := lg total
  let miss := lg (total+absent) + 2
  h.map fun n => if n == 0 then miss else max 1.0 (bits-lg n)

private def fitModel (src : Octets) (start n : Nat) (cmds : Array Command) (h : Cache) : Model := Id.run do
  let mut li := Array.replicate 256 0
  let mut ci := Array.replicate 704 0
  let mut di := Array.replicate 140 0
  for t in (tokens cmds start h).1 do
    ci := ci.modify t.symbol (·+1)
    for i in [t.literalStart:t.literalStart+t.insertLen] do li := li.modify src[i]!.toNat (·+1)
    if let some d := t.dist then di := di.modify (({} : Params).pack d).sym (·+1)
  let lp := recost li
  let mut cost := 0.0
  let mut base := #[0.0]
  for i in [start:start+n] do
    cost := cost + lp[src[i]!.toNat]!
    base := base.push cost
  return ⟨base,recost ci,recost di⟩

private structure Node where
  valid : Bool := false
  cost : Float := 0
  fromPos : Nat := 0
  cmd : Command := {insertLen := 0}
  cache : Cache := {}
  deriving Inhabited

private def relax (nodes : Array Node) (model : Model) (incopy : Array Field)
    (copyFields : Array Field) (pos last limit : Nat) (m : Br.EncodeLZ.Match) : Array Node := Id.run do
  let prev := nodes[last]!
  let h := prev.cache
  let ins := pos-last
  let ni := incopy[ins]!
  let base := prev.cost + (model.lits[pos]!-model.lits[last]!) + ni.width.toFloat
  let dc := if m.nominal.isSome then m.dist+15 else h.lookup m.dist
  let f := ({} : Params).pack dc
  let distCost := f.width.toFloat + model.dist[f.sym]!
  let first := if m.nominal.isSome || m.len > limit then m.len else 2
  let h' := if m.nominal.isSome || dc == 0 then h else h.push m.dist
  let mut nodes := nodes
  for len in [first:m.len+1] do
    let nc := copyFields[m.nominal.getD len]!
    let code := commandSymbol ni.sym nc.sym (dc == 0)
    let cost := base + nc.width.toFloat + model.cmd[code]! + (if code < 128 then 0.0 else distCost)
    let k := pos+len
    let old := nodes[k]!
    if !old.valid || cost < old.cost - 0.000001 then
      nodes := nodes.set! k ⟨true,cost,last,⟨ins,len,m.dist,m.nominal⟩,h'⟩
  return nodes

private def path (model : Model) (ms : Array (Array Br.EncodeLZ.Match)) (dict : DictionaryIndex)
    (src : Octets) (start n q window : Nat) (h : Cache) : Array Command := Id.run do
  let mut nodes := (Array.replicate (n+1) ({} : Node)).set! 0 {valid := true, cache := h}
  let mut queue := #[0]
  let ins := (Array.range (n+1)).map (getLength insBases insWidths)
  let copies := (Array.range (max 32 (n+1))).map (getLength copyBases copyWidths)
  let limit := if q == 10 then 150 else 325
  let mut i := 0
  for _ in [0:n] do
    if i+4 > n then break
    let node := nodes[i]!
    if node.valid && i > 0 && node.cost ≤ model.lits[i]! + 8.0 then
      let diff := node.cost-model.lits[i]!
      let mut next := #[]
      let mut inserted := false
      for j in queue do
        if !inserted && diff ≤ nodes[j]!.cost-model.lits[j]! then
          next := next.push i
          inserted := true
        next := next.push j
      if !inserted then next := next.push i
      queue := next.extract 0 8
    let mut longest := 0
    for v in ms[i]! do longest := max longest v.len
    for qi in [0:queue.size] do
      let last := queue[qi]!
      let prev := nodes[last]!
      let mut seen := #[]
      for code in [0:16] do
        let dist := cachedValue prev.cache code
        if seen.contains dist then continue
        seen := seen.push dist
        let l := matchLength src dict (start+i) (n-i) window dist
        if l ≥ 2 then
          longest := max longest l
          nodes := relax nodes model ins copies i last limit ⟨l,dist,none⟩
          if l == n-i && code == 0 then break
      if qi < 2 then
        for v in ms[i]! do nodes := relax nodes model ins copies i last limit v
    i := i + (if longest > limit then longest else 1)
  let mut stop := n
  for _ in [0:n] do
    if nodes[stop]!.valid then break
    stop := stop-1
  let mut cmds := #[]
  if stop < n then cmds := cmds.push {insertLen := n-stop}
  for _ in [0:n] do
    if stop == 0 then break
    let node := nodes[stop]!
    cmds := cmds.push node.cmd
    stop := node.fromPos
  return cmds.reverse

/-- Bounded-history shortest-path LZ parser. The 11th quality refits symbol
    prices from the first path before searching the graph a second time. -/
def plan (word : WordFinder) (dict : DictionaryIndex) (src : Octets)
    (start n q lgwin : Nat) (h : Cache) : Array Command := Id.run do
  let ms := candidateLists word dict src start n q lgwin
  let window := (1 <<< lgwin)-16
  let first := path (initialModel src start n) ms dict src start n q window h
  if q == 10 || first.size ≤ 1 then return first
  return path (fitModel src start n first h) ms dict src start n q window h

end Br.EncodeOptimal


import Ztool.Types
import Ztool.Entropy
namespace Ztool.Literals

open Ztool.Types Ztool.Entropy

structure Codeword where
  byte : UInt8
  len : Nat
  deriving Inhabited

structure Huff where
  depth : Nat := 0
  table : Array Codeword := #[]
  deriving Inhabited

-- The two FSE states alternate. At the first transition that would need
-- bits beyond the stream, both states have delivered their final symbol.
private def weightStream (src : Data) (start stop : Nat) : Result (Array Nat) := do
  let (table,pos) ← readFse src start stop 6 255
  let r ← reverseStream src pos stop
  let (first,r) ← r.take table.log
  let (second,r) ← r.take table.log
  let mut a := first
  let mut b := second
  let mut cur := r
  let mut ws := #[]
  for _ in [:254] do
    let e ← table.lookup a
    ws := ws.push e.symbol
    if e.bits > cur.left then
      let last ← table.lookup b
      return ws.push last.symbol
    let (v,r') ← cur.take e.bits
    cur := r'
    a := b
    b := e.base + v
  throw formatError

private def huffTable (ws : Array Nat) : Result Huff := do
  if ws.size == 0 || ws.size > 255 then throw formatError
  let mut sum := 0
  for w in ws do
    if w > 11 then throw formatError
    if w > 0 then sum := sum + (1 <<< (w-1))
  if sum == 0 || sum ≥ 2048 then throw formatError
  let depth := sum.log2+1
  let rest := (1 <<< depth) - sum
  if rest &&& (rest-1) != 0 then throw formatError
  let weights := ws.push (rest.log2+1)
  let mut cells := #[]
  for w in [1:depth+1] do
    for sym in [:weights.size] do
      if weights[sym]?.getD 0 == w then
        let e : Codeword := ⟨UInt8.ofNat sym, depth+1-w⟩
        for _ in [:(1 <<< (w-1))] do cells := cells.push e
    if w == 1 && (cells.size < 2 || cells.size % 2 != 0) then throw formatError
  if cells.size != 1 <<< depth then throw formatError
  return ⟨depth,cells⟩

def readTree (src : Data) (p stop : Nat) : Result (Huff × Nat) := do
  if p ≥ stop || stop > src.size then throw formatError
  let h := octet src p
  let pos := p+1
  if h < 128 then
    if pos+h > stop then throw formatError
    let ws ← weightStream src pos (pos+h)
    return (← huffTable ws, pos+h)
  let n := h-127
  let last := pos+(n+1)/2
  if last > stop then throw formatError
  let mut ws := #[]
  for i in [:n] do
    let b := octet src (pos+i/2)
    ws := ws.push (if i % 2 == 0 then b/16 else b%16)
  return (← huffTable ws, last)

private def decodeStream (t : Huff) (d : Data) (p stop n : Nat) (dst : Data) :
    Result Data := do
  let mut r ← reverseStream d p stop
  let mut out := dst
  for _ in [:n] do
    let some e := t.table[r.peek t.depth]? | throw formatError
    if e.len > r.left then throw formatError
    r := {r with left := r.left-e.len}
    out := out.push e.byte
  if r.left != 0 then throw formatError
  return out

structure LitSection where
  bytes : Data
  nextPos : Nat
  tree : Huff

def readLiterals (d : Data) (p stop maxOut : Nat) (prev : Huff) : Result LitSection := do
  if p ≥ stop || stop > d.size then throw formatError
  let b := octet d p
  let kind := b % 4
  let fmt := b / 4 % 4
  if kind < 2 then
    let hlen := if fmt % 2 == 0 then 1 else if fmt == 1 then 2 else 3
    let pos := p+hlen
    if pos > stop then throw formatError
    let n := if hlen == 1 then b/8 else getLE d p hlen / 16
    let last := pos + (if kind == 0 then n else 1)
    if n > maxOut || last > stop then throw formatError
    let bytes := if kind == 0 then d.extract pos last else Array.replicate n (d[pos]?.getD 0)
    return ⟨bytes,last,prev⟩
  let k := if fmt < 2 then 10 else if fmt == 2 then 14 else 18
  let hlen := (4+2*k)/8
  if p+hlen > stop then throw formatError
  let sizes := getLE d p hlen >>> 4
  let n := sizes % (1 <<< k)
  let start := p+hlen
  let last := start + (sizes >>> k)
  if n > maxOut || last > stop then throw formatError
  let (t,pos) ← if kind == 2 then readTree d start last else pure (prev,start)
  if t.table.isEmpty then throw formatError
  if fmt == 0 then
    return ⟨← decodeStream t d pos last n #[],last,t⟩
  if pos+6 > last then throw formatError
  let seg := (n+3)/4
  if 3*seg > n then throw formatError
  let mut cursor := pos+6
  let mut out := #[]
  for i in [:4] do
    let e := if i == 3 then last else cursor + getLE d (pos+2*i) 2
    if e > last then throw formatError
    let count := if i == 3 then n-3*seg else seg
    out ← decodeStream t d cursor e count out
    cursor := e
  return ⟨out,last,t⟩

end Ztool.Literals

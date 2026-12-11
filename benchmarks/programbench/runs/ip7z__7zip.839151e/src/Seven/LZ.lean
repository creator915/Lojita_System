import LojitaCtx.Posix.Types
import Seven.FlateBits
namespace Seven.LZ
open Seven.FlateBits

-- A Huffman symbol followed by width extra (little-endian) bits.
structure Word where
  sym : Nat
  extra : Nat := 0
  width : Nat := 0
  deriving Inhabited

inductive Token where
  | lit (x : Nat)
  | copy (len dist : Word)
  deriving Inhabited

def bucket (base extra : Array Nat) (bias v : Nat) : Word := Id.run do
  let mut i := 0
  for j in [1:base.size] do
    if v < base[j]! then break
    i := j
  return ⟨bias+i, v-base[i]!, extra[i]!⟩

structure Dict where
  head : Array Nat
  prev : Array Nat

def hash3 (a : Array UInt8) (i : Nat) : Nat :=
  (a[i]!.toNat*251 + a[i+1]!.toNat)*251 + a[i+2]!.toNat

def remember (a : Array UInt8) (d : Dict) (i : Nat) : Dict := Id.run do
  if i+2 >= a.size then return d
  let k := hash3 a i % d.head.size
  let h := d.head[k]!
  return ⟨d.head.set! k (i+1), d.prev.set! (i % d.prev.size) h⟩

-- Only follow candidates in the last 32768 bytes; stale ring links aren't
-- dereferenced. Comparing in the source permits overlapping matches.
def longest (a : Array UInt8) (d : Dict) (p depth : Nat) : Nat × Nat := Id.run do
  let lim := min 258 (a.size-p)
  if lim < 3 then return (0,0)
  let mut q := d.head[hash3 a p % d.head.size]!
  let mut best := 2
  let mut dist := 0
  for _ in [:depth] do
    if q == 0 then break
    let j := q-1
    if j >= p || p-j > 32768 then break
    if a[p+best]! == a[j+best]! then
      let mut n := 0
      for k in [:lim] do
        if a[p+k]! != a[j+k]! then break
        n := n+1
      if n > best then
        best := n
        dist := p-j
        if n == lim then break
    q := d.prev[j % d.prev.size]!
  return (best,dist)

def scan (a : Array UInt8) (depth : Nat) : Nat → Nat → Dict → Array Token → Array Token
  | 0, _, _, acc => acc
  | fuel+1, i, d, acc => Id.run do
    if i >= a.size then return acc
    let (n,dist) := longest a d i depth
    let mut dict := remember a d i
    if dist != 0 then
      let useMatch := n >= 64 || depth < 16 || (longest a dict (i+1) (depth/2)).1 <= n
      if useMatch then
        for j in [i+1:i+n] do dict := remember a dict j
        let w := Token.copy (bucket lenBase lenExtra 257 n) (bucket distBase distExtra 0 dist)
        return scan a depth fuel (i+n) dict (acc.push w)
    return scan a depth fuel (i+1) dict (acc.push (.lit a[i]!.toNat))

def tokenize (a : Array UInt8) (level : Nat) : Array Token :=
  let n := min 32768 (a.size+1)
  let depth := if level <= 1 then 8 else if level <= 3 then 24 else if level <= 6 then 64 else 192
  scan a depth a.size 0 ⟨Array.replicate n 0, Array.replicate n 0⟩ #[]

end Seven.LZ

import LojitaCtx.Posix.Types
import Seven.FlateBits
namespace Seven.Inflate
open LojitaCtx.Posix Seven.FlateBits

structure Table where
  width : Nat
  slots : Array Nat -- 0 for absent; otherwise 16 * symbol + code length

def makeTable (lens : Array Nat) (allowSingle : Bool) : Except String Table := do
  let w := lens.foldl max 0
  if w > 15 then throw "Invalid Huffman code length"
  let mut used := 0
  for n in lens do
    if n != 0 then used := used + (1 <<< (w - n))
  let count := 1 <<< w
  if used > count || (used != count && !(allowSingle && w <= 1)) then
    throw "Invalid Huffman alphabet"
  let mut slots := Array.replicate count 0
  let cs := canonical lens
  for i in [:cs.size] do
    let c := cs[i]!
    if c.len > 0 then
      for j in [:(1 <<< (w-c.len))] do
        slots := slots.set! ((j <<< c.len) + c.bits) (16*i+c.len)
  return ⟨w, slots⟩

def fixedPair : Except String (Table × Table) := do
  return (← makeTable fixedLit false, ← makeTable fixedDist false)

structure Cursor where
  bytes : Array UInt8
  bit : Nat := 0
  maxOutput : Option Nat := none
  wide : Bool := false

abbrev M := StateT Cursor (Except String)

def available (c : Cursor) (n : Nat) : Bool := c.bit+n <= c.bytes.size*8

def peek (c : Cursor) (n : Nat) : Nat := Id.run do
  let i := c.bit / 8
  let a := (c.bytes[i]?.getD 0).toNat
  let b := (c.bytes[i+1]?.getD 0).toNat
  let d := (c.bytes[i+2]?.getD 0).toNat
  return ((a ||| (b <<< 8) ||| (d <<< 16)) >>> (c.bit%8)) &&& ((1 <<< n)-1)

def readN (n : Nat) : M Nat := do
  let c ← get
  unless available c n do throw "Unexpected end of DEFLATE stream"
  set {c with bit := c.bit+n}
  return peek c n

def symbol (t : Table) : M Nat := do
  let c ← get
  let k := t.slots[peek c t.width]!
  if k == 0 then throw "Invalid Huffman symbol"
  let n := k % 16
  unless available c n do throw "Unexpected end of DEFLATE stream"
  set {c with bit := c.bit+n}
  return k / 16

def guardOutput (n : Nat) : M Unit := do
  if let some lim := (← get).maxOutput then
    if n > lim then throw "DEFLATE size exceeds entry size"

-- Fuel is derived from compressed length, not decompressed length.
def readLengths (tree : Table) (n : Nat) : Nat → Array Nat → M (Array Nat)
  | 0, acc =>
    if acc.size == n then pure acc else throw "Invalid Huffman repeat"
  | k+1, acc => do
    if acc.size == n then return acc
    let sym ← symbol tree
    if sym < 16 then return ← readLengths tree n k (acc.push sym)
    let (v, reps) ← (do
      if sym == 16 then
        if acc.isEmpty then throw "Missing previous Huffman length"
        return (acc.back!, 3 + (← readN 2))
      if sym == 17 then return (0, 3 + (← readN 3))
      return (0, 11 + (← readN 7)) : M (Nat × Nat))
    if acc.size + reps > n then throw "Huffman repeat exceeds alphabet"
    readLengths tree n k (acc ++ Array.replicate reps v)

def dynamicPair : M (Table × Table) := do
  let nl := 257 + (← readN 5)
  let nd := 1 + (← readN 5)
  let nc := 4 + (← readN 4)
  if nl > 286 then throw "Invalid literal alphabet size"
  let mut cl := Array.replicate 19 0
  for j in [:nc] do cl := cl.set! clenOrder[j]! (← readN 3)
  let ct ← liftM (makeTable cl false)
  let lens ← readLengths ct (nl+nd) (nl+nd) #[]
  if lens[256]! == 0 then throw "Missing DEFLATE end code"
  let lt ← liftM (makeTable (lens.extract 0 nl) true)
  let dt ← liftM (makeTable (lens.extract nl (nl+nd)) true)
  return (lt,dt)

def stored (out : Array UInt8) : M (Array UInt8) := do
  modify fun c => {c with bit := ((c.bit+7)/8)*8}
  let len ← readN 16
  let inv ← readN 16
  if len + inv != 65535 then throw "Invalid stored DEFLATE block length"
  let c ← get
  unless available c (8*len) do throw "Unexpected end of stored DEFLATE block"
  guardOutput (out.size+len)
  set {c with bit := c.bit+8*len}
  let start := c.bit/8
  return out ++ c.bytes.extract start (start+len)

def codes (lit dist : Table) : Nat → Array UInt8 → M (Array UInt8)
  | 0, _ => throw "Unexpected end of DEFLATE block"
  | fuel+1, out => do
    let x ← symbol lit
    if x < 256 then
      guardOutput (out.size+1)
      return ← codes lit dist fuel (out.push x.toUInt8)
    if x == 256 then return out
    if x > 285 then throw "Invalid DEFLATE length code"
    let i := x-257
    let wide := (← get).wide
    let len ← if wide && x == 285 then do pure (3 + (← readN 16))
      else do pure (lenBase[i]! + (← readN lenExtra[i]!))
    let j ← symbol dist
    if j >= (if wide then 32 else 30) then throw "Invalid DEFLATE distance code"
    let off ← if j >= 30 then do pure (32769 + (j-30)*16384 + (← readN 14))
      else do pure (distBase[j]! + (← readN distExtra[j]!))
    if off > out.size then throw "DEFLATE distance before start"
    guardOutput (out.size+len)
    let mut buf := out
    for _ in [:len] do
      let v := buf[buf.size-off]!
      buf := buf.push v
    codes lit dist fuel buf

def blocks : Nat → Array UInt8 → M (Array UInt8)
  | 0, _ => throw "Missing final DEFLATE block"
  | fuel+1, out => do
    let last ← readN 1
    let kind ← readN 2
    let buf ← (do
      if kind == 0 then return ← stored out
      if kind == 3 then throw "Reserved DEFLATE block type"
      let (lt,dt) ← if kind == 1 then liftM fixedPair else dynamicPair
      let c ← get
      codes lt dt (c.bytes.size*8 - c.bit + 1) out : M (Array UInt8))
    if last == 1 then return buf
    blocks fuel buf

def runArray (a : Array UInt8) (limit : Option Nat := none) (wide : Bool := false) : Except String (Bytes × Nat) := do
  let (buf,c) ← (blocks (a.size*8/3+1) #[]).run {bytes := a, maxOutput := limit, wide := wide}
  return (buf.toList, (c.bit+7)/8)

end Seven.Inflate

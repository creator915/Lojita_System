import LojitaCtx.Posix.Types
import Eye.Types
namespace Eye.Brotli
open Eye.Types

def bad := "parquet: File out of specification: underlying IO error: Invalid Data"

structure Bits where
  bs : ByteArray
  pos : Nat := 0

abbrev Decode := StateT Bits (Except String)

def takeBits (w : Nat) : Decode Nat := do
  if w == 0 then return 0
  let s ← get
  let p := s.pos
  if p+w > s.bs.size*8 then throw bad
  set {s with pos := p+w}
  return (le s.bs (p/8) ((p%8+w+7)/8) >>> (p%8)) % (1 <<< w)

-- A canonical tree is represented by its ranges of codes at each length.
structure Code where
  singleton : Option Nat := none
  first : Array Nat := #[]
  symbols : Array (Array Nat) := #[]

def makeCode (lengths : Array Nat) : Decode Code := do
  let maxWidth := lengths.foldl max 0
  if maxWidth > 15 then throw bad
  let mut groups := Array.replicate (maxWidth+1) (#[] : Array Nat)
  let mut count := 0
  let mut last := 0
  for w in lengths, i in [:lengths.size] do
    if w == 0 then continue
    count := count+1
    last := i
    groups := groups.modify w (·.push i)
  if count == 1 then return {singleton := some last}
  let mut first := #[0]
  let mut v := 0
  for i in [1:maxWidth+1] do
    v := 2*v
    first := first.push v
    v := v+groups[i]!.size
  if v != 1 <<< maxWidth then throw bad
  return {first, symbols := groups}

def symbol (tree : Code) : Decode Nat := do
  if let some n := tree.singleton then return n
  let mut v := 0
  for i in [1:tree.first.size] do
    v := 2*v + (← takeBits 1)
    let start := tree.first[i]!
    if v ≥ start then
      if let some x := tree.symbols[i]![v-start]? then return x
  throw bad

def tiny : Decode Nat := do
  match ← takeBits 2 with
  | 0 => return 0
  | 1 => return 4
  | 2 => return 3
  | _ =>
    if (← takeBits 1) == 0 then return 2
    if (← takeBits 1) == 0 then return 1
    return 5

def complexLengths (n skip : Nat) : Decode (Array Nat) := do
  let perm := #[1,2,3,4,0,5,17,6,16,7,8,9,10,11,12,13,14,15]
  let mut lens := Array.replicate 18 0
  let mut space := 32
  for i in [skip:18] do
    let w ← tiny
    lens := lens.set! perm[i]! w
    if w != 0 then space := space - (32 >>> w)
    if space == 0 then break
  let tree ← makeCode lens
  let mut dst := #[]
  let mut prev := 8
  let mut times := 0
  let mut last := 0
  let mut room := 32768
  for _ in [:n] do
    if room == 0 || dst.size == n then break
    let sym ← symbol tree
    let mut run := 1
    let len := if sym == 16 then prev else if sym == 17 then 0 else sym
    if sym < 16 then
      if sym != 0 then prev := sym
      times := 0
    else
      let extra := sym-14
      if last != sym then times := 0
      let total := ((times-2) <<< extra)+3+(← takeBits extra)
      run := total-times
      times := total
    last := sym
    if dst.size+run > n then throw bad
    if len != 0 then room := room - run*(32768 >>> len)
    for _ in [:run] do dst := dst.push len
  return dst

def code (n : Nat) : Decode Code := do
  let kind ← takeBits 2
  if kind != 1 then return ← makeCode (← complexLengths n kind)
  let count := (← takeBits 2)+1
  let mut ids := #[]
  for _ in [:count] do
    let i ← takeBits ((n-1).log2+1)
    if i ≥ n || ids.contains i then throw bad
    ids := ids.push i
  let mut widths := if count == 4 then #[2,2,2,2] else #[1,2,2]
  if count == 2 then widths := #[1,1]
  if count == 4 then
    if (← takeBits 1) != 0 then widths := #[1,2,3,3]
  let mut lens := Array.replicate n 0
  for i in ids, w in widths do lens := lens.set! i w
  makeCode lens

def insBits := #[0,0,0,0,0,0,1,1,2,2,3,3,4,4,5,5,6,7,8,9,10,12,14,24]
def copyBits := #[0,0,0,0,0,0,0,0,1,1,2,2,3,3,4,4,5,5,6,7,8,9,10,24]
def lengthValue (bits : Array Nat) (base idx : Nat) : Decode Nat := do
  let mut v := base
  for j in [:idx] do v := v + (1 <<< bits[j]!)
  return v + (← takeBits bits[idx]!)

def distance (recent : Array Nat) (id direct post : Nat) : Decode Nat := do
  if id < 4 then return recent[id]!
  if id < 16 then
    let d := recent[(id-4)/6]!
    let delta := ((id-4)%6)/2+1
    return if id%2 == 0 then d-delta else d+delta
  if id < 16+direct then return id-15
  let x := id-16-direct
  let high := x >>> post
  let n := 1+high/2
  let base := ((2+high%2) <<< n)-4
  return ((base + (← takeBits n)) <<< post) + x%(1 <<< post) + direct + 1

-- Single block type, with one literal context and one distance context.
def compressed (out : ByteArray) (stop : Nat) (recent : Array Nat) : Decode (ByteArray × Array Nat) := do
  if (← takeBits 3) != 0 then throw bad
  let post ← takeBits 2
  let direct := (← takeBits 4) <<< post
  let _ ← takeBits 2
  if (← takeBits 2) != 0 then throw bad
  let literals ← code 256
  let commands ← code 704
  let offsets ← code (16+direct+(48 <<< post))
  let mut data := out
  let mut hist := recent
  for _ in [:stop-out.size] do
    if data.size == stop then break
    let cmd ← symbol commands
    let k := cmd/64
    let a := #[0,0,0,0,8,8,0,16,8,16,16][k]! + cmd/8%8
    let b := #[0,8,0,8,0,8,16,0,16,8,16][k]! + cmd%8
    let ins ← lengthValue insBits 0 a
    let run ← lengthValue copyBits 2 b
    if ins+data.size > stop then throw bad
    for _ in [:ins] do data := data.push (← symbol literals).toUInt8
    if data.size == stop then break
    let id ← if cmd < 128 then pure 0 else symbol offsets
    let dist ← distance hist id direct post
    if dist == 0 || dist > data.size || run+data.size > stop then throw bad
    if id != 0 then hist := #[dist,hist[0]!,hist[1]!,hist[2]!]
    for _ in [:run] do
      let x := data[data.size-dist]?.getD 0
      data := data.push x
  return (data,hist)

def stream (expected size : Nat) : Decode ByteArray := do
  if (← takeBits 1) != 0 then
    if (← takeBits 3) == 0 then
      let _ ← takeBits 3
      pure ()
  let mut data := ByteArray.empty
  let mut hist := #[4,11,15,16]
  for _ in [:size+1] do
    let last := (← takeBits 1) == 1
    if last then
      if (← takeBits 1) == 1 then break
    let digits := 4+(← takeBits 2)
    if digits == 7 then throw bad
    let count := 1+(← takeBits (4*digits))
    if data.size+count > expected then throw bad
    let raw ← if last then pure 0 else takeBits 1
    if raw == 1 then
      let s ← get
      let p := (s.pos+7)/8
      if p+count > size then throw bad
      data := data ++ s.bs.extract p (p+count)
      set {s with pos := (p+count)*8}
    else
      let (a,b) ← compressed data (data.size+count) hist
      data := a
      hist := b
    if last then break
  if data.size != expected then throw bad
  return data

def decompress (bs : ByteArray) (expected : Nat) : Except String ByteArray :=
  ((stream expected bs.size).run {bs}).map Prod.fst

end Eye.Brotli

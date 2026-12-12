import LojitaCtx.Posix.Types
import Eye.Types
namespace Eye.Compact
open Eye.Types


def varint (bs : ByteArray) (pos : Nat) : Except String (Nat × Nat) := do
  let mut v := 0
  for i in [:10] do
    if pos+i ≥ bs.size then throw "end of file"
    let b := byte bs (pos+i)
    v := v ||| ((b % 128) <<< (7*i))
    if b < 128 then return (v,pos+i+1)
  throw "bad data"

def zig (v : Nat) : Int :=
  if v % 2 == 1 then -1 - Int.ofNat (v/2) else Int.ofNat (v/2)

-- Collection entries have explicit bool bytes; record bools live in the tag.
def readValue (bs : ByteArray) (isFooter : Bool) : Nat → Nat → Nat → Except String (Value × Nat)
  | 0, _, _ => throw "depth limit"
  | depth+1, t, p => do
    if t == 1 || t == 2 then return (.num (if t == 1 then 1 else 0),p)
    if p ≥ bs.size then throw "end of file"
    let a := byte bs p
    if t == 3 then return (.num (signed a 8),p+1)
    if t ≤ 6 then
      let (x,q) ← varint bs p
      return (.num (zig x),q)
    if t == 7 then
      if p+8 > bs.size then throw "end of file"
      return (.num (le bs p 8),p+8)
    if t == 8 then
      let (n,q) ← varint bs p
      if q+n > bs.size then throw "end of file"
      return (.bin (bs.extract q (q+n)),q+n)
    if t == 9 || t == 10 || t == 11 then
      let (n,start) ← if t == 11 then varint bs p else if a ≥ 240 then varint bs (p+1) else pure (a/16,p+1)
      if t == 11 && n == 0 then return (.seq [],start)
      let types := if t == 11 then byte bs start else a
      let mut pos := if t == 11 then start+1 else start
      let mut vals := []
      for i in [:n * (if t == 11 then 2 else 1)] do
        let kind := if t == 11 && i%2 == 0 then types/16 else types%16
        if kind > 12 then throw "bad data"
        if pos ≥ bs.size then throw "end of file"
        let (v,q) ← if kind == 1 || kind == 2 then pure (Value.num (if byte bs pos == 1 then 1 else 0),pos+1)
          else readValue bs false depth kind pos
        vals := v :: vals
        pos := q
      return (.seq vals.reverse,pos)
    if t != 12 then throw "bad data"
    let mut pos := p
    let mut id := 0
    let mut fields := []
    for _ in [p:bs.size] do
      if pos ≥ bs.size then throw "end of file"
      let tag := byte bs pos
      let kind := tag % 16
      if kind == 0 then return (.obj fields,pos+1)
      if kind > 12 then throw "bad data"
      pos := pos+1
      if tag < 16 then
        let (x,q) ← varint bs pos
        id := (zig x).toNat
        pos := q
      else id := id + tag/16
      let wire := if isFooter then #[kind,5,9,6,9,9,8,9,12,8][id]?.getD kind else kind
      let (v,q) ← readValue bs false depth wire pos
      fields := (id,v) :: fields
      pos := q
    throw "end of file"

def record (bs : ByteArray) (pos : Nat) := readValue bs false 64 12 pos

def logicalConv (v : Value) : Nat := Id.run do
  for (tag,conv) in [(1,0),(2,1),(3,3),(4,4),(5,5),(6,6),(12,19),(13,20)] do
    if !(v.get tag).absent then return conv
  for tag in [7,8] do
    let unit := (v.get tag).get 2
    if !(unit.get 1).absent then return if tag == 7 then 7 else 9
    if !(unit.get 2).absent then return if tag == 7 then 8 else 10
    if !(unit.get 3).absent then return if tag == 7 then 101 else 100
  let integer := v.get 10
  if !integer.absent then
    let width := (integer.get 1).nat
    return (if (integer.get 2).nat == 1 then 15 else 11) +
      (if width == 8 then 0 else if width == 16 then 1 else if width == 32 then 2 else 3)
  return 99

def protocol := "Parquet error: Could not parse metadata: protocol error"

def required (v : Value) (ids : List Nat) : Except String Unit :=
  if ids.any (fun i => (v.get i).absent) then throw protocol else pure ()

-- Keep schema order, depth and the maximum Dremel levels of every field.
def schema (items : List Value) : Except String (Array Field) := do
  let mut stack : List (Nat × Nat × Nat) := []
  let mut roots := 0
  let mut fields := #[]
  for s in items do
    required s [4]
    stack := stack.dropWhile (fun p => p.1 == 0)
    let depth := stack.length
    let (_,d,r) := stack.headD (0,0,0)
    if let (left,_,_) :: tail := stack then stack := (left-1,d,r) :: tail
    else roots := roots+1
    let rep := if depth == 0 then 0 else (s.get 3).nat
    let kids := (s.get 5).nat
    let md := d + (if rep > 0 then 1 else 0)
    let mr := r + (if rep == 2 then 1 else 0)
    let logical := s.get 10
    let conv := (s.get 6).nat (logicalConv logical)
    let typ := (s.get 1).nat 8
    if rep > 2 then throw s!"Parquet error: unexpected parquet repetition type: {rep}"
    if !(s.get 1).absent && typ > 7 then throw s!"Parquet error: unexpected parquet type: {typ}"
    if typ < 8 && kids == 0 && (s.get 3).absent then
      throw "Parquet error: Repetition level must be defined for a primitive type"
    if typ == 7 && (s.get 2).int (-1) < 0 then
      throw s!"Parquet error: Invalid FIXED_LEN_BYTE_ARRAY length: {(s.get 2).int (-1)} for field '{(s.get 4).str}'"
    if (s.get 6).nat > 21 then throw s!"Parquet error: unexpected parquet converted type: {conv}"
    if depth != 0 then
      fields := fields.push {
        name := (s.get 4).str, typ, rep, conv, len := (s.get 2).nat,
        scale := (s.get 7).nat ((logical.get 5).get 1).nat, maxDef := md, maxRep := mr, logical, depth, kids }
    if kids > 0 then stack := (kids,md,mr) :: stack
  if roots != 1 then throw ("Parquet error: Expected exactly one root node, but found " ++ toString roots)
  if stack.any (·.1 > 0) then throw s!"Parquet error: Index out of bound, index = {items.length}, len = {items.length}"
  return fields

def rowGroup (leaves : Nat) (rg : Value) : Except String Group := do
  required rg [1,2,3]
  if (rg.get 1).items.length != leaves then
    throw s!"Parquet error: Column count mismatch. Schema has {leaves} columns while Row Group has {(rg.get 1).items.length}"
  let mut cols := #[]
  let mut size := 0
  for c in (rg.get 1).items do
    required c [2]
    let m := c.get 3
    if m.absent then throw protocol
    required m [1,2,3,4,5,6,7,9]
    if (m.get 1).nat > 7 then throw s!"Parquet error: unexpected parquet type: {(m.get 1).nat}"
    if (m.get 4).nat > 7 then throw s!"Parquet error: unexpected parquet compression codec: {(m.get 4).nat}"
    for e in (m.get 2).items do
      if e.nat == 1 || e.nat > 9 then throw s!"Parquet error: unexpected parquet encoding: {e.nat}"
    let sz := (m.get 7).nat
    size := size + sz
    cols := cols.push {
        codec := (m.get 4).nat, encodings := (m.get 2).items.map (fun x => x.nat),
        offset := (m.get 11).nat (m.get 9).nat, count := (m.get 5).nat, raw := (m.get 6).nat, size := sz, stats := m.get 12, description := m, fileOffset := (c.get 2).nat }
  return { count := (rg.get 3).nat, raw := (rg.get 2).nat, size, cols }

def small (size need : Nat) :=
  s!"EOF: Parquet file too small. Size is {size} but need {need}"

def footer (bs : ByteArray) : Except String (Table × Value) := do
  let size := bs.size
  if size < 8 then throw (small size 8)
  let magic := bs.extract (size-4) size
  if magic != "PARE".toUTF8 && magic != "PAR1".toUTF8 then throw "Parquet error: Invalid Parquet file. Corrupt footer"
  let len := le bs (size-8) 4
  if size < len+8 then throw (small size (len+8))
  if magic == "PARE".toUTF8 then throw "Parquet error: Parquet file has an encrypted footer but the encryption feature is disabled"
  let (v,_) ← (readValue (bs.extract (size-8-len) (size-8)) true 64 12 0).mapError ("Parquet error: Could not parse metadata: " ++ ·)
  required v [1,2,3,4]
  let fields ← schema (v.get 2).items
  let groups ← (v.get 4).items.mapM (rowGroup (fields.filter (·.typ != 8)).size)
  if (v.get 3).int < 0 then
    throw "parquet: File out of specification: Number must be zero or positive: out of range integral type conversion attempted: 'parquet scan': 'slice': 'sink'"
  let arrow := ((v.get 5).items.find? (fun kv => (kv.get 1).str == "ARROW:schema")).getD .none
  return ({ version := (v.get 1).nat, creator := (v.get 6).str "—", count := (v.get 3).nat, fields, groups := groups.toArray },arrow.get 2)

end Eye.Compact

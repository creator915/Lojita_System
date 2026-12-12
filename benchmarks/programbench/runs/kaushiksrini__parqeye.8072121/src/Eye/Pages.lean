import LojitaCtx.Posix.Types
import Eye.Types
import Eye.Compact
namespace Eye.Pages
open Eye.Types Eye.Compact

abbrev Inflate := Nat → ByteArray → Nat → Except String ByteArray
abbrev Display := Nat → Nat → Nat → ByteArray → String

def invalid := "parquet: File out of specification: Invalid thrift: protocol error"
def truncated := "parquet: File out of specification: Invalid thrift: end of file"

def getBits (bs : ByteArray) (off width : Nat) : Nat :=
  (le bs (off/8) ((off%8 + width + 7)/8) >>> (off%8)) % (1 <<< width)

-- Hybrid RLE / packed runs, also used by definition and repetition levels.
def hybrid (bs : ByteArray) (start count width : Nat) : Except String (Array Nat) := do
  if width > 64 || count > 4000000 then throw invalid
  if width == 0 then return Array.replicate count 0
  let mut pos := start
  let mut dst := #[]
  for _ in [:count] do
    if dst.size ≥ count then break
    let (h,p) ← varint bs pos
    if h < 2 then throw invalid
    if h % 2 == 0 then
      let n := (width+7)/8
      let x := le bs p n
      pos := p+n
      for _ in [:min (count-dst.size) (h/2)] do dst := dst.push x
    else
      pos := p + h/2 * width
      for i in [:min (count-dst.size) (h/2*8)] do dst := dst.push (getBits bs (8*p+i*width) width)
    if pos > bs.size then throw truncated
  return dst

def levels (bs : ByteArray) (pos count maximum : Nat) (len : Option Nat) : Except String (Array Nat × Nat) := do
  if maximum == 0 then return (#[],pos+len.getD 0)
  let n := len.getD (le bs pos 4)
  let p := if len.isSome then pos else pos+4
  if p+n > bs.size then throw truncated
  return (← hybrid bs p count (maximum.log2+1),p+n)

def delta (bs : ByteArray) : Except String (Array Int × Nat) := do
  let (block,p) ← varint bs 0
  let (minis,p) ← varint bs p
  let (count,p) ← varint bs p
  let (first,p) ← varint bs p
  if count > 4000000 || minis == 0 || block == 0 || block % (minis*8) != 0 then throw invalid
  let unit := block / minis
  let mut x := zig first
  let mut dst := if count == 0 then #[] else #[x]
  let mut pos := p
  for _ in [:(count+block-1)/block] do
    if dst.size ≥ count then break
    let (m,start) ← varint bs pos
    pos := start + minis
    if pos > bs.size then throw truncated
    for j in [:minis] do
      if dst.size ≥ count then break
      let w := byte bs (start+j)
      if w > 64 then throw invalid
      for k in [:min unit (count-dst.size)] do
        x := x + zig m + Int.ofNat (getBits bs (pos*8+k*w) w)
        dst := dst.push x
      pos := pos + unit*w/8
  return (dst,pos)

def lengths (bs : ByteArray) : Except String (Array ByteArray) := do
  let (sizes,p) ← delta bs
  let mut pos := p
  let mut dst := #[]
  for len in sizes do
    if len < 0 || pos+len.toNat > bs.size then throw invalid
    dst := dst.push (bs.extract pos (pos+len.toNat))
    pos := pos+len.toNat
  return dst

def fixedSize (f : Field) : Nat := #[0,4,8,12,4,8,0,f.len][f.typ]?.getD 0

def rawValues (f : Field) (bs : ByteArray) (count enc : Nat) : Except String (Array ByteArray) := do
  if count == 0 then return #[]
  let k := fixedSize f
  if enc == 3 && f.typ == 0 then
    let ns ← hybrid bs 4 count 1
    return ns.map fun x => ByteArray.mk #[x.toUInt8]
  if enc == 6 then return ← lengths bs
  if enc == 7 then
    let (lens,p) ← delta bs
    let suffixes ← lengths (bs.extract p bs.size)
    let mut prev := ByteArray.empty
    let mut dst := #[]
    for n in lens, s in suffixes do
      prev := prev.extract 0 n.toNat ++ s
      dst := dst.push prev
    return dst
  if enc == 5 then
    if k > 8 then throw invalid
    let (nums,_) ← delta bs
    return nums.map fun n => ByteArray.mk <| (Array.range k).map fun j => (n / (256^j) % 256).toNat.toUInt8
  if enc != 0 && enc != 9 then throw invalid
  if k*count > bs.size then throw truncated
  let mut dst := #[]
  let mut pos := 0
  for i in [:count] do
    if f.typ == 0 then
      dst := dst.push (ByteArray.mk #[(getBits bs i 1).toUInt8])
    else if enc == 9 then
      dst := dst.push (ByteArray.mk ((Array.range k).map fun j => (byte bs (j*count+i)).toUInt8))
    else
      let len := if f.typ == 6 then le bs pos 4 else k
      if f.typ == 6 then pos := pos+4
      if pos+len > bs.size then throw truncated
      dst := dst.push (bs.extract pos (pos+len))
      pos := pos+len
  return dst

def rendered (showVal : Display) (f : Field) (bs : ByteArray) (count enc : Nat) (dict : Array String) :
    Except String (Array String) := do
  if enc == 2 || enc == 8 then
    let ids ← hybrid bs 1 count (byte bs 0)
    return ids.map fun i => dict[i]?.getD "null"
  let raws ← rawValues f bs count enc
  let utc := ((f.logical.get 8).get 1).nat == 1
  return raws.map fun raw =>
    let s := showVal f.typ f.conv (min f.scale 1024) raw
    if utc then s ++ " UTC" else s

structure Entry where
  defn : Nat
  rep : Nat
  val : String
  deriving Inhabited

def column (unpack : Inflate) (showVal : Display) (file : ByteArray) (f : Field) (c : Chunk) :
    Except String (Array Entry) := do
  let bs := file.extract c.offset (c.offset+c.size)
  let mut pos := 0
  let mut dict := #[]
  let mut out := #[]
  for _ in [:bs.size] do
    if out.size ≥ c.count || pos ≥ bs.size then break
    let (h,p) ← (record bs pos).mapError ("parquet: File out of specification: Invalid thrift: " ++ ·)
    if (h.get 1).absent || (h.get 2).absent || (h.get 3).absent then throw invalid
    let kind := (h.get 1).nat
    let rawSize := (h.get 2).nat
    let size := (h.get 3).nat
    if p+size > bs.size || rawSize > 268435456 then throw truncated
    pos := p+size
    if kind == 1 then continue
    let v2 := kind == 3
    let info := h.get (if v2 then 8 else if kind == 2 then 7 else 5)
    let n := (info.get 1).nat
    if n > 4000000 || info.absent then throw invalid
    let rlen := (info.get 6).nat
    let dlen := (info.get 5).nat
    let skip := if v2 then rlen+dlen else 0
    if skip > size then throw invalid
    let encoded := bs.extract (p+skip) pos
    let plain ← if v2 && (info.get 7).nat 1 == 0 then pure encoded else unpack c.codec encoded (rawSize-skip)
    if kind == 2 then
      dict ← rendered showVal f plain n 0 #[]
      continue
    let src := if v2 then bs.extract p (p+skip) else plain
    let (reps,q) ← levels src 0 n f.maxRep (if v2 then some rlen else none)
    let (defs,q) ← levels src q n f.maxDef (if v2 then some dlen else none)
    let actual := if f.maxDef == 0 then n else (defs.filter (· == f.maxDef)).size
    let data := if v2 then plain else plain.extract q plain.size
    let vals ← rendered showVal f data actual (info.get (if v2 then 4 else 2)).nat dict
    let mut j := 0
    for i in [:n] do
      let d := defs[i]?.getD 0
      let val := if d < f.maxDef then "null" else vals[j]?.getD "null"
      if d == f.maxDef then j := j+1
      out := out.push { defn := d, rep := reps[i]?.getD 0, val }
  return out

def listStr (values : Array String) : String :=
  if values.size > 3 then "[" ++ values[0]! ++ ", " ++ values[1]! ++ ", … " ++ values[values.size-1]! ++ "]"
  else "[" ++ String.intercalate ", " values.toList ++ "]"

def collapse (f : Field) (entries : Array Entry) : Array Entry := Id.run do
  if f.rep != 2 then return entries
  let mut dst := #[]
  let mut prev : Entry := default
  let mut vals := #[]
  for i in [:entries.size] do
    let e := entries[i]!
    if e.rep < f.maxRep then
      if i > 0 then dst := dst.push { prev with val := listStr vals }
      prev := e
      vals := #[]
    if e.defn ≥ f.maxDef then vals := vals.push e.val
  if entries.size > 0 then dst := dst.push { prev with val := listStr vals }
  return dst

def combine (f : Field) (kids : List (Array Entry)) : Array Entry := Id.run do
  let a := kids.headD #[]
  let mut dst := #[]
  for i in [:a.size] do
    let e := a[i]!
    let s := if e.defn < f.maxDef then "null" else if f.conv == 3 || f.conv == 1 ||
      (f.name == "list" && f.rep == 2 && kids.length == 1) then e.val else
        "{" ++ String.intercalate "," (kids.map fun k => (k[i]?.getD default).val) ++ "}"
    dst := dst.push { e with val := s }
  return dst

def read (unpack : Inflate) (showVal : Display) (bs : ByteArray) (table : Table) : Except String Table := do
  let mut data := Array.replicate (table.fields.filter (·.depth == 1)).size (#[] : Array String)
  for g in table.groups do
    let mut idx := g.cols.size
    let mut stack : List (Array Entry) := []
    for f in table.fields.reverse do
      if f.typ == 8 then
        let part := combine f (stack.take f.kids)
        stack := collapse f part :: stack.drop f.kids
      else
        if idx == 0 then throw invalid
        idx := idx-1
        let entries ← column unpack showVal bs f g.cols[idx]!
        stack := collapse f entries :: stack
    for col in stack, i in [:data.size] do
      let mut a := data[i]!
      data := data.set! i #[]
      for e in col do a := a.push e.val
      data := data.set! i a
  return { table with data }

end Eye.Pages

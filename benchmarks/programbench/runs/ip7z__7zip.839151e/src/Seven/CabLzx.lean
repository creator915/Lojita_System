import Seven.CabMeta
import Seven.CabBlocks
import Seven.CabLzxCodes
namespace Seven.CabLzx
open Seven.CabMeta Seven.CabBlocks Seven.CabLzxCodes

structure Repeats where
  a : Nat := 1
  b : Nat := 1
  c : Nat := 1

structure Stream where
  window : Nat
  pages : Array (Array UInt8)
  total : Nat := 0
  intel : Nat := 0
  kind : Nat := 0
  remain : Nat := 0
  rawOdd : Bool := false
  pendingPad : Bool := false
  regs : Repeats := {}
  mainLens : Array Nat
  lenLens : Array Nat := Array.replicate 249 0
  main : Tree := {}
  length : Tree := {}
  aligned : Tree := {}

def init (logWindow : Nat) : Except String Stream := do
  if logWindow < 15 || logWindow > 21 then throw unsupported
  let slots := if logWindow == 21 then 50 else if logWindow == 20 then 42 else 2*logWindow
  let w := 1 <<< logWindow
  return {
    window := w
    pages := Array.replicate (w/32768+1) #[]
    mainLens := Array.replicate (256 + 8*slots) 0 }

private def padByte : Read Unit := do
  let c ← get
  if c.used != 0 || c.p ≥ c.a.size || byteAt c.a c.p != 0 then throw dataError
  set {c with p := c.p+1}

private def beginBlock (s : Stream) : Read Stream := do
  if s.pendingPad then padByte
  let kind ← bits 3
  let n ← field 24
  if n == 0 then throw dataError
  if kind == 3 then
    -- This transition always consumes padding, even on a word boundary.
    let pad ← bits (16 - (← get).used)
    if pad != 0 then throw dataError
    let c ← get
    if c.p + 12 > c.a.size then throw dataError
    let regs := ⟨u32 c.a c.p, u32 c.a (c.p+4), u32 c.a (c.p+8)⟩
    set {c with p := c.p+12}
    return {s with kind, remain := n, regs := regs, rawOdd := n%2 == 1, pendingPad := false}
  if kind != 1 && kind != 2 then throw dataError
  let aligned ← if kind == 2 then directTree 8 3 else pure {}
  let lits ← lengthSegment s.mainLens 0 256
  let mainLens ← lengthSegment lits 256 lits.size
  let main ← makeTree mainLens
  let lenLens ← lengthSegment s.lenLens 0 s.lenLens.size
  let length ← makeTree lenLens
  return {s with kind, remain := n, aligned, main, length, mainLens, lenLens, pendingPad := false}

private def positionBase (slot : Nat) : Nat :=
  if slot ≥ 36 then 262144 + (slot-36)*131072
  else (2 + slot%2) <<< (slot/2-1)

private def distance (s : Stream) (slot : Nat) : Read Repeats := do
  let r := s.regs
  match slot with
  | 0 => return r
  | 1 => return ⟨r.b, r.a, r.c⟩
  | 2 => return ⟨r.c, r.b, r.a⟩
  | _ =>
    let extra := min 17 (slot/2-1)
    let low ← if s.kind == 2 && extra ≥ 3 then do
      let hi ← field (extra-3)
      let lo ← symbol s.aligned
      pure (hi <<< 3 ||| lo)
    else field extra
    return ⟨positionBase slot + low - 2, r.a, r.b⟩

-- The dictionary stores pre-translation bytes in 32-KiB pages. One
-- spare slot handles a partial page at either end of the live window.
private def remember (pages : Array (Array UInt8)) (pos : Nat) (raw : Array UInt8) :
    Array (Array UInt8) := Id.run do
  let idx := (pos / 32768) % pages.size
  let used := pos % 32768
  let n := min (32768-used) raw.size
  let head := if n == raw.size then raw else raw.extract 0 n
  let page := if used == 0 then head else pages[idx]! ++ head
  let pages := pages.set! idx page
  if n == raw.size then return pages
  return pages.set! ((idx+1)%pages.size) (raw.extract n raw.size)

private def copyMatch (s : Stream) (frame : Array UInt8) (dist len : Nat) :
    Except String (Array UInt8) := do
  if dist == 0 || dist > s.window || dist > s.total + frame.size then throw dataError
  let mut out := frame
  for _ in [0:len] do
    let pos := s.total + out.size - dist
    if pos < s.total then
      let some page := s.pages[(pos/32768)%s.pages.size]? | throw dataError
      let some b := page[pos%32768]? | throw dataError
      out := out.push b
    else
      let some b := out[pos - s.total]? | throw dataError
      out := out.push b
  return out

private def rawPart (s : Stream) (out : Array UInt8) (room : Nat) :
    Read (Array UInt8 × Stream) := do
  let c ← get
  let n := min s.remain room
  if c.used != 0 || c.p+n > c.a.size then throw dataError
  let part := c.a.extract c.p (c.p+n)
  set {c with p := c.p+n}
  let oddEnd := n == s.remain && s.rawOdd
  if oddEnd && c.p+n < c.a.size then padByte
  return (out ++ part, {s with remain := s.remain-n, pendingPad := oddEnd && c.p+n == c.a.size})

private def token (s : Stream) (out : Array UInt8) (room : Nat) :
    Read (Array UInt8 × Stream) := do
  let x ← symbol s.main
  if x < 256 then return (out.push x.toUInt8, {s with remain := s.remain-1})
  let primary := (x-256)%8
  let n ← if primary == 7 then pure (9 + (← symbol s.length)) else pure (2+primary)
  if n > room || n > s.remain then throw dataError
  let regs ← distance s ((x-256)/8)
  let bytes ← copyMatch s out regs.a n
  return (bytes, {s with remain := s.remain-n, regs := regs})

private def unfilter (raw : Array UInt8) (base size : Nat) : Array UInt8 := Id.run do
  if base ≥ 0x40000000 || size == 0 then return raw
  let mut a := raw
  let mut next := 0
  for i in [0:raw.size-10] do
    if i ≥ next && byteAt a i == 0xe8 then
      next := i+5
      let v := u32 a (i+1)
      let cur := base+i
      let rel := if v < 0x80000000 then
          (if v < size then 0x100000000 + v - cur else v)
        else if v+cur ≥ 0x100000000 then v+size else v
      for k in [0:4] do a := a.set! (i+1+k) (rel >>> (8*k)).toUInt8
  return a

private def decodeFrame (s : Stream) (count : Nat) : Read (Array UInt8 × Stream) := do
  if count == 0 || count > 32768 then throw dataError
  let mut st := s
  if st.total == 0 then
    if (← bits 1) != 0 then st := {st with intel := ← field 32}
  let mut out := #[]
  for _ in [0:count] do
    if out.size == count then break
    if st.remain == 0 then st ← beginBlock st
    let room := count-out.size
    let (o,t) ← if st.kind == 3 then rawPart st out room else token st out room
    out := o
    st := t
  if out.size != count then throw dataError
  let c ← get
  if c.used != 0 then
    if (← bits (16-c.used)) != 0 then throw dataError
  let endPos ← get
  if endPos.p != endPos.a.size then
    -- A frame ending inside a literal byte stream can carry alignment.
    if st.kind != 3 || endPos.p+1 != endPos.a.size then throw dataError
    padByte
  let pages := remember st.pages st.total out
  return (unfilter out st.total st.intel, {st with pages, total := st.total+count})

def frame (s : Stream) (chunk : Chunk) : Except String (Array UInt8 × Stream) := do
  let (result, _) ← (decodeFrame s chunk.unpack).run ⟨chunk.data, 0, 0⟩
  return result

end Seven.CabLzx

import Jp.Types
namespace Jp.Entropy
open Jp.Types

structure Huff where
  lengths : Array Nat := Array.replicate 16 0
  values : Array Nat := #[]
  deriving Inhabited

structure Selector where
  plane : Nat
  dc : Huff := {}
  ac : Huff := {}
  deriving Inhabited

-- Short codes are replicated over all suffixes. Long codes use the
-- half-open canonical range for their length and an index into values.
private structure RangeInfo where
  first : Nat
  limit : Nat
  baseIdx : Nat
  deriving Inhabited

private structure Table where
  fast : Array Nat
  ranges : Array RangeInfo
  vals : Array Nat
  deriving Inhabited

private def compileTable (h : Huff) : Table := Id.run do
  let mut fast := Array.replicate 256 0
  let mut ranges := #[]
  let mut first := 0
  let mut idx := 0
  for w in [1:17] do
    let count := h.lengths[w-1]?.getD 0
    let limit := first + count
    if limit > 1 <<< w || idx + count > 256 || idx + count > h.values.size then
      return ⟨#[], #[], #[]⟩
    ranges := ranges.push (RangeInfo.mk first limit idx)
    if w ≤ 8 then
      let span := 1 <<< (8 - w)
      for i in [:count] do
        let val := h.values[idx+i]!
        if val > 255 then return ⟨#[], #[], #[]⟩
        let start := (first+i) * span
        let entry := (val <<< 4) + w
        for j in [start:start+span] do
          fast := fast.set! j entry
    first := limit * 2
    idx := idx + count
  if idx == 0 then return ⟨#[], #[], #[]⟩
  return ⟨fast, ranges, h.values⟩

private structure Reader where
  data : ByteArray
  pos : Nat
  acc : Nat := 0
  bits : Nat := 0
  predDC : Int := 0
  eob : Nat := 0
  padded : Bool := false
  error : String := ""

private def premature := "Corrupt JPEG data: premature end of data segment\n"
private def badCode := "Corrupt JPEG data: bad Huffman code\n"

-- Never consume a marker during lookahead. The low bits of acc are
-- live; a refill needs at most 23 bits (15 left plus the new byte).
@[inline] private def fillByte (s : Reader) : Reader :=
  if h : s.pos < s.data.size then
    let b := s.data[s.pos].toNat
    let next := s.pos + 1
    if b == 255 && !(next < s.data.size && s.data[next]! == 0) then s
    else { s with
      pos := if b == 255 then next+1 else next
      bits := s.bits + 8
      acc := ((s.acc <<< 8) &&& 0xffffff) + b }
  else s

@[inline] private def fill (s : Reader) (need : Nat) : Reader :=
  if s.bits ≥ need then s else
    let t := fillByte s
    if t.bits ≥ need then t else fillByte t

private abbrev Decode := StateM Reader

@[inline] private def failCode : Decode Unit :=
  modify fun s => if s.error.isEmpty then { s with error := badCode } else s

@[inline] private def readBits (n : Nat) : Decode Nat := fun s =>
  let t := fill s n
  if t.bits < n then
    let left := t.acc &&& ((1 <<< t.bits) - 1)
    (left <<< (n - t.bits), { t with bits := 0, padded := true })
  else
    let left := t.bits - n
    ((t.acc >>> left) &&& ((1 <<< n) - 1), { t with bits := left })

private def longCode (t : Table) (word : Nat) : Nat × Nat := Id.run do
  for w in [9:17] do
    let r := t.ranges[w-1]!
    let code := word >>> (16-w)
    if r.first ≤ code && code < r.limit then
      return (t.vals[r.baseIdx + (code - r.first)]!, w)
  return (0, 0)

private def symbol (t : Table) : Decode Nat := fun s =>
  let b := fill s 16
  let word := if b.bits ≥ 16 then (b.acc >>> (b.bits - 16)) &&& 65535
              else (b.acc <<< (16 - b.bits)) &&& 65535
  if t.fast.isEmpty then (0, { b with error := badCode })
  else
    let entry := t.fast[word >>> 8]!
    let (val, w) := if entry == 0 then longCode t word else (entry >>> 4, entry &&& 15)
    if w > b.bits then (val, { b with bits := 0, padded := true })
    else if w == 0 && b.bits < 16 then (0, { b with error := premature })
    else if w == 0 || val > 255 then (0, { b with error := badCode })
    else (val, { b with bits := b.bits - w })

@[inline] private def receive (n : Nat) : Decode Int := do
  if n == 0 then return 0
  let x ← readBits n
  if x < 1 <<< (n-1) then return (x : Int) + 1 - Int.ofNat (1 <<< n)
  return Int.ofNat x

private structure Scan where
  ss : Nat
  se : Nat
  refine : Bool
  step : Int

private structure Component where
  plane : Nat
  dc : Table
  ac : Table
  deriving Inhabited

-- EOBRUN counts the current block too, until it has been processed.
private def startRun (r : Nat) : Decode Unit := do
  let low ← readBits r
  modify fun s => { s with eob := (1 <<< r) + low }

private def finishRunBlock : Decode Unit :=
  modify fun s => { s with eob := s.eob - 1 }

-- Sequential AC and progressive initial AC share the (run,size)
-- alphabet; only progressive scans allow a multi-block end-of-band.
private def initialAC (scan : Scan) (ac : Table) (base : Nat)
    (coeff : Array Int) : Decode (Array Int) := do
  if (← get).eob > 0 then
    finishRunBlock
    return coeff
  let mut out := coeff
  let mut k := max 1 scan.ss
  for _ in [k:scan.se+1] do
    if k > scan.se then break
    let rs ← symbol ac
    if !(← get).error.isEmpty then break
    let run := rs >>> 4
    let n := rs &&& 15
    if n == 0 then
      if run == 15 then
        k := k + 16
        if k > scan.se + 1 then failCode
      else
        if run != 0 then
          if scan.ss == 0 then failCode
          else
            startRun run
            finishRunBlock
        break
    else
      k := k + run
      if k > scan.se then
        failCode
        break
      let v ← receive n
      if !(← get).error.isEmpty then break
      out := out.set! (base + zigzag[k]!) (v * scan.step)
      k := k + 1
  return out

-- In refinement a run counts *zero* positions only. Nonzeros always
-- take correction bits, even while skipping a ZRL or an EOB run.
private def refineAC (scan : Scan) (ac : Table) (base : Nat)
    (coeff : Array Int) : Decode (Array Int) := do
  let mut out := coeff
  let mut zeros := 0
  let mut insert : Int := 0
  for k in [scan.ss:scan.se+1] do
    if zeros == 0 && (← get).eob == 0 then
      let rs ← symbol ac
      if !(← get).error.isEmpty then break
      let run := rs >>> 4
      let n := rs &&& 15
      if n == 1 then
        insert := if (← readBits 1) == 1 then scan.step else -scan.step
        zeros := run + 1
      else if n != 0 then
        failCode
        break
      else if run == 15 then
        insert := 0
        zeros := 16
      else
        startRun run
    if !(← get).error.isEmpty then break
    let idx := base + zigzag[k]!
    let old := out[idx]!
    if old != 0 then
      let b ← readBits 1
      if !(← get).error.isEmpty then break
      if b == 1 && (old.natAbs &&& scan.step.natAbs) == 0 then
        out := out.set! idx (if old > 0 then old + scan.step else old - scan.step)
    else if zeros > 0 then
      zeros := zeros - 1
      if zeros == 0 && insert != 0 then out := out.set! idx insert
  if zeros != 0 then failCode
  if (← get).eob > 0 then finishRunBlock
  return out

private def block (scan : Scan) (c : Component) (base : Nat)
    (coeff : Array Int) : Decode (Array Int) := do
  if base + 64 > coeff.size then
    failCode
    return coeff
  let mut out := coeff
  if scan.ss == 0 then
    if scan.refine then
      -- DC refinement sets a low two's-complement bit, unlike AC.
      let bit ← readBits 1
      if bit == 1 then out := out.set! base (out[base]! + scan.step)
    else
      let n ← symbol c.dc
      if n > 15 then failCode
      if !(← get).error.isEmpty then return out
      let diff ← receive n
      if !(← get).error.isEmpty then return out
      let dc := (← get).predDC + diff
      modify fun s => { s with predDC := dc }
      out := out.set! base (dc * scan.step)
  if scan.se == 0 then return out
  if scan.refine then refineAC scan c.ac base out
  else initialAC scan c.ac base out

-- Destructure the plane and remove it from its owner before modifying
-- any coefficients, so the flat buffer can be reused in place.
private def componentMCU (scan : Scan) (c : Component) (multi : Bool)
    (x y : Nat) (p : Plane) : Decode Plane := do
  let ⟨h, v, id, qt, stride, coeff⟩ := p
  let mut a := coeff
  if !multi || (h == 1 && v == 1) then
    a ← block scan c (64 * (y * stride + x)) a
  else
    for j in [:v] do
      for i in [:h] do
        if !(← get).error.isEmpty then break
        a ← block scan c (64 * ((y*v + j) * stride + x*h + i)) a
  return ⟨h, v, id, qt, stride, a⟩

private def isRestart (code : Nat) : Bool := 208 ≤ code && code ≤ 215

-- Return the FF immediately before a nonzero marker code. Ignore
-- stuffed bytes and fill; when leaving the scan, pass over stray RSTs.
private def marker (data : ByteArray) (start : Nat) (ending : Bool) : Nat := Id.run do
  let mut ff := false
  for i in [start:data.size] do
    let code := data[i]!.toNat
    if ff && code != 0 && code != 255 && !(ending && isRestart code) then
      return i - 1
    ff := code == 255
  return data.size

private def valid (planes : Array Plane) (sel : Array Selector)
    (ss se ah al : Nat) : Bool := Id.run do
  if sel.isEmpty || ss > se || se > 63 || al > 13 then return false
  if ah != 0 && ah != al + 1 then return false
  if ss == 0 && se != 0 && (se != 63 || ah != 0 || al != 0) then return false
  if ss != 0 && sel.size != 1 then return false
  for c in sel do
    if c.plane ≥ planes.size then return false
    let p := planes[c.plane]!
    if p.stride == 0 || p.h == 0 || p.v == 0 || p.h > 4 || p.v > 4 then return false
  return true

private def tables (sel : Array Selector) (scan : Scan) : Array Component :=
  sel.map fun c =>
    let dc := if scan.ss == 0 && !scan.refine then compileTable c.dc else default
    let ac := if scan.se != 0 then compileTable c.ac else default
    ⟨c.plane, dc, ac⟩

-- A restart segment starts with fresh predictors, a byte-aligned
-- reservoir, and no EOB run. A damaged segment need not spoil the next.
private def segment (data : ByteArray) (pos : Nat) (planes : Array Plane)
    (cs : Array Component) (scan : Scan) (cols first stop : Nat) :
    Array Plane × Reader := Id.run do
  let mut rd : Reader := { data, pos }
  let mut dc := Array.replicate cs.size (0 : Int)
  let mut result := planes
  for m in [first:stop] do
    let x := m % cols
    let y := m / cols
    for i in [:cs.size] do
      let c := cs[i]!
      let (p, rest) := result.swapAt! c.plane (default : Plane)
      let (p', rd') := componentMCU scan c (cs.size != 1) x y p { rd with predDC := dc[i]! }
      result := rest.set! c.plane p'
      rd := rd'
      if !rd.error.isEmpty then return (result, rd)
      dc := dc.set! i rd.predDC
    -- A truncated scan is zero extended to the end of the current MCU;
    -- later, untransmitted blocks keep their initial neutral coefficients.
    if rd.padded then return (result, { rd with error := premature })
  return (result, rd)

-- Coefficients for bands not yet transmitted start at zero; subsequent
-- scans keep earlier bands. The returned offset points to the marker's
-- FF, or to data.size when the entropy stream has no terminating marker.
def decodeScan (data : ByteArray) (start : Nat) (planes : Array Plane)
    (sel : Array Selector) (cols rows interval ss se ah al : Nat) :
    Array Plane × Nat × String := Id.run do
  if !valid planes sel ss se ah al then
    return (planes, marker data start true, "Invalid JPEG scan parameters\n")
  let scan : Scan := ⟨ss, se, ah != 0, Int.ofNat (1 <<< al)⟩
  let cs := tables sel scan
  let total := cols * rows
  let span := if interval == 0 then max 1 total else interval
  let mut result := planes
  let mut pos := start
  let mut warnings := ""
  for part in [:(total + span - 1) / span] do
    let first := part * span
    let stop := min total (first + span)
    let (updated, rd) := segment data pos result cs scan cols first stop
    result := updated
    warnings := warnings ++ rd.error
    pos := rd.pos
    if stop < total then
      let off := marker data pos false
      if off == data.size then return (result, off, warnings ++ "Premature end of JPEG file\n")
      let code := data[off+1]!.toNat
      if !isRestart code then
        if rd.error.isEmpty then warnings := warnings ++ premature
        return (result, off, warnings)
      if code != 208 + part % 8 then
        warnings := warnings ++ "Corrupt JPEG data: unexpected restart marker\n"
      pos := off + 2
  let off := marker data pos true
  if off == data.size then warnings := warnings ++ "Premature end of JPEG file\n"
  return (result, off, warnings)

end Jp.Entropy

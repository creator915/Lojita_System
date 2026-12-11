import LojitaCtx.Posix.Types
namespace Pig.Inflate

structure Result where
  out : ByteArray
  next : Nat
  error : Option String := none
  deriving Inhabited

private structure Fault where
  next : Nat
  msg : String

private def endByte (bit : Nat) : Nat := (bit + 7) >>> 3

private def incomplete (d : ByteArray) : Fault :=
  ⟨d.size, "incomplete deflate data"⟩

private def invalid (bit : Nat) (reason : String) : Fault :=
  ⟨endByte bit, "invalid deflate data (" ++ reason ++ ")"⟩

private def Fault.result (f : Fault) (out : ByteArray) : Result :=
  ⟨out, f.next, some f.msg⟩

private def byte0 (d : ByteArray) (i : Nat) : Nat :=
  if h : i < d.size then d[i].toNat else 0

-- LSB-first, at most 16 bits. Lookahead past EOF is zero-padded;
-- the caller separately checks the number of bits actually consumed.
private def peek (d : ByteArray) (bit width : Nat) : Nat :=
  let i := bit >>> 3
  let lo := bit &&& 7
  let upto := lo + width
  let word := byte0 d i
  let word := if upto > 8 then word ||| (byte0 d (i+1) <<< 8) else word
  let word := if upto > 16 then word ||| (byte0 d (i+2) <<< 16) else word
  (word >>> lo) &&& ((1 <<< width) - 1)

private def bits (d : ByteArray) (bit width : Nat) : Except Fault Nat :=
  if bit + width ≤ d.size * 8 then .ok (peek d bit width)
  else .error (incomplete d)

private structure Huff where
  width : Nat
  entries : Array Nat
  deriving Inhabited

private def revLow : Nat → Nat → Nat → Nat
  | 0, _, r => r
  | n+1, x, r => revLow n (x >>> 1) ((r <<< 1) ||| (x &&& 1))

-- The maximum lookup width in DEFLATE is 15. Entry zero is a hole;
-- all others hold (symbol << 4) | bitLength. The Kraft test below
-- rejects overlapping codes and incomplete trees except where permitted.
private def makeHuff (lens : Array Nat) (cap : Nat) (single empty : Bool) :
    Option Huff := Id.run do
  let mut top := 0
  let mut counts := Array.replicate (cap+1) 0
  for w in lens do
    if w > cap then return none
    if w != 0 then
      top := max top w
      counts := counts.set! w (counts[w]! + 1)
  if top == 0 then
    return if empty then some ⟨1, #[0, 0]⟩ else none
  let mut first := Array.replicate (top+1) 0
  let mut code := 0
  for w in [1:top+1] do
    code := code * 2
    first := first.set! w code
    code := code + counts[w]!
    if code > (1 <<< w) then return none
  if code != (1 <<< top) && !(single && top == 1) then return none
  let mut entries := Array.replicate (1 <<< top) 0
  for sym in [:lens.size] do
    let w := lens[sym]!
    if w != 0 then
      let pre := revLow w first[w]! 0
      first := first.set! w (first[w]! + 1)
      let value := (sym <<< 4) ||| w
      for rest in [:(1 <<< (top-w))] do
        entries := entries.set! (pre ||| (rest <<< w)) value
  return some ⟨top, entries⟩

private def symbol (d : ByteArray) (h : Huff) (bit : Nat) (reason : String) :
    Except Fault (Nat × Nat) :=
  let e := h.entries[peek d bit h.width]!
  let used := if e == 0 then h.width else e &&& 15
  let stop := bit + used
  if stop > d.size * 8 then .error (incomplete d)
  else if e == 0 then .error (invalid stop reason)
  else .ok (e >>> 4, stop)

private def fixedLit : Huff :=
  (makeHuff (Array.replicate 144 8 ++ Array.replicate 112 9 ++
    Array.replicate 24 7 ++ Array.replicate 8 8) 9 false false).getD ⟨1, #[0, 0]⟩

private def fixedDist : Huff :=
  (makeHuff (Array.replicate 32 5) 5 false false).getD ⟨1, #[0, 0]⟩

private def perm : Array Nat := #[16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15]

private def pushLens (w : Nat) : Nat → Array Nat → Array Nat
  | 0, a => a
  | n+1, a => pushLens w n (a.push w)

-- Lengths are decoded as a single sequence: a run is allowed to cross
-- the boundary between the literal and distance alphabets.
private def lengths (d : ByteArray) (h : Huff) (total : Nat) :
    Nat → Nat → Array Nat → Except Fault (Array Nat × Nat)
  | 0, bit, a =>
      if a.size == total then .ok (a, bit) else .error (incomplete d)
  | n+1, bit, a => do
      if a.size == total then return (a, bit)
      let (s, q) ← symbol d h bit "invalid code lengths set"
      if s < 16 then lengths d h total n q (a.push s)
      else
        let width := if s == 16 then 2 else if s == 17 then 3 else 7
        let extra ← bits d q width
        let stop := q + width
        let count := extra + (if s == 18 then 11 else 3)
        if (s == 16 && a.isEmpty) || a.size + count > total then
          throw (invalid stop "invalid bit length repeat")
        let w := if s == 16 then a.back! else 0
        lengths d h total n stop (pushLens w count a)

private def dynamicTables (d : ByteArray) (bit : Nat) :
    Except Fault (Huff × Huff × Nat) := do
  let desc ← bits d bit 14
  let nl := (desc &&& 31) + 257
  let nd := ((desc >>> 5) &&& 31) + 1
  let nc := (desc >>> 10) + 4
  let atCL := bit + 14
  if nl > 286 || nd > 30 then
    throw (invalid atCL "too many length or distance symbols")
  let atLens := atCL + nc*3
  if atLens > d.size*8 then throw (incomplete d)
  let mut cl := Array.replicate 19 0
  for i in [:nc] do
    cl := cl.set! perm[i]! (peek d (atCL + i*3) 3)
  -- The reference treats an empty code-length alphabet as a one-bit
  -- placeholder for zero lengths. It still cannot admit any block: even
  -- if all descriptor bits are present, the EOB length is then zero.
  if cl.all (· == 0) then
    let stop := atLens + nl + nd
    if stop > d.size*8 then throw (incomplete d)
    throw (invalid stop "invalid code -- missing end-of-block")
  let some lenTab := makeHuff cl 7 false false
    | throw (invalid atLens "invalid code lengths set")
  let (a, atData) ← lengths d lenTab (nl+nd) (nl+nd) atLens #[]
  if a[256]! == 0 then throw (invalid atData "invalid code -- missing end-of-block")
  let some lit := makeHuff (a.extract 0 nl) 15 true false
    | throw (invalid atData "invalid literal/lengths set")
  let some dst := makeHuff (a.extract nl (nl+nd)) 15 true true
    | throw (invalid atData "invalid distances set")
  return (lit, dst, atData)

private structure Run where
  len : Nat
  dist : Nat
  stop : Nat

private def readRun (d : ByteArray) (dst : Huff) (s q : Nat) : Except Fault Run := do
  if s > 285 then throw (invalid q "invalid literal/length code")
  let i := s - 257
  let e := if i < 8 || i == 28 then 0 else (i >>> 2) - 1
  let base := if i < 8 then 3+i else if i == 28 then 258
              else 3 + ((4 + (i &&& 3)) <<< e)
  let add ← bits d q e
  let (dc, r) ← symbol d dst (q+e) "invalid distance code"
  if dc > 29 then throw (invalid r "invalid distance code")
  let de := (dc >>> 1) - 1
  let db := if dc < 4 then dc+1 else 1 + ((2 + (dc &&& 1)) <<< de)
  let da ← bits d r de
  return ⟨base + add, db + da, r + de⟩

-- The index moves as output grows (in particular len may exceed dist).
private def copyRun (dist : Nat) : Nat → ByteArray → ByteArray
  | 0, out => out
  | n+1, out =>
      let x := out[out.size-dist]!
      copyRun dist n (out.push x)

private inductive Chunk where
  | ok (bit : Nat) (out : ByteArray)
  | err (r : Result)

private def coded (d : ByteArray) (lit dst : Huff) :
    Nat → Nat → ByteArray → Chunk
  | 0, _, out => .err ((incomplete d).result out)
  | n+1, bit, out =>
      match symbol d lit bit "invalid literal/length code" with
      | .error f => .err (f.result out)
      | .ok (s,q) =>
        if s < 256 then coded d lit dst n q (out.push s.toUInt8)
        else if s == 256 then .ok q out
        else
          match readRun d dst s q with
          | .error f => .err (f.result out)
          | .ok run =>
            if run.dist > out.size then
              .err ((invalid run.stop "invalid distance too far back").result out)
            else coded d lit dst n run.stop (copyRun run.dist run.len out)

private def stored (d : ByteArray) (bit : Nat) (out : ByteArray) : Chunk :=
  let i := endByte bit
  let body := i+4
  if body > d.size then .err ((incomplete d).result out)
  else
    let count := byte0 d i + 256 * byte0 d (i+1)
    let check := byte0 d (i+2) + 256 * byte0 d (i+3)
    if count + check != 65535 then
      .err ((invalid (body*8) "invalid stored block lengths").result out)
    else
      let got := min count (d.size-body)
      let out := d.copySlice body out out.size got false
      if got < count then .err ((incomplete d).result out)
      else .ok ((body+got)*8) out

-- Input-derived structural bounds: every block has at least three bits,
-- and every nonterminal coded token consumes at least one bit.
private def blocks (d : ByteArray) : Nat → Nat → ByteArray → Result
  | 0, _, out => (incomplete d).result out
  | n+1, bit, out =>
    match bits d bit 3 with
    | .error f => f.result out
    | .ok hdr =>
      let body := bit+3
      let c := match hdr >>> 1 with
        | 0 => stored d body out
        | 1 => coded d fixedLit fixedDist (d.size*8-body+1) body out
        | 2 =>
          match dynamicTables d body with
          | .error f => Chunk.err (f.result out)
          | .ok (lit,dst,q) => coded d lit dst (d.size*8-q+1) q out
        | _ => Chunk.err ((invalid body "invalid block type").result out)
      match c with
      | .err r => r
      | .ok stop acc =>
        if hdr &&& 1 == 1 then ⟨acc, endByte stop, none⟩
        else blocks d n stop acc

-- Decode exactly one raw DEFLATE stream. The returned absolute byte
-- offset excludes any wrapper trailer or concatenated stream.
def inflate (data : ByteArray) (start : Nat) : Result :=
  blocks data ((data.size - start)*8/3 + 1) (start*8) ByteArray.empty

-- In a .Z stream each LZW dictionary entry is the preceding phrase
-- plus the first byte of its successor. Those bytes are contiguous in
-- the decoded output, so only a slice (not a copied phrase) is needed.
private structure Phrase where
  off : Nat
  len : Nat
  deriving Inhabited

private def lzwShort (d out : ByteArray) : Result :=
  ⟨out, d.size, some "lzw premature end"⟩

-- Codes are packed in groups of eight. Width changes and block-mode
-- clear codes pad out the old group; ordinary EOF need only pad to a byte.
private def alignGroup (bit phase width : Nat) : Nat :=
  bit + ((8 - phase) % 8) * width

private def lzwCodes (d : ByteArray) (maxWidth first : Nat) :
    Nat → Nat → Nat → Nat → Array Phrase → Nat → ByteArray → Result
  | 0, _, _, _, _, _, out => lzwShort d out
  | fuel+1, bit, width, phase, table, prevLen, out =>
    if endByte bit == d.size then ⟨out, d.size, none⟩
    else
      let avail := first + table.size
      let grow := avail == (1 <<< width) && width < maxWidth
      let pos := if grow then alignGroup bit phase width else bit
      let w := if grow then width+1 else width
      let phase' := if grow then 1 else (phase+1) % 8
      if pos == d.size*8 then ⟨out, d.size, none⟩
      else if pos+w > d.size*8 then lzwShort d out
      else
        let c := peek d pos w
        let stop := pos+w
        if first == 257 && c == 256 then
          let resumeAt := alignGroup stop phase' w
          if resumeAt > d.size*8 then lzwShort d out
          else lzwCodes d maxWidth first fuel resumeAt 9 0 #[] 0 out
        else if c > avail || (c == avail && prevLen == 0) then
          ⟨out, endByte stop, some "invalid lzw code"⟩
        else
          let here := out.size
          let (len, out') :=
            if c < 256 then (1, out.push c.toUInt8)
            else
              let ph : Phrase := if c == avail then ⟨here-prevLen, prevLen+1⟩
                                 else table[c-first]!
              (ph.len, copyRun (here-ph.off) ph.len out)
          let table' := if prevLen != 0 && avail < (1 <<< maxWidth) then
                          table.push ⟨here-prevLen, prevLen+1⟩
                        else table
          lzwCodes d maxWidth first fuel stop w phase' table' len out'

-- UNIX compress, starting at the 1f 9d magic. Like raw inflate, this
-- reports partial output on malformed input. Unlike DEFLATE, .Z has
-- no end marker and therefore consumes the remainder on success.
def unlzw (data : ByteArray) (start : Nat := 0) : Result :=
  let empty := ByteArray.empty
  if start+2 > data.size then lzwShort data empty
  else if byte0 data start != 31 || byte0 data (start+1) != 157 then
    ⟨empty, start+2, some "invalid lzw header"⟩
  else if start+3 > data.size then lzwShort data empty
  else
    let flags := byte0 data (start+2)
    let hdrEnd := start+3
    let mx := flags &&& 31
    if flags &&& 96 != 0 then ⟨empty, hdrEnd, some "unknown lzw flags set"⟩
    else if mx < 9 || mx > 16 then ⟨empty, hdrEnd, some "lzw bits out of range"⟩
    else if hdrEnd == data.size then ⟨empty, hdrEnd, none⟩
    else if hdrEnd+2 > data.size then lzwShort data empty
    else
      let bit := hdrEnd*8
      let c := peek data bit 9
      if c > 255 then ⟨empty, hdrEnd+2, some "invalid lzw code"⟩
      else
        -- Historic 9-bit headers still switch to 10-bit codes.
        lzwCodes data (max mx 10) (if flags &&& 128 != 0 then 257 else 256)
          (data.size-hdrEnd+1) (bit+9) 9 1 #[] 1 (empty.push c.toUInt8)

end Pig.Inflate

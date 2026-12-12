import LojitaCtx.Posix.Types
namespace Eye.Zstd

-- Little-endian reads are zero-extended for lookahead. The consumers check
-- actual bytes/bits consumed against the end of each delimited stream.
def byte (b : ByteArray) (i : Nat) : Nat :=
  if h : i < b.size then b[i].toNat else 0

def le (b : ByteArray) (p n : Nat) : Nat := Id.run do
  let mut x := 0
  for i in [:n] do x := x + (byte b (p+i) <<< (8*i))
  return x

def bits (b : ByteArray) (p n : Nat) : Nat :=
  if n == 0 then 0 else
  (le b (p / 8) ((p%8+n+7)/8) >>> (p%8)) % (1 <<< n)

-- A reverse bit cursor is the absolute bit just past the next field.
def cursor (b : ByteArray) (start stop : Nat) : Except String Nat := do
  let last := byte b (stop-1)
  if stop > b.size || start >= stop || last == 0 then throw "zstd: missing end bit"
  return 8*(stop-1) + last.log2

structure Cell where
  sym : Nat
  width : Nat
  base : Nat
  deriving Inhabited

structure Table where
  depth : Nat := 0
  cells : Array Cell := #[]

def lookup (t : Table) (state : Nat) : Cell := t.cells[state]?.getD default

-- Frequencies use 0 for the special low-probability case, and n+1
-- for ordinary n (including omitted symbols).
def spread (depth : Nat) (freq : Array Nat) : Table := Id.run do
  let size := 1 <<< depth
  let mut slots := Array.replicate size 0
  let mut next : Array Nat := #[]
  let mut high := size
  let mut regular : Array Nat := #[]
  for sym in [:freq.size] do
    let c := freq[sym]?.getD 1
    next := next.push (max 1 (c-1))
    if c == 0 then
      high := high-1
      slots := slots.setIfInBounds high sym
    else
      for _ in [:c-1] do regular := regular.push sym
  let mut j := 0
  for i in [:size] do
    let pos := (i * (size/2 + size/8 + 3)) % size
    if pos < high then
      slots := slots.setIfInBounds pos (regular[j]?.getD 0)
      j := j+1
  let mut cells := #[]
  for sym in slots do
    let n := next[sym]?.getD 1
    let w := depth - n.log2
    cells := cells.push (Cell.mk sym w ((n <<< w) - size))
    next := next.setIfInBounds sym (n+1)
  return ⟨depth, cells⟩

def readFSE (b : ByteArray) (p stop maxLog alphabet : Nat) :
    Except String (Table × Nat) := do
  let depth := byte b p % 16 + 5
  if depth > maxLog then throw "zstd: invalid FSE depth"
  let mut left := 1 <<< depth
  let mut pos := p*8 + 4
  let mut freq := #[]
  let mut used := 0
  for _ in [:alphabet] do
    if left == 0 then break
    let w := (left+1).log2
    let half := 1 <<< w
    let cut := 2*half - (left+2)
    let x := bits b pos (w+1)
    let short := x % half < cut
    let v := if short then x % half else if x < half then x else x-cut
    pos := pos + w + (if short then 0 else 1)
    freq := freq.push v
    if v == 1 then
      for _ in [:alphabet] do
        let extra := bits b pos 2
        pos := pos+2
        for _ in [:extra] do freq := freq.push 1
        if extra < 3 then break
    else
      let count := max 1 (v-1)
      if count > left then throw "zstd: bad frequency"
      left := left - count
      used := used+1
    if freq.size > alphabet || pos > stop*8 then throw "zstd: bad FSE header"
  if left != 0 || used < 2 then throw "zstd: incomplete FSE distribution"
  return (spread depth freq, (pos+7)/8)

-- RFC 8878 predefined distributions, grouped by consecutive equal weights.
def llDefault := spread 6 (Array.ofFn fun i : Fin 36 =>
  let k := i.val
  if k == 0 then 5 else if k == 1 || k == 25 then 4 else
  if k >= 32 then 0 else if (k >= 13 && k < 16) || k >= 27 then 2 else 3)

def mlDefault := spread 6 (Array.ofFn fun i : Fin 53 =>
  let k := i.val
  if k == 1 then 5 else if k == 2 then 4 else if k >= 46 then 0 else
  if k >= 3 && k <= 8 then 3 else 2)

def ofDefault := spread 5 (Array.ofFn fun i : Fin 29 =>
  let k := i.val
  if k >= 24 then 0 else if k >= 6 && k <= 8 then 3 else 2)

def seqTable (b : ByteArray) (p stop mode alphabet : Nat) (predef old : Table) :
    Except String (Table × Nat) := do
  match mode with
  | 0 => return (predef, p)
  | 1 =>
    let x := byte b p
    if p >= stop || x >= alphabet then throw "zstd: bad RLE symbol"
    return (⟨0, #[⟨x, 0, 0⟩]⟩, p+1)
  | 2 => readFSE b p stop (if alphabet == 32 then 8 else 9) alphabet
  | _ =>
    if old.cells.isEmpty then throw "zstd: no previous FSE table"
    return (old, p)

-- Huffman weights may themselves be interleaved FSE streams. When the
-- next transition overflows, both current states have a final symbol.
def weights (b : ByteArray) (p stop : Nat) : Except String (Array Nat × Nat) := do
  let tag := byte b p
  let mut ws := #[]
  if tag >= 128 then
    let n := tag - 127
    let q := p+1+(n+1)/2
    if q > stop then throw "zstd: truncated weights"
    for i in [:n] do
      let x := byte b (p+1+i/2)
      ws := ws.push (if i%2 == 0 then x/16 else x%16)
    return (ws, q)
  let q := p+1+tag
  if q > stop then throw "zstd: truncated weight stream"
  let (t, start) ← readFSE b (p+1) q 6 12
  let top ← cursor b start q
  let d := t.depth
  if top < start*8 + 2*d then throw "zstd: missing weight states"
  let mut a := bits b (top-d) d
  let mut c := bits b (top-2*d) d
  let mut pos := top-2*d
  for _ in [:254] do
    let e := lookup t a
    ws := ws.push e.sym
    if pos < start*8 + e.width then
      return (ws.push (lookup t c).sym, q)
    pos := pos-e.width
    a := c
    c := e.base + bits b pos e.width
  throw "zstd: too many weights"

def huffTable (b : ByteArray) (p stop : Nat) : Except String (Table × Nat) := do
  let (ws, q) ← weights b p stop
  let mut sum := 0
  for w in ws do
    if w > 11 then throw "zstd: invalid Huffman weight"
    if w > 0 then sum := sum + (1 <<< (w-1))
  let depth := sum.log2+1
  let gap := (1 <<< depth) - sum
  if sum == 0 || depth > 11 || gap != (1 <<< gap.log2) then
    throw "zstd: invalid Huffman tree"
  let full := ws.push (gap.log2+1)
  let mut cells := #[]
  for w in [1:depth+1] do
    for i in [:full.size] do
      if full[i]? == some w then
        let cell := Cell.mk i (depth+1-w) 0
        if cells.size % (1 <<< (w-1)) != 0 then throw "zstd: unaligned code"
        for _ in [:(1 <<< (w-1))] do cells := cells.push cell
  if cells.size != (1 <<< depth) || full.count 1 < 2 then throw "zstd: bad Huffman codes"
  return (⟨depth, cells⟩, q)

def huffStreams (b : ByteArray) (p stop n : Nat) (four : Bool) (t : Table) :
    Except String ByteArray := do
  if t.cells.isEmpty then throw "zstd: no Huffman tree"
  let count := if four then 4 else 1
  let part := (n+count-1)/count
  let mut start := p + (if four then 6 else 0)
  let mut out := ByteArray.empty
  if (count-1)*part > n then throw "zstd: short literal section"
  for i in [:count] do
    let last := i+1 == count
    let finish := if last then stop else start + le b (p+2*i) 2
    if finish > stop then throw "zstd: invalid jump table"
    let mut pos ← cursor b start finish
    let amount := if last then n-out.size else part
    for _ in [:amount] do
      let k := min t.depth (pos-start*8)
      let idx := bits b (pos-k) k <<< (t.depth-k)
      let e := lookup t idx
      if e.width > k then throw "zstd: truncated Huffman stream"
      pos := pos-e.width
      out := out.push e.sym.toUInt8
    if pos != start*8 then throw "zstd: extra Huffman data"
    start := finish
  return out

def fill (out : ByteArray) (x : UInt8) (n : Nat) : ByteArray := Id.run do
  let mut acc := out
  for _ in [:n] do acc := acc.push x
  return acc

def literals (b : ByteArray) (p stop limit : Nat) (old : Table) :
    Except String (ByteArray × Nat × Table) := do
  let tag := byte b p
  let kind := tag%4
  let fmt := tag/4%4
  if kind <= 1 then
    let h := if fmt%2 == 0 then 1 else if fmt == 1 then 2 else 3
    let n := le b p h / (if h == 1 then 8 else 16)
    let q := p+h
    let finish := q + (if kind == 0 then n else 1)
    if n > limit || finish >= stop then throw "zstd: bad literal length"
    if kind == 0 then return (b.extract q finish, finish, old)
    return (fill ByteArray.empty (byte b q).toUInt8 n, finish, old)
  let h := 3 + (fmt-1)
  let w := h*4 - 2
  let header := le b p h / 16
  let n := header % (1 <<< w)
  let finish := p+h+(header >>> w)
  if n > limit || finish >= stop then throw "zstd: bad compressed literals"
  let (t, start) ← if kind == 2 then huffTable b (p+h) finish else pure (old, p+h)
  let out ← huffStreams b start finish n (fmt != 0) t
  return (out, finish, t)

def lengthCode (code : Nat) (ml : Bool) : Nat × Nat :=
  let low := if ml then 32 else 16
  let hi := if ml then 43 else 25
  if code < low then (code + (if ml then 3 else 0), 0)
  else if code >= hi then
    let w := if ml then code-36 else code-19
    ((1 <<< w) + (if ml then 3 else 0), w)
  else
    let base := if ml then #[35,37,39,41,43,47,51,59,67,83,99]
                else #[16,18,20,22,24,28,32,40,48]
    let widths := #[1,1,1,1,2,2,3,3,4,4,5]
    ((base[code-low]?).getD 0, (widths[code-low]?).getD 0)

structure History where
  r1 : Nat := 1
  r2 : Nat := 4
  r3 : Nat := 8
  ll : Table := {}
  off : Table := {}
  ml : Table := {}
  huff : Table := {}

def update (a b c val lit : Nat) : Nat × Nat × Nat :=
  if val > 3 then (val-3, a, b)
  else
    match val + (if lit == 0 then 1 else 0) with
    | 1 => (a,b,c)
    | 2 => (b,a,c)
    | 3 => (c,a,b)
    | _ => (a-1,a,b)

def compressed (b : ByteArray) (p stop bound window : Nat)
    (prev : History) (dst : ByteArray) : Except String (History × ByteArray) := do
  let (lits, q, ht) ← literals b p stop (bound-dst.size) prev.huff
  let first := byte b q
  if first == 0 then
    if q+1 != stop then throw "zstd: trailing sequence data"
    return ({prev with huff := ht}, dst ++ lits)
  let (num, m) := if first < 128 then (first, q+1)
    else if first < 255 then ((first-128)*256 + byte b (q+1), q+2)
    else (0x7f00 + le b (q+1) 2, q+3)
  let mode := byte b m
  if m >= stop || mode%4 != 0 || num == 0 || dst.size+lits.size+3*num > bound then
    throw "zstd: invalid sequences"
  let (lt, u) ← seqTable b (m+1) stop (mode/64) 36 llDefault prev.ll
  let (ot, v) ← seqTable b u stop (mode/16%4) 32 ofDefault prev.off
  let (mt, start) ← seqTable b v stop (mode/4%4) 53 mlDefault prev.ml
  let top ← cursor b start stop
  let bottom := start*8
  if top < bottom + lt.depth + ot.depth + mt.depth then throw "zstd: missing initial states"
  let mut pos := top-lt.depth
  let mut ls := bits b pos lt.depth
  pos := pos-ot.depth
  let mut os := bits b pos ot.depth
  pos := pos-mt.depth
  let mut ms := bits b pos mt.depth
  let mut atLit := 0
  let mut out := dst
  let mut a := prev.r1
  let mut d := prev.r2
  let mut c := prev.r3
  for i in [:num] do
    let l := lookup lt ls
    let o := lookup ot os
    let r := lookup mt ms
    let (lb, lw) := lengthCode l.sym false
    let (mb, mw) := lengthCode r.sym true
    if pos < bottom+o.sym+mw+lw then throw "zstd: missing sequence bits"
    pos := pos-o.sym
    let offset := (1 <<< o.sym) + bits b pos o.sym
    pos := pos-mw
    let run := mb + bits b pos mw
    pos := pos-lw
    let len := lb + bits b pos lw
    let (dist, second, third) := update a d c offset len
    a := dist
    d := second
    c := third
    if atLit+len > lits.size || out.size+len+run > bound then throw "zstd: length overflow"
    if dist == 0 || dist > out.size+len || dist > window then throw "zstd: bad back reference"
    for j in [:len] do out := out.push (byte lits (atLit+j)).toUInt8
    atLit := atLit+len
    -- Read from the growing buffer to permit overlapping matches.
    for _ in [:run] do
      let x := byte out (out.size-dist)
      out := out.push x.toUInt8
    if i+1 < num then
      if pos < bottom+l.width+r.width+o.width then throw "zstd: missing FSE transitions"
      pos := pos-l.width
      ls := l.base + bits b pos l.width
      pos := pos-r.width
      ms := r.base + bits b pos r.width
      pos := pos-o.width
      os := o.base + bits b pos o.width
  if pos != bottom || out.size+lits.size-atLit > bound then throw "zstd: bad block end"
  return (⟨a,d,c,lt,ot,mt,ht⟩, out ++ lits.extract atLit lits.size)

-- Zstandard stores the low word of XXH64 with seed zero.
def prime1 : UInt64 := 0x9e3779b185ebca87
def prime2 : UInt64 := 0xc2b2ae3d27d4eb4f
def prime3 : UInt64 := 0x165667b19e3779f9
def prime4 : UInt64 := 0x85ebca77c2b2ae63
def prime5 : UInt64 := 0x27d4eb2f165667c5

def rot (x n : UInt64) : UInt64 := (x <<< n) ||| (x >>> (64-n))
def mix (s x : UInt64) : UInt64 := rot (s + x*prime2) 31 * prime1

def checksum (bs : ByteArray) : Nat := Id.run do
  let mut h := prime5
  let mut p := 0
  if bs.size >= 32 then
    let mut a := prime1+prime2
    let mut b := prime2
    let mut c : UInt64 := 0
    let mut d := 0-prime1
    for _ in [:bs.size/32] do
      a := mix a (le bs p 8).toUInt64
      b := mix b (le bs (p+8) 8).toUInt64
      c := mix c (le bs (p+16) 8).toUInt64
      d := mix d (le bs (p+24) 8).toUInt64
      p := p+32
    h := rot a 1 + rot b 7 + rot c 12 + rot d 18
    for x in [a,b,c,d] do h := (h ^^^ mix 0 x)*prime1 + prime4
  h := h + bs.size.toUInt64
  for _ in [:(bs.size-p)/8] do
    h := rot (h ^^^ mix 0 (le bs p 8).toUInt64) 27 * prime1 + prime4
    p := p+8
  if p+4 <= bs.size then
    h := rot (h ^^^ ((le bs p 4).toUInt64 * prime1)) 23 * prime2 + prime3
    p := p+4
  for i in [p:bs.size] do
    h := rot (h ^^^ ((byte bs i).toUInt64 * prime5)) 11 * prime1
  h := (h ^^^ (h >>> 33))*prime2
  h := (h ^^^ (h >>> 29))*prime3
  return (h ^^^ (h >>> 32)).toUInt32.toNat

-- One dictionary-free Zstandard frame, as stored in a Parquet page.
def decompress (bs : ByteArray) (expected : Nat) : Except String ByteArray := do
  if expected > 268435456 then throw "zstd: page too large"
  if bs.size < 5 || le bs 0 4 != 0xfd2fb528 then throw "zstd: bad magic"
  let flag := byte bs 4
  if flag/8%2 != 0 then throw "zstd: reserved frame bit"
  let single := flag/32%2 == 1
  let checkSize := if flag/4%2 == 1 then 4 else 0
  let w := byte bs 5
  let base := 1 <<< (10 + w/8)
  let window := if single then expected else base + (base/8)*(w%8)
  let maxBlock := min window 131072
  let df := flag%4
  let dictLen := if df == 0 then 0 else 1 <<< (df-1)
  let dict := if single then 5 else 6
  if le bs dict dictLen != 0 then throw "zstd: dictionary required"
  let ff := flag/64
  let n := if ff == 0 && !single then 0 else 1 <<< ff
  let declared := le bs (dict+dictLen) n + (if n == 2 then 256 else 0)
  if n > 0 && declared != expected then throw "zstd: content size mismatch"
  let mut p := dict+dictLen+n
  let mut hist : History := {}
  let mut out := ByteArray.empty
  for _ in [:bs.size/3+1] do
    let header := le bs p 3
    let kind := header/2%4
    let size := header/8
    p := p+3
    let stop := p + (if kind == 1 then 1 else size)
    if kind == 3 || size > maxBlock || stop+checkSize > bs.size then
      throw "zstd: invalid block"
    if kind == 2 then
      let (next, data) ← compressed bs p stop (min expected (out.size+maxBlock)) window hist out
      hist := next
      out := data
    else
      if out.size+size > expected then throw "zstd: oversized block"
      if kind == 0 then out := out ++ bs.extract p stop
      else out := fill out (byte bs p).toUInt8 size
    if header%2 == 1 then
      if stop+checkSize != bs.size || out.size != expected then throw "zstd: frame size mismatch"
      if checkSize != 0 && checksum out != le bs stop 4 then throw "zstd: checksum mismatch"
      return out
    p := stop
  throw "zstd: no last block"

end Eye.Zstd

import LojitaCtx.Posix.Types
import Seven.Types
namespace Seven.Lz
open Seven.Types LojitaCtx.Posix

-- Offsets in the flat adaptive probability model. Each tree starts at node 1.
private def isRep := 192
private def repG0 := 204
private def repG1 := 216
private def repG2 := 228
private def rep0Long := 240
private def slotBase := 432
private def distTree := 688
private def alignTree := 1008
private def lenTree := 1024
private def repLenTree := 1538
private def litBase := 2052
private def top := 0x1000000
private def mask32 := 0xffffffff

private structure Params where
  lc : Nat := 3
  lp : Nat := 0
  pb : Nat := 2

private def parseParams (n : Nat) (v2 : Bool) : Except String Params := do
  let p : Params := ⟨n % 9, n / 9 % 5, n / 45⟩
  if p.pb > 4 || (v2 && p.lc + p.lp > 4) then throw "Invalid LZMA properties"
  return p

private def fresh (p : Params) : Array Nat :=
  Array.replicate (litBase + (768 <<< (p.lc + p.lp))) 1024

private def posState (p : Params) (pos : Nat) := pos % (1 <<< p.pb)
private def litTree (p : Params) (pos prev : Nat) :=
  litBase + 768 * (((pos % (1 <<< p.lp)) <<< p.lc) + (prev >>> (8 - p.lc)))

-- Store actual copy distances (one-based), including the four initial distances.
private structure Hist where
  st : Nat := 0
  d0 : Nat := 1
  d1 : Nat := 1
  d2 : Nat := 1
  d3 : Nat := 1

private def Hist.lit (h : Hist) : Hist :=
  {h with st := if h.st < 4 then 0 else if h.st < 10 then h.st - 3 else h.st - 6}

private def Hist.matchAt (h : Hist) (d : Nat) : Hist :=
  ⟨if h.st < 7 then 7 else 10, d, h.d0, h.d1, h.d2⟩

private def Hist.repAt (h : Hist) (i : Nat) (short : Bool) : Hist :=
  let s := if short then (if h.st < 7 then 9 else 11) else (if h.st < 7 then 8 else 11)
  match i with
  | 0 => {h with st := s}
  | 1 => ⟨s, h.d1, h.d0, h.d2, h.d3⟩
  | 2 => ⟨s, h.d2, h.d0, h.d1, h.d3⟩
  | _ => ⟨s, h.d3, h.d0, h.d1, h.d2⟩

private structure Dec where
  src : Array UInt8
  pos : Nat := 0
  limit : Nat                -- end of accessible input, narrowed inside compressed chunks
  ran : Nat := mask32
  code : Nat := 0
  params : Params := {}
  probs : Array Nat := #[]
  hist : Hist := {}
  out : Array UInt8 := #[]
  origin : Nat := 0          -- output offset of the most recent dictionary reset
  dict : Nat

private abbrev DM := EStateM String Dec

private def gets {α : Type} (f : Dec → α) : DM α := fun s => .ok (f s) s

private def read8 : DM Nat := fun s =>
  if s.pos >= s.limit then .error "Truncated LZMA stream" s else
    .ok s.src[s.pos]!.toNat {s with pos := s.pos + 1}

private def read16 : DM Nat := do
  let hi ← read8
  let lo ← read8
  return hi * 256 + lo

private def initRange : DM Unit := do
  if (← read8) != 0 then throw "Invalid LZMA range header"
  let hi ← read16
  let lo ← read16
  let c := (hi <<< 16) + lo
  if c == mask32 then throw "Invalid LZMA range code"
  modify fun s => {s with ran := mask32, code := c}

private def normD (b r c : Nat) : DM Nat := fun s =>
  if r >= top then .ok b {s with ran := r, code := c}
  else if s.pos >= s.limit then .error "Truncated LZMA range data" s
  else .ok b {s with ran := r <<< 8, code := (c <<< 8) + s.src[s.pos]!.toNat, pos := s.pos+1}

private def getBit (i : Nat) : DM Nat := fun s =>
  let p := s.probs[i]!
  let cut := (s.ran >>> 11) * p
  if s.code < cut then
    normD 0 cut s.code {s with probs := s.probs.set! i (p + ((2048-p) >>> 5))}
  else
    normD 1 (s.ran-cut) (s.code-cut) {s with probs := s.probs.set! i (p - (p >>> 5))}

private def getDirect : DM Nat := fun s =>
  let r := s.ran >>> 1
  if s.code >= 2*r then .error "Invalid LZMA direct bit" s
  else if s.code < r then normD 0 r s.code s else normD 1 r (s.code-r) s

private def treeD (base n : Nat) : DM Nat := do
  let mut node := 1
  for _ in [:n] do node := 2*node + (← getBit (base+node))
  return node - (1 <<< n)

private def revD (base n : Nat) : DM Nat := do
  let mut node := 1
  let mut val := 0
  for i in [:n] do
    let b ← getBit (base+node)
    node := 2*node+b
    val := val + (b <<< i)
  return val

private def lenD (base ps : Nat) : DM Nat := do
  if (← getBit base) == 0 then return 2 + (← treeD (base+2+ps*8) 3)
  if (← getBit (base+1)) == 0 then return 10 + (← treeD (base+130+ps*8) 3)
  return 18 + (← treeD (base+258) 8)

-- Result is the coded (zero-based) distance; all ones is the LZMA1 end marker.
private def distD (len : Nat) : DM Nat := do
  let slot ← treeD (slotBase + (min (len-2) 3)*64) 6
  if slot < 4 then return slot
  let n := slot/2 - 1
  let base := (2 + slot%2) <<< n
  if slot < 14 then return base + (← revD (distTree + (slot-4)*32) n)
  let mut more := 0
  for _ in [:n-4] do more := 2*more + (← getDirect)
  return base + (more <<< 4) + (← revD alignTree 4)

private def litD (base : Nat) (matched : Bool) (m : Nat) : DM UInt8 := do
  let mut same := matched
  let mut node := 1
  for i in [:8] do
    let mb := (m >>> (7-i)) % 2
    let off := if same then (1+mb)*256 else 0
    let b ← getBit (base+off+node)
    same := same && b == mb
    node := node*2+b
  return UInt8.ofNat (node-256)

private def copyMatch (out : Array UInt8) (d n : Nat) : Array UInt8 := Id.run do
  let mut a := out
  for _ in [:n] do
    let b := a[a.size-d]!
    a := a.push b
  return a

private def copyD (h : Hist) (n : Nat) (target : Option Nat) : DM Unit := fun s =>
  if h.d0 > min s.dict (s.out.size - s.origin) then .error "Invalid LZMA match distance" s
  else if target.any (fun t => s.out.size+n > t) then .error "LZMA match exceeds output size" s
  else .ok () {s with hist := h, out := copyMatch s.out h.d0 n}

-- Returns true only on the explicit end marker.
private def symbolD (target : Option Nat) : DM Bool := do
  let pos ← gets fun s => s.out.size - s.origin
  let p ← gets (·.params)
  let h ← gets (·.hist)
  let ps := posState p pos
  let i := 16*h.st+ps
  if (← getBit i) == 0 then
    let prev ← gets fun s => if pos == 0 then 0 else s.out[s.out.size-1]!.toNat
    let matched := h.st >= 7
    let m ← gets fun s => if matched && h.d0 <= pos then s.out[s.out.size-h.d0]!.toNat else 0
    if matched && h.d0 > pos then throw "Invalid LZMA literal reference"
    let b ← litD (litTree p pos prev) matched m
    modify fun s => {s with hist := h.lit, out := s.out.push b}
  else if (← getBit (isRep+h.st)) == 0 then
    let len ← lenD lenTree ps
    let d ← distD len
    if d == mask32 then return true
    copyD (h.matchAt (d+1)) len target
  else
    let mut k := 0
    let mut short := false
    if (← getBit (repG0+h.st)) == 0 then
      short := (← getBit (rep0Long+i)) == 0
    else if (← getBit (repG1+h.st)) == 0 then k := 1
    else k := 2 + (← getBit (repG2+h.st))
    let len ← if short then pure 1 else lenD repLenTree ps
    copyD (h.repAt k short) len target
  return false

private def unpack (target : Option Nat) : Nat → DM Unit
  | 0 => throw "LZMA symbol limit exceeded"
  | fuel+1 => do
    if target == some (← gets (·.out.size)) then return ()
    if ← symbolD target then
      if target.isSome then throw "Unexpected LZMA end marker"
      if (← gets (·.code)) != 0 then throw "Invalid LZMA end marker"
    else unpack target fuel

private def copyRaw (src : Array UInt8) (start n : Nat) (out : Array UInt8) : Array UInt8 := Id.run do
  let mut a := out
  for i in [start:start+n] do a := a.push src[i]!
  return a

private def rawD (n : Nat) : DM Unit := fun s =>
  if s.pos+n > s.limit then .error "Truncated LZMA2 copy chunk" s
  else .ok () {s with out := copyRaw s.src s.pos n s.out, pos := s.pos+n}

private def guardSize (target : Option Nat) (n : Nat) : DM Unit := do
  let pos ← gets (·.out.size)
  if target.any (fun t => pos+n > t) then throw "LZMA2 chunk exceeds output size"

private def chunks (target : Option Nat) (needDict needProps : Bool) : Nat → DM Unit
  | 0 => throw "Missing LZMA2 terminator"
  | fuel+1 => do
    let tag ← read8
    if tag == 0 then
      let finalSize ← gets (·.out.size)
      if target.any (fun t => t != finalSize) then throw "LZMA2 output size mismatch"
    else if tag <= 2 then
      if needDict && tag != 1 then throw "Missing initial LZMA2 dictionary reset"
      let n := (← read16) + 1
      guardSize target n
      if tag == 1 then modify fun s => {s with origin := s.out.size}
      rawD n
      chunks target false (needProps || tag == 1) fuel
    else if tag < 128 then throw "Invalid LZMA2 control byte"
    else
      if needDict && tag < 224 then throw "Missing initial LZMA2 dictionary reset"
      if needProps && tag < 192 then throw "Missing LZMA2 properties"
      let n := ((tag % 32) <<< 16) + (← read16) + 1
      let k := (← read16) + 1
      guardSize target n
      if tag >= 224 then modify fun s => {s with origin := s.out.size}
      if tag >= 192 then
        let v ← read8
        match parseParams v true with
        | .error e => throw e
        | .ok p => modify fun s => {s with params := p}
      if tag >= 160 then modify fun s => {s with hist := {}, probs := fresh s.params}
      let endPos := (← gets (·.pos)) + k
      let outer ← gets (·.limit)
      if endPos > outer then throw "Truncated LZMA2 compressed chunk"
      modify fun s => {s with limit := endPos}
      initRange
      let stop := (← gets (·.out.size)) + n
      unpack (some stop) (n+1)
      if (← gets (·.pos)) != endPos || (← gets (·.code)) != 0 then
        throw "Invalid end of LZMA2 compressed chunk"
      modify fun s => {s with limit := outer}
      chunks target false false fuel

private def decoded (act : DM Unit) (s : Dec) : Except String Bytes :=
  match act s with
  | .ok _ s => .ok s.out.toList
  | .error e _ => .error e

/-- Decode raw coder data (not a container header). Properties are five bytes for
    LZMA1 and one dictionary-property byte for LZMA2. An all-ones 64-bit size
    means that the stream, rather than the container, supplies termination. -/
def decode (data : Bytes) (props : Bytes) (size : Nat) (lzma2 : Bool) : Except String Bytes := do
  let a := data.toArray
  let t := if size == 0xffffffffffffffff then none else some size
  if lzma2 then
    let [v] := props | throw "Expected one LZMA2 dictionary property"
    let k := v.toNat
    if k > 40 then throw "Invalid LZMA2 dictionary property"
    let d := if k == 40 then mask32 else (2+k%2) <<< (k/2+11)
    decoded (chunks t true true (a.size+1)) {src := a, limit := a.size, dict := d}
  else
    let [v,b0,b1,b2,b3] := props | throw "Expected five LZMA properties"
    let p ← parseParams v.toNat false
    let d := b0.toNat + (b1.toNat <<< 8) + (b2.toNat <<< 16) + (b3.toNat <<< 24)
    -- At least one modelled bit per symbol; with probabilities in [31,2017],
    -- even the likeliest bit must renormalize in fewer than 512 symbols.
    let fuel := t.getD ((a.size+1)*512) + 1
    decoded (initRange *> unpack t fuel)
      {src := a, limit := a.size, dict := max 4096 d, params := p, probs := fresh p}

-- Arithmetic encoder. The low word may carry into an earlier output byte;
-- cache that byte and a run of 0xff bytes until the carry is known.
private structure Enc where
  ran : Nat := mask32
  low : Nat := 0
  cache : Nat := 0
  pending : Nat := 1
  buf : Array UInt8 := #[]
  probs : Array Nat

private abbrev EM := StateM Enc

private def shiftLow (s : Enc) : Enc := Id.run do
  let lo := s.low % 0x100000000
  let carry := s.low >>> 32
  let next := (lo <<< 8) % 0x100000000
  if lo < 0xff000000 || carry != 0 then
    let mut a := s.buf.push (UInt8.ofNat (s.cache+carry))
    for _ in [1:s.pending] do a := a.push (UInt8.ofNat (255+carry))
    return {s with low := next, cache := lo >>> 24, pending := 1, buf := a}
  else
    return {s with low := next, pending := s.pending+1}

private def normE (r lo : Nat) (s : Enc) : Enc :=
  if r < top then shiftLow {s with ran := r <<< 8, low := lo}
  else {s with ran := r, low := lo}

private def putBit (i b : Nat) : EM Unit := fun s =>
  let p := s.probs[i]!
  let cut := (s.ran >>> 11)*p
  if b == 0 then
    ((), normE cut s.low {s with probs := s.probs.set! i (p + ((2048-p) >>> 5))})
  else
    ((), normE (s.ran-cut) (s.low+cut) {s with probs := s.probs.set! i (p - (p >>> 5))})

private def putDirect (b : Nat) : EM Unit := fun s =>
  let r := s.ran >>> 1
  ((), normE r (s.low+b*r) s)

private def treeE (base n v : Nat) : EM Unit := do
  let mut node := 1
  for i in [:n] do
    let b := (v >>> (n-1-i)) % 2
    putBit (base+node) b
    node := node*2+b

private def revE (base n v : Nat) : EM Unit := do
  let mut node := 1
  for i in [:n] do
    let b := (v >>> i) % 2
    putBit (base+node) b
    node := node*2+b

private def lenE (base ps len : Nat) : EM Unit := do
  if len < 10 then
    putBit base 0
    treeE (base+2+ps*8) 3 (len-2)
  else
    putBit base 1
    if len < 18 then
      putBit (base+1) 0
      treeE (base+130+ps*8) 3 (len-10)
    else
      putBit (base+1) 1
      treeE (base+258) 8 (len-18)

private def distE (len d : Nat) : EM Unit := do
  let k := d.log2
  let n := k-1
  let slot := if d < 4 then d else 2*k + (d >>> n)%2
  treeE (slotBase + (min (len-2) 3)*64) 6 slot
  if slot >= 4 then
    let extra := d - ((2+slot%2) <<< n)
    if slot < 14 then revE (distTree+(slot-4)*32) n extra
    else
      for i in [:n-4] do putDirect ((extra >>> (n-1-i)) % 2)
      revE alignTree 4 extra

private def literalE (h : Hist) (pos prev m byte : Nat) : EM Unit := do
  let base := litTree {} pos prev
  putBit (h.st*16 + pos%4) 0
  let mut node := 1
  let mut same := decide (h.st >= 7)
  for i in [:8] do
    let mb := (m >>> (7-i)) % 2
    let b := (byte >>> (7-i)) % 2
    putBit (base + (if same then (1+mb)*256 else 0) + node) b
    same := same && b == mb
    node := node*2+b

private def normalE (h : Hist) (ps len d : Nat) : EM Unit := do
  putBit (h.st*16+ps) 1
  putBit (isRep+h.st) 0
  lenE lenTree ps len
  distE len d

private def repeatE (h : Hist) (ps len which : Nat) : EM Unit := do
  let i := h.st*16+ps
  putBit i 1
  putBit (isRep+h.st) 1
  if which == 0 then
    putBit (repG0+h.st) 0
    putBit (rep0Long+i) (if len == 1 then 0 else 1)
  else
    putBit (repG0+h.st) 1
    if which == 1 then putBit (repG1+h.st) 0
    else
      putBit (repG1+h.st) 1
      putBit (repG2+h.st) (which-2)
  if len > 1 then lenE repLenTree ps len

-- A greedy, bounded-chain match finder. The 4 KiB window is valid with
-- every LZMA1/LZMA2 dictionary property (including the smallest xz one).
private def window := 4096

private structure Finder where
  heads : Array Nat
  links : Array Nat

private def newFinder (size : Nat) : Finder :=
  ⟨Array.replicate (min 32768 (2*size+1)) 0, Array.replicate (min window size) 0⟩

private def hash3 (a : Array UInt8) (pos m : Nat) : Nat :=
  ((a[pos]!.toNat*251+a[pos+1]!.toNat)*251+a[pos+2]!.toNat) % m

-- Index values are previous positions plus one; zero is the end of a chain.
private def recordPos (a : Array UInt8) (f : Finder) (pos : Nat) : Finder :=
  if pos+2 >= a.size then f else
  let key := hash3 a pos f.heads.size
  let old := f.heads[key]!
  ⟨f.heads.set! key (pos+1), f.links.set! (pos % f.links.size) old⟩

private def common (a : Array UInt8) (p q lim : Nat) : Nat := Id.run do
  for i in [:lim] do
    if a[p+i]! != a[q+i]! then return i
  return lim

private structure Pick where
  len : Nat := 0
  dist : Nat := 0
  which : Nat := 4        -- 0..3 are repeat-distance slots; 4 is a new match

private def choose (a : Array UInt8) (f : Finder) (start pos stop : Nat) (h : Hist) : Pick := Id.run do
  let lim := min 273 (stop-pos)
  let mut best : Pick := {}
  for i in [:4] do
    let d := match i with
      | 0 => h.d0
      | 1 => h.d1
      | 2 => h.d2
      | _ => h.d3
    if d <= pos-start then
      let n := common a pos (pos-d) lim
      if n > best.len && (i == 0 || n >= 2) then
        best := ⟨n,d,i⟩
        if n == lim then return best
  if lim < 3 then return best
  let mut link := f.heads[hash3 a pos f.heads.size]!
  for _ in [:32] do
    if link == 0 then break
    let q := link-1
    let d := pos-q
    if d > window then break
    if a[q+best.len]! == a[pos+best.len]! then
      let n := common a pos q lim
      if n >= 3 && n > best.len then
        best := ⟨n,d,4⟩
        if n == lim then break
    link := f.links[q % f.links.size]!
  return best

private def encodePart (a : Array UInt8) (start stop : Nat) (marker : Bool) (chunked : Bool := true) :
    Nat × Array UInt8 := Id.run do
  let mut pos := start
  let mut f := newFinder (stop-start)
  let mut h : Hist := {}
  let mut rc : Enc := {probs := fresh {}}
  for _ in [:stop-start] do
    if pos == stop then break
    -- Leave room for the last symbol and the five final shiftLow operations.
    -- Counting deferred bytes too makes the limit independent of carry timing.
    if chunked && !marker && rc.buf.size + rc.pending >= 65408 then break
    let localPos := pos-start
    let best := choose a f start pos stop h
    let n := max 1 best.len
    if best.len == 0 then
      let prev := if pos == start then 0 else a[pos-1]!.toNat
      let m := if h.st >= 7 then a[pos-h.d0]!.toNat else 0
      rc := ((literalE h localPos prev m a[pos]!.toNat).run rc).2
      h := h.lit
    else if best.which < 4 then
      rc := ((repeatE h (localPos%4) n best.which).run rc).2
      h := h.repAt best.which (n == 1)
    else
      rc := ((normalE h (localPos%4) n (best.dist-1)).run rc).2
      h := h.matchAt best.dist
    for i in [pos:pos+n] do f := recordPos a f i
    pos := pos+n
  if marker then rc := ((normalE h ((pos-start)%4) 2 mask32).run rc).2
  for _ in [:5] do rc := shiftLow rc
  return (pos-start, rc.buf)

private def put16 (a : Array UInt8) (n : Nat) : Array UInt8 :=
  (a.push (UInt8.ofNat (n >>> 8))).push (UInt8.ofNat n)

private def encodeChunks (src : Array UInt8) : Array UInt8 := Id.run do
  let mut out := #[]
  let mut off := 0
  for _ in [:src.size] do
    if off == src.size then break
    let (n, packed) := encodePart src off (min src.size (off+0x200000)) false
    if packed.size <= 65536 && packed.size + 3 < n then
      -- Dictionary, state and properties reset. Emit up to 2 MiB plain data.
      let control := UInt8.ofNat (224 + ((n-1) >>> 16))
      out := (put16 (put16 (out.push control) (n-1)) (packed.size-1)).push 0x5d
      out := out ++ packed
      off := off+n
    else
      let rawSize := min 65536 (src.size-off)
      out := copyRaw src off rawSize (put16 (out.push 1) (rawSize-1))
      off := off+rawSize
  return out.push 0

/-- Raw LZMA with lc=3, lp=0, pb=2. LZMA1 includes the end marker so this
    also works for unknown-size .lzma streams. LZMA2 uses copy chunks when
    range coding would expand the data. Container headers are the caller's job. -/
def encode (data : Bytes) (lzma2 : Bool) : Bytes :=
  let a := data.toArray
  (if lzma2 then encodeChunks a else (encodePart a 0 a.size true false).2).toList

def encodeSized (data : Bytes) (lzma2 : Bool) : Bytes :=
  if lzma2 then encode data true else
    let a := data.toArray
    (encodePart a 0 a.size false false).2.toList

end Seven.Lz

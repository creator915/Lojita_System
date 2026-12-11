import Ztool.LzRange
import Std.Data.HashMap.Basic
namespace Ztool.LzPayload

open Ztool.LzRange

inductive Token where
  | lit (b : UInt8)
  | copy (len code : Nat)
  | rep (index len : Nat)
  deriving Inhabited

def Token.length : Token → Nat
  | .lit _ => 1
  | .copy n _ | .rep _ n => n

def Token.advance : Token → History → History
  | .lit _, h => h.literal
  | .copy _ d, h => h.fresh (d+1)
  | .rep i n, h => h.repeatAt i n

def readToken (p : Props) (h : History) (pos prev refByte : Nat) : ReadM Token := do
  let ps := posState p pos
  let ctx := 16*h.state + ps
  if (← getBit ctx) = 0 then
    let predByte := if h.state < 7 then none else some refByte
    return .lit (← readLit (litBase p pos prev) predByte)
  if (← getBit (192 + h.state)) = 0 then
    let len ← readLength 1024 ps
    return .copy len (← readDistCode len)
  let mut idx := 0
  if (← getBit (204 + h.state)) = 0 then
    if (← getBit (240 + ctx)) = 0 then return .rep 0 1
  else if (← getBit (216 + h.state)) = 0 then idx := 1
  else idx := 2 + (← getBit (228 + h.state))
  return .rep idx (← readLength 1538 ps)

private def writeToken (p : Props) (h : History) (pos prev refByte : Nat)
    (t : Token) : WriteM Unit := do
  let ps := posState p pos
  let ctx := 16*h.state + ps
  match t with
  | .lit b =>
    putBit ctx 0
    writeLit (litBase p pos prev) b.toNat (if h.state < 7 then none else some refByte)
  | .copy len code =>
    putBit ctx 1
    putBit (192+h.state) 0
    writeLength 1024 ps len
    writeDistCode len code
  | .rep idx n =>
    putBit ctx 1
    putBit (192+h.state) 1
    if idx = 0 then
      putBit (204+h.state) 0
      putBit (240+ctx) (if n = 1 then 0 else 1)
    else
      putBit (204+h.state) 1
      if idx = 1 then putBit (216+h.state) 0
      else
        putBit (216+h.state) 1
        putBit (228+h.state) (idx-2)
    if n > 1 then writeLength 1538 ps n

private def backByte (a : Array UInt8) (pos dist available : Nat) : Nat :=
  if dist > available then 0 else (a[pos-dist]?.getD 0).toNat

-- `target` is the absolute end position in the accumulating output, not
-- a token count. No allocation is made based on a size from a file header.
def decodePiece (p : Props) (dictSize origin : Nat) (target : Option Nat)
    (allowMarker : Bool) (out : Array UInt8) (h : History) (r : Reader) :
    Except String (Array UInt8 × History × Reader) := do
  let mut data := out
  let mut hist := h
  let mut rd := r
  -- A model probability is always in [31,2017]. Even the most probable
  -- decision shrinks a normalized interval by more than one part in 128;
  -- 1024 decisions thus force at least one byte of renormalization.
  let fuel := min ((r.stop - r.pos + 2)*1024) ((target.getD (out.size + (r.stop-r.pos+2)*1024)) - out.size + 2)
  for _ in [:fuel] do
    if rd.pos > rd.stop || rd.code ≥ rd.range then throw "invalid LZMA range data"
    if target == some data.size && rd.code = 0 && (allowMarker || rd.pos = rd.stop) then
      return (data, hist, rd)
    let pos := data.size - origin
    let (tok, next) := (readToken p hist pos (backByte data data.size 1 pos)
        (backByte data data.size hist.d0 pos)).run rd
    rd := next
    match tok with
    | .copy n 0xffffffff =>
      if !allowMarker || n != 2 || rd.code != 0 || rd.pos > rd.stop ||
          !(target.all (· == data.size)) then throw "invalid LZMA end marker"
      return (data, hist, rd)
    | _ =>
      if rd.pos > rd.stop || target.any (data.size + tok.length > ·) then
        throw "LZMA size mismatch"
      match tok with
      | .lit b => data := data.push b
      | .rep .. | .copy .. =>
        let dist := match tok with
          | .rep idx _ => hist.repDist idx
          | .copy _ d => d + 1
          | .lit _ => 0
        if dist = 0 || dist > min pos dictSize then throw "invalid LZMA match distance"
        for _ in [:tok.length] do data := data.push data[data.size-dist]!
      hist := tok.advance hist
  throw "unfinished LZMA payload"

-- A recent two-byte hint, a three-byte hint, and a deeper chain for
-- longer candidates. Bucket entries are positions plus one (zero = empty).
structure Links where
  two : Array Nat := #[]
  three : Array Nat := #[]
  long : Array Nat := #[]

private def byteMix : Array Nat := Id.run do
  let mut t := Array.mkEmpty 256
  for i in [:256] do
    let mut x := i
    for _ in [:8] do x := (x >>> 1) ^^^ (if x%2 == 0 then 0 else 0xedb88320)
    t := t.push x
  return t

def matchLinks (a : Array UInt8) : Links := Id.run do
  let bins := min (1 <<< 20) (max 1024 (2*a.size))
  let mut h2 := Array.replicate 1024 0
  let mut h3 : Std.HashMap Nat Nat := {}
  let mut h4 := Array.replicate bins 0
  let mut two := Array.mkEmpty a.size
  let mut three := Array.mkEmpty a.size
  let mut long := Array.mkEmpty a.size
  for i in [:a.size] do
    let mix := byteMix[a[i]!.toNat]! ^^^ (a[i+1]?.getD 0).toNat
    let k2 := mix%1024
    let mix := mix ^^^ ((a[i+2]?.getD 0).toNat <<< 8)
    let k3 := mix%65536
    let k4 := (mix ^^^ (byteMix[(a[i+3]?.getD 0).toNat]! <<< 5))%bins
    two := two.push h2[k2]!
    three := three.push (h3.getD k3 0)
    long := long.push h4[k4]!
    h2 := h2.set! k2 (i+1)
    h3 := h3.insert k3 (i+1)
    h4 := h4.set! k4 (i+1)
  return ⟨two, three, long⟩

private def matchLen (a : Array UInt8) (pos dist cap : Nat) : Nat := Id.run do
  for k in [:cap] do
    if a[pos+k]! != a[pos-dist+k]! then return k
  return cap

structure Match where
  len : Nat := 0
  val : Nat := 0
  deriving Inhabited

private def priorMatches (a : Array UInt8) (links : Links)
    (pos window cap depth : Nat) : Array Match := Id.run do
  let mut link := links.long[pos]?.getD 0
  let mut best : Match := {}
  let mut candidates := #[]
  if cap < 4 then return candidates
  for k in [:2] do
    let q := if k = 0 then links.two[pos]! else links.three[pos]!
    if q != 0 && pos+1-q ≤ window then
      let dist := pos+1-q
      let n := matchLen a pos dist cap
      if n ≥ 2+k && n > best.len then
        best := ⟨n,dist⟩
        candidates := candidates.push best
        if n = cap then return candidates
  for _ in [:depth] do
    if link = 0 then break
    let atPos := link - 1
    let d := pos - atPos
    if d > window then break
    if a[atPos + best.len]! == a[pos + best.len]! then
      let len := matchLen a pos d cap
      if len ≥ 4 && len > best.len then
        best := ⟨len, d⟩
        candidates := candidates.push best
        if len = cap then break
    link := links.long[atPos]!
  return candidates

private def previousMatch (a : Array UInt8) (links : Links)
    (pos window cap depth : Nat) : Match :=
  (priorMatches a links pos window cap depth).back?.getD {}

private def repeatMatch (a : Array UInt8) (h : History) (pos window cap : Nat) : Match := Id.run do
  let mut best : Match := {}
  for idx in [:4] do
    let d := h.repDist idx
    if d ≤ window then
      let n := matchLen a pos d cap
      if n > best.len then best := ⟨n, idx⟩
      if n = cap then break
  return best

def selectToken (a : Array UInt8) (links : Links) (h : History)
    (pos window stop level : Nat) : Token := Id.run do
  let lit := Token.lit a[pos]!
  let cap := min 273 (stop-pos)
  let fast := level < 4
  let short := !fast && h.d0 ≤ window && a[pos]! == a[pos-h.d0]!
  let fallback := if short then Token.rep 0 1 else lit
  if cap < 2 then return fallback
  let nice := if fast then (if level = 0 then 128 else 273) else (if level = 4 then 16 else if level = 5 then 32 else 64)
  let depth := if fast then 4 <<< level else 64
  let rep := repeatMatch a h pos window cap
  if rep.len ≥ nice then return .rep rep.val rep.len
  let m := previousMatch a links pos window cap depth
  if m.len ≥ nice then return .copy m.len (m.val-1)
  if rep.len ≥ 2 && (rep.len + 1 ≥ m.len || (m.val > 512 && rep.len+2 ≥ m.len) ||
      (m.val > 32768 && rep.len+3 ≥ m.len)) then return .rep rep.val rep.len
  if m.len < 2 || (m.len = 2 && m.val > 128 && fast) then return fallback
  if m.len < cap then
    let nextCap := min 273 (stop-pos-1)
    let next := previousMatch a links (pos+1) (window+1) nextCap depth
    if (next.len ≥ m.len && next.val < m.val) ||
        (next.len = m.len+1 && next.val-1 < 128*m.val) || next.len > m.len+1 ||
        (next.len ≥ 2 && next.len+1 ≥ m.len && m.val-1 ≥ 128*next.val) then
      return fallback
    let nextRep := repeatMatch a h (pos+1) (window+1) (min nextCap (max 2 (m.len-1)))
    if nextRep.len ≥ max 2 (m.len-1) then return fallback
  return .copy m.len (m.val-1)

-- Approximate binary coding costs in sixteenths of a bit. Fractional
-- logarithms are evaluated by fixed-point squaring, without floating point.
private def priceBins : Array Nat := Id.run do
  let mut t := #[]
  for i in [:128] do
    let v := i*16+8
    let k := v.log2
    let mut x := v <<< (16-k)
    let mut frac := 0
    for _ in [:5] do
      x := (x*x) >>> 16
      frac := frac*2
      if x ≥ 131072 then
        x := x >>> 1
        frac := frac+1
    t := t.push (((11-k)*32-frac+1)/2)
  return t

private def bitCost (m : Models) (i b : Nat) : Nat :=
  let v := m[i]!
  priceBins[(if b = 0 then v else 2047-v) >>> 4]!

private def treeCost (m : Models) (base width val : Nat) (rev : Bool := false) : Nat := Id.run do
  let mut cost := 0
  let mut node := 1
  for i in [:width] do
    let b := (val >>> (if rev then i else width-1-i))%2
    cost := cost + bitCost m (base+node) b
    node := node*2+b
  return cost

private def lenCost (m : Models) (base ps n : Nat) : Nat :=
  if n < 10 then bitCost m base 0 + treeCost m (base+2+8*ps) 3 (n-2)
  else bitCost m base 1 +
    (if n < 18 then bitCost m (base+1) 0 + treeCost m (base+130+8*ps) 3 (n-10)
     else bitCost m (base+1) 1 + treeCost m (base+258) 8 (n-18))

private def copyCost (m distM : Models) (ps len code : Nat) : Nat :=
  let n := code.log2 - 1
  let slot := if code < 4 then code else 2*(n+1)+((code >>> n)%2)
  let extra := if slot < 4 then 0
    else if slot < 14 then treeCost distM (688+32*(slot-4)) n code true
    else 16*(n-4) + treeCost distM 1008 4 code true
  lenCost m 1024 ps len + treeCost distM (432+64*min (len-2) 3) 6 slot + extra

private def tokenCost (a : Array UInt8) (m distM : Models) (h : History) (origin pos : Nat)
    (tok : Token) : Nat := Id.run do
  let relPos := pos-origin
  let ps := relPos%4
  let s := h.state
  let ctx := 16*s+ps
  match tok with
  | .lit byte =>
    let val := byte.toNat
    let base := litBase {} relPos (backByte a pos 1 relPos)
    let refB := backByte a pos h.d0 relPos
    let mut same : Bool := s ≥ 7
    let mut cost := bitCost m ctx 0
    let mut node := 1
    for i in [:8] do
      let b := (val >>> (7-i))%2
      let r := (refB >>> (7-i))%2
      cost := cost + bitCost m (base+node+(if same then (r+1)*256 else 0)) b
      same := same && b == r
      node := 2*node+b
    return cost
  | .copy n d => return bitCost m ctx 1 + bitCost m (192+s) 0 + copyCost m distM ps n d
  | .rep i n =>
    let head := bitCost m ctx 1 + bitCost m (192+s) 1
    let group := if i = 0 then bitCost m (204+s) 0 + bitCost m (240+ctx) (if n = 1 then 0 else 1)
      else bitCost m (204+s) 1 + (if i = 1 then bitCost m (216+s) 0
        else bitCost m (216+s) 1 + bitCost m (228+s) (i-2))
    return head + group + (if n = 1 then 0 else lenCost m 1538 ps n)

private structure Route where
  price : Nat := 0x3fffffff
  prev : Nat := 0
  tok : Token := .lit 0
  hist : History := {}
  deriving Inhabited

private def offer (routes : Array Route) (a : Array UInt8) (m distM : Models)
    (origin start j : Nat) (r : Route) (tok : Token) : Array Route := Id.run do
  let cost := r.price + tokenCost a m distM r.hist origin (start+j) tok
  let k := j+tok.length
  let mut v := routes
  if k ≥ v.size then v := v ++ Array.replicate (k+1-v.size) ({ price := 0x3fffffff } : Route)
  if cost < v[k]!.price then
    v := v.set! k ⟨cost,j,tok,tok.advance r.hist⟩
  return v

-- Search paths up to the end of the currently reachable matches. States
-- retain the four repeat distances of their cheapest path. Long matches
-- bypass the search, so long uniform runs don't expand quadratically.
private def normalPlan (a : Array UInt8) (links : Links) (m distM : Models) (h : History)
    (origin start stop window level : Nat) : List Token := Id.run do
  let nice := if level = 4 then 16 else if level = 5 then 32 else 64
  let horizon := min (stop-start) 4095
  let mut routes : Array Route := #[{ price := 0, hist := h }]
  let mut goal := 0
  for j in [:horizon] do
    if j > 0 && j+1 ≥ routes.size then break
    let r := routes[j]!
    let i := start+j
    let cap := min (horizon-j) 273
    let win := min window (i-origin)
    let alts := priorMatches a links i win cap (16+nice/2)
    let longest := alts.back?.getD {}
    let rep := repeatMatch a r.hist i win cap
    if rep.len ≥ nice || longest.len ≥ nice then
      if j > 0 then
        goal := j
        break
      if rep.len ≥ nice then return [.rep rep.val rep.len]
      return [.copy longest.len (longest.val-1)]
    let lit := Token.lit a[i]!
    routes := offer routes a m distM origin start j r lit
    for q in [:4] do
      let dist := r.hist.repDist q
      if dist ≤ win then
        let n := matchLen a i dist cap
        if q = 0 && n > 0 then routes := offer routes a m distM origin start j r (.rep 0 1)
        for len in [2:n+1] do routes := offer routes a m distM origin start j r (.rep q len)
    let mut last := 1
    for cand in alts do
      for len in [last+1:cand.len+1] do
        routes := offer routes a m distM origin start j r (.copy len (cand.val-1))
      last := cand.len
    goal := routes.size-1
  let mut path := []
  for _ in [:goal] do
    if goal = 0 then break
    let r := routes[goal]!
    path := r.tok :: path
    goal := r.prev
  return path

-- Each emitted piece has a new range interval. The XZ encoder can choose
-- to store a piece verbatim instead; LZMA-Alone always includes the marker.
def encodePiece (a : Array UInt8) (links : Links) (start stop level dictSize : Nat)
    (marker : Bool) : Array UInt8 × Nat := Id.run do
  let p : Props := {}
  let mut wr : Writer := { model := initModels p }
  let mut h : History := {}
  let mut i := start
  let mut pending : List Token := []
  -- Refresh the distance-price snapshot less often than literal/length
  -- prices; planning remains stable across nearby match alternatives.
  let mut distM := wr.model
  let mut copies := 0
  for _ in [start:stop] do
    if i ≥ stop || (!marker && wr.bytes.size + wr.count ≥ 65504) then break
    let pos := i - start
    if pending.isEmpty && level ≥ 4 then pending := normalPlan a links wr.model distM h start i stop dictSize level
    let t := match pending with
      | hd :: _ => hd
      | [] => selectToken a links h i (min dictSize pos) stop level
    pending := pending.tail
    wr := ((writeToken p h pos (backByte a i 1 pos) (backByte a i h.d0 pos) t).run wr).2
    if level ≥ 4 then
      match t with
      | .copy .. =>
        copies := copies+1
        if copies = 128 then
          distM := wr.model
          copies := 0
      | _ => pure ()
    h := t.advance h
    i := i + t.length
  if marker then
    wr := ((writeToken p h (i-start) 0 0 (.copy 2 0xffffffff)).run wr).2
  return (finish wr, i)

end Ztool.LzPayload

import Stk.Types
import Std.Data.HashMap.Basic
namespace Stk.Signals
open Stk.Types

private def octets (s : String) : ByteArray := (s.toList.map fun c => c.toNat.toUInt8).toByteArray

private def intArg (o : Opts) (k : Char) (d : Int) : Int :=
  let n := max (-9223372036854775808) (min 9223372036854775807 (atoi (o.val k (toString d))))
  (n + 2147483648) % 4294967296 - 2147483648

private def roundedQuot (num den : Nat) : Nat :=
  let q := num / den
  let r := 2*(num % den)
  if r > den || (r == den && q % 2 == 1) then q+1 else q

-- Convert m * 2^e to binary64, retaining gradual underflow for hex floats.
private def binaryFloat (m : Nat) (e : Int) : Float :=
  if m == 0 then 0 else
    let h := Int.ofNat m.log2 + e
    if h > 1023 then Float.ofBits 0x7ff0000000000000
    else if h < -1075 then 0 else
      let unit := max (h-52) (-1074)
      let shift := e-unit
      let q := if shift ≥ 0 then m <<< shift.toNat else roundedQuot m (2^shift.natAbs)
      let (q,u) := if q ≥ 2^53 then (q/2,unit+1) else (q,unit)
      let bits := if q < 2^52 then q else (u+1075).toNat * 2^52 + (q-2^52)
      Float.ofBits (UInt64.ofNat bits)

private def digitCode (c : Char) : Nat :=
  if c.isDigit then c.toNat-48
  else if 'a' ≤ c.toLower && c.toLower ≤ 'f' then c.toLower.toNat-97+10
  else 16

-- Parse the numeric prefix as with atof. An incomplete exponent is ignored.
private def floatArg (s : String) : Float := Id.run do
  let cs := s.toList.dropWhile Char.isWhitespace
  let neg := cs.head? == some '-'
  let ds := if neg || cs.head? == some '+' then cs.drop 1 else cs
  let tag := (String.ofList (ds.take 3)).toLower
  if tag == "inf" then return Float.ofBits (if neg then 0xfff0000000000000 else 0x7ff0000000000000)
  if tag == "nan" then return Float.ofBits (if neg then 0xfff8000000000000 else 0x7ff8000000000000)
  let hex := ds.head? == some '0' && ((ds.drop 1).head?.map Char.toLower == some 'x')
  let ds := if hex then ds.drop 2 else ds
  let base := if hex then 16 else 10
  let digit := fun c => decide (digitCode c < base)
  let whole := ds.takeWhile digit
  let rest := ds.drop whole.length
  let dot := rest.head? == some '.'
  let frac := if dot then (rest.drop 1).takeWhile digit else []
  let tail := if dot then rest.drop (frac.length+1) else rest
  if !hex && whole.isEmpty && frac.isEmpty then return 0
  let exp := match tail with
    | t::u::xs => if t.toLower == (if hex then 'p' else 'e') && !u.isWhitespace
                  then atoi (String.ofList (u::xs)) else 0
    | _ => 0
  let m := (whole ++ frac).foldl (fun a c => base*a + digitCode c) 0
  let e := exp - Int.ofNat frac.length
  let v := if hex then binaryFloat m (exp - Int.ofNat (4*frac.length))
    else if m == 0 then 0
    else if e > 400 then Float.ofBits 0x7ff0000000000000
    else if -e > Int.ofNat (whole.length + frac.length + 400) then 0
    else OfScientific.ofScientific m (e < 0) e.natAbs
  return if neg then -v else v

-- Fixed decimal places with round-to-nearest, ties to even. Reading the
-- significand avoids introducing a second rounding before formatting help.
private def fixed (raw : String) (v : Float) (places : Nat) : String :=
  let bits := v.toBits.toNat
  let e := bits / 2^52 % 2048
  let frac := bits % 2^52
  let nanNeg := e == 2047 && frac != 0 && (raw.toList.dropWhile Char.isWhitespace).head? == some '-'
  let sign := if nanNeg || bits ≥ 2^63 then "-" else ""
  if e == 2047 then sign ++ (if frac == 0 then "inf" else "nan") else
    let m := if e == 0 then frac else 2^52 + frac
    let e := max 1 e
    let base := 10^places
    let num := m * base * 2^(e-1075)
    let den := 2^(1075-e)
    let z := roundedQuot num den
    let tail := toString (z % base)
    sign ++ toString (z/base) ++ "." ++ String.ofList (List.replicate (places-tail.length) '0') ++ tail

private def lowerByte (c : UInt8) : Nat := c.toNat ||| 32

-- Four DNA symbols, plus a sentinel for non-ACGT. Coordinates count bytes.
private def base4 (c : UInt8) : Nat :=
  match lowerByte c with
  | 97 => 0 | 99 => 1 | 103 => 2 | 116 => 3 | _ => 4

private def region (name : String) (lo hi : Nat) : String :=
  s!"{name}\t{lo}\t{hi}\n"

private def gapRec (minLen : Nat) (r : Rec) : String := Id.run do
  let xs := (octets r.seq).data
  let mut lo := 0
  let mut s := ""
  for i in [:xs.size] do
    if base4 xs[i]! < 4 then
      if i > lo && i-lo ≥ minLen then s := s ++ region r.name lo i
      lo := i+1
  if xs.size > lo && xs.size-lo ≥ minLen then s := s ++ region r.name lo xs.size
  return s

private def targetBase (weak : Bool) (c : UInt8) : Bool :=
  let n := lowerByte c
  if weak then n == 97 || n == 116 || n == 119
  else n == 99 || n == 103 || n == 115

private structure Peak where
  lo : Nat := 0
  hi : Nat := 0
  count : Nat := 0
  restart : Bool := false

-- Follow the local score to its first drop below zero or beyond X-drop.
-- An exact zero can open a new start without increasing the peak score.
private def gcPeak (xs : Array Bool) (fromPos : Nat) (reward xdrop : Float) : Peak := Id.run do
  let mut lo := fromPos
  let mut hi := fromPos
  let mut n := 0
  let mut bestCount := 0
  let mut score : Float := 0
  let mut best : Float := 0
  for i in [fromPos:xs.size] do
    if xs[i]! then
      if score == 0 then
        lo := i
        n := 0
        bestCount := 0
      n := n+1
      score := score + reward
      if score > best then
        best := score
        hi := i+1
        bestCount := n
    else if score > 0 then
      score := score-1
      if score < 0 || best-score > xdrop then
        return ⟨lo, hi, bestCount, true⟩
  return ⟨lo, hi, bestCount, false⟩

private def gcLoop (xs : Array Bool) (name : String) (reward drop : Float) (minLen : Int) :
    Nat → Nat → String → String
  | 0, _, out => out
  | fuel+1, atPos, out =>
    let h := gcPeak xs atPos reward drop
    let out := if h.hi > atPos && Int.ofNat h.hi - Int.ofNat h.lo ≥ minLen then
        out ++ s!"{name}\t{h.lo}\t{h.hi}\t{h.count}\n"
      else out
    if h.restart && h.hi > atPos then gcLoop xs name reward drop minLen fuel h.hi out else out

private def gcRec (weak : Bool) (fraction xdrop : Float) (minLen : Int) (r : Rec) : String :=
  let reward := (1-fraction)/fraction
  if !(reward > 0) then "" else
    let xs := (octets r.seq).data.map (targetBase weak)
    gcLoop xs r.name reward xdrop minLen (xs.size+1) 0 ""

private def cutUnknown (b : UInt8) : Bool :=
  lowerByte b != 120 && ntMask (Char.ofNat b.toNat) == 15

-- Best scoring endpoint of an extension, scanning in either direction.
-- The first equal maximum is retained; zero is not a stopping score.
private def extendCut (xs : Array Bool) (fromPos : Nat) (penalty : Int) (forward : Bool) : Nat := Id.run do
  let mut point := fromPos
  let mut score : Int := 0
  let mut best : Int := 0
  for off in [:(if forward then xs.size-fromPos else fromPos)] do
    let i := if forward then fromPos+off else fromPos-off-1
    score := score + (if xs[i]! then 1 else -penalty)
    if score < 0 then break
    if score > best then
      point := if forward then i+1 else i
      best := score
  return point

private def wrappedSlice (xs : ByteArray) (lo hi : Nat) : String := Id.run do
  let mut text := ""
  for line in [:(hi-lo+59)/60] do
    let i := lo+60*line
    text := text ++ (String.ofList ((xs.extract i (min hi (i+60))).data.toList.map fun b => Char.ofNat b.toNat)) ++ "\n"
  return text

private def cutPart (name : String) (seq qual : ByteArray) (lo hi : Nat) : String :=
  if lo ≥ hi then "" else
    let fastq := qual.size != 0
    (if fastq then "@" else ">") ++ name ++ s!":{lo+1}-{hi}\n" ++ wrappedSlice seq lo hi ++
      (if fastq then "+\n\n" ++ wrappedSlice qual lo hi else "")

private def cutLoop (xs : Array Bool) (name : String) (seq qual : ByteArray)
    (minLen : Nat) (penalty : Int) (gaps : Bool) : Nat → Nat → Nat → String → String
  | 0, _, prev, out => if gaps then out else out ++ cutPart name seq qual prev xs.size
  | fuel+1, pos, prev, out =>
    if pos ≥ xs.size then if gaps then out else out ++ cutPart name seq qual prev xs.size
    else if !xs[pos]! then cutLoop xs name seq qual minLen penalty gaps fuel (pos+1) prev out
    else
      let hi := extendCut xs pos penalty true
      let lo := extendCut xs hi penalty false
      let keep := hi-lo ≥ minLen
      let add := if !keep then ""
        else if gaps then (if lo > 0 then region name lo hi else "")
        else cutPart name seq qual prev lo
      cutLoop xs name seq qual minLen penalty gaps fuel (max hi (pos+1)) (if keep then hi else prev) (out ++ add)

private def cutRec (o : Opts) (r : Rec) : String :=
  let seq := (octets r.seq)
  let xs := seq.data.map cutUnknown
  cutLoop xs r.name seq (octets r.qual) (intArg o 'n' 1000).toNat (intArg o 'p' 10) (o.has 'g') (xs.size+1) 0 0 ""

private def gcUsage (o : Opts) (fraction xdrop : Float) (minLen : Int) : Result :=
  failure ((((usage "gc").replace "[0.60]" ("[" ++ fixed (o.val 'f') fraction 2 ++ "]")).replace
    "[20]" s!"[{minLen}]").replace "[10.0]" ("[" ++ fixed (o.val 'x') xdrop 1 ++ "]"))

private def cutUsage (o : Opts) : Result :=
  failure (((usage "cutN").replace "tract [1000]" s!"tract [{intArg o 'n' 1000}]").replace "non-N [10]" s!"non-N [{intArg o 'p' 10}]")

private def applyRecs (cmd : String) (o : Opts) (fs : Inputs) (f : Rec → String) : Result :=
  match fs.get o.path with
  | none => openFail cmd
  | some s => {out := String.join ((records s).map f)}

private structure Motif where
  len : Nat
  mask : UInt64
  rotations : Std.HashMap UInt64 Unit

-- A rolling two-bit word represents each cyclic phase of the motif.
private def makeMotif (bs : Array Nat) : Motif := Id.run do
  let mask : UInt64 := (1 <<< UInt64.ofNat (2*(bs.size%32))) - 1
  let keyMask : UInt64 := if bs.size < 32 then mask else 0xffffffffffffffff
  let mut code : UInt64 := 0
  for b in bs do
    code := ((code <<< 2) ||| UInt64.ofNat b) &&& keyMask
  let mut table : Std.HashMap UInt64 Unit := {}
  for b in bs do
    table := table.insert code ()
    code := ((code <<< 2) ||| UInt64.ofNat b) &&& keyMask
  return ⟨bs.size, mask, table⟩

private structure TeloHit where
  best : Int
  span : Nat
  trace : String

-- At the left end scoring starts after consuming the motif width. At the
-- right end the first complete window already scores. Trace values precede
-- each update and the first strictly higher score fixes an endpoint.
private def teloScan (m : Motif) (xs : Array Nat) (name : String)
    (penalty drop : Int) (right debug : Bool) (limit : Nat) : TeloHit := Id.run do
  let tag := if right then "Q" else "P"
  let mut good := 0
  let mut word : UInt64 := 0
  let mut score : Int := 0
  let mut best : Int := 0
  let mut span := 0
  let mut trace := ""
  for off in [:limit] do
    let j := if right then off+1 else off
    if debug then trace := trace ++ s!"{tag}\t{name}\t{j}\t{score}\t{best}\n"
    let pos := if right then xs.size-off-1 else off
    let b := xs[pos]!
    if b < 4 then
      let digit := if right then 3-b else b
      word := ((word <<< 2) ||| UInt64.ofNat digit) &&& m.mask
      good := min m.len (good+1)
    else
      word := 0
      good := 0
    if j ≥ m.len then
      let hit := good ≥ m.len && m.rotations.contains word
      score := score + (if hit then 1 else -penalty)
    if score > best then
      best := score
      span := off+1
    else if best - score > drop then break
  return ⟨best,span,trace⟩

private def teloUsage (motif : String) (p d s : Int) : Result :=
  failure (s!"Usage: seqtk telo [options] <in.fq>\nOptions:\n  -m STR     motif [{motif}]\n  -p INT     penalty [{p}]\n  -d INT     max drop [{d}]\n  -s INT     min score [{s}]\n  -P         print scoring\n")

private def runTelo (o : Opts) (fs : Inputs) : Result := Id.run do
  let motif := o.val 'm' "CCCTAA"
  let p := Int.ofNat (intArg o 'p' 1).natAbs
  let d := intArg o 'd' 2000
  let s := intArg o 's' 300
  if o.pos.isEmpty && fs.tty then return teloUsage motif p d s
  let bases := (octets motif).data.map base4
  if bases.contains 4 then
    return { code := 134, err := "executable: seqtk.c:2005: stk_telo: Assertion `c >= 1 && c <= 4' failed.\n" }
  let some data := fs.get o.path | return openFail "telo"
  let m := makeMotif bases
  let debug := o.has 'P'
  let mut total := 0
  let mut covered := 0
  let mut out := ""
  for r in records data do
    let xs := (octets r.seq).data.map base4
    let n := xs.size
    total := total+n
    let lhit := teloScan m xs r.name p d false debug n
    let llen := if lhit.best ≥ s then lhit.span else 0
    let rhit := teloScan m xs r.name p d true debug (n-llen)
    let rlen := if rhit.span == 0 then n+1 else rhit.span
    covered := covered + llen + (if rhit.best ≥ s then rlen else 0)
    if debug then
      out := out ++ lhit.trace ++ rhit.trace
    else
      if lhit.best ≥ s then out := out ++ s!"{r.name}\t0\t{llen}\t{n}\n"
      if rhit.best ≥ s then out := out ++ s!"{r.name}\t{Int.ofNat n-Int.ofNat rlen}\t{n}\t{n}\n"
  return {out, err := s!"{covered}\t{total}\n"}

def run (cmd : String) (o : Opts) (fs : Inputs) : Result :=
  match cmd with
  | "gc" =>
    -- The built-in threshold is the single-precision constant promoted to double.
    let frac := if o.has 'f' then floatArg (o.val 'f') else (0.6 : Float32).toFloat
    let drop := floatArg (o.val 'x' "10")
    let minLen := intArg o 'l' 20
    if o.pos.isEmpty then gcUsage o frac drop minLen else
      applyRecs cmd o fs (gcRec (o.has 'w') frac drop minLen)
  | "gap" =>
    if o.pos.isEmpty then
      if o.flags.isEmpty && o.err.isEmpty then usageFail cmd else { code := 139 }
    else applyRecs cmd o fs (gapRec (intArg o 'l' 50).toNat)
  | "cutN" =>
    if !o.err.isEmpty then {code := 1}
    else if o.pos.isEmpty then cutUsage o
    else applyRecs cmd o fs (cutRec o)
  | "telo" => runTelo o fs
  | _ => usageFail cmd

end Stk.Signals

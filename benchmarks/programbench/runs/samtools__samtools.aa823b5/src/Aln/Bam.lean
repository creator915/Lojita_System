import LojitaCtx.Posix.Types
import Aln.Core
namespace Aln.Bam
open Aln.Core LojitaCtx.Posix

def magic : Bytes := [66, 65, 77, 1]
def le (w n : Nat) : Bytes := (List.range w).map fun i => UInt8.ofNat (n >>> (8*i))
def word (n : Nat) := le 4 n
def twos (w : Nat) (n : Int) := (n % ((1 : Int) <<< (8*w))).toNat
def signed (w n : Nat) : Int :=
  if n < 2^(8*w-1) then n else (n : Int) - 2^(8*w)

abbrev Reader := StateT Bytes Option

-- Counted fields cannot consume bytes outside the current frame.
def pull (n : Nat) : Reader Bytes := do
  let bs ← get
  let a := bs.take n
  guard (a.length == n)
  set (bs.drop n)
  return a

def getN (w : Nat) : Reader Nat := do
  return (← pull w).reverse.foldl (fun n b => n*256 + b.toNat) 0

def getZ : Reader String := do
  let a := (← get).takeWhile (· != 0)
  let _ ← pull (a.length+1)
  return str a

-- Round exact rationals to nearest, ties to even.
def rounded (n d : Nat) :=
  let q := n/d
  let r := 2*(n%d)
  if r > d || (r == d && q%2 == 1) then q+1 else q

def scaled (n d radix : Nat) (e : Int) :=
  rounded (n * radix^e.toNat) (d * radix^(-e).toNat)

def posInt (s : String) := int (if s.startsWith "+" then drop s 1 else s)

def floatBits (s : String) (p bias : Nat) : Nat := Id.run do
  let sign := if s.startsWith "-" then (2*bias+2) * 2^p else 0
  let a := (if s.startsWith "-" || s.startsWith "+" then drop s 1 else s).toLower
  let inf := sign + (2*bias+1)*2^p
  if a == "nan" then return inf + 2^(p-1)
  if a.startsWith "inf" then return inf
  let es := a.splitOn "e"
  let ds := (es.headD "").splitOn "."
  let f := ds[1]?.getD ""
  let n := nat (ds.headD "" ++ f)
  let e := posInt (es[1]?.getD "") - f.length
  if n == 0 || e < -(s.length : Int)-400 then return sign
  if e > 400 then return inf
  let x := n * 10^e.toNat
  let y := 10^(-e).toNat
  let k := (x.log2 : Int) - y.log2
  let k := if x * 2^(-k).toNat < y * 2^k.toNat then k-1 else k
  let k := max k (1-(bias : Int))
  if k > bias then return inf
  return sign + (k+bias-1).toNat * 2^p + scaled x y 2 ((p : Int)-k)

def noZeros (s : String) := String.ofList ((s.toList.reverse.dropWhile (· == '0')).reverse)

-- Six significant digits, switching to exponent notation as in %g.
def floatString (v p bias : Nat) : String := Id.run do
  let m := 2^p
  let u := v/m
  let sign := if u >= 2*bias+2 then "-" else ""
  let e := u%(2*bias+2)
  let f := v%m
  if e == 2*bias+1 then return sign ++ (if f == 0 then "inf" else "nan")
  if e == 0 && f == 0 then return sign ++ "0"
  let b := (max 1 e : Nat)
  let k := (b : Int)-bias-p
  let x := (f + if e == 0 then 0 else m) * 2^k.toNat
  let y := 2^(-k).toNat
  let i := ((toString x).length : Int)-(toString y).length
  let i := if x*10^(-i).toNat < y*10^i.toNat then i-1 else i
  let q := scaled x y 10 (5-i)
  let i := if q == 1000000 then i+1 else i
  let digits := toString (if q == 1000000 then 100000 else q)
  let exp := i < -4 || i >= 6
  let j := if exp then 1 else (i+1).toNat
  let a := if j == 0 then "0" else take digits j
  let f := noZeros (pad (if exp then 5 else (5-i).toNat) (drop digits j))
  return sign ++ a ++ (if f == "" then "" else "." ++ f) ++
    (if exp then (if i < 0 then "e-" else "e+") ++ pad 2 (toString i.natAbs) else "")

def width : Char → Nat
  | 'C' | 'c' => 1
  | 's' | 'S' => 2
  | 'i' | 'I' | 'f' => 4
  | 'd' => 8
  | _ => 0

def intType (i : Int) : Char :=
  if i >= 0 then (if i < 256 then 'C' else if i < 65536 then 'S' else 'I')
  else if i >= -128 then 'c' else if i >= -32768 then 's' else 'i'

def number (t : Char) (v : String) : Bytes :=
  let w := width t
  le w (if t == 'f' then floatBits v 23 127 else if t == 'd' then floatBits v 52 1023
    else twos w (posInt v))

def getNumber (t : Char) : Reader String := do
  let w := width t
  guard (w != 0)
  let n ← getN w
  if t == 'f' then return floatString n 23 127
  if t == 'd' then return floatString n 52 1023
  if "csi".contains t then return toString (signed w n)
  return toString n

def tagBytes (wideNM : Bool) (tag : String) : Bytes := Id.run do
  let k := bytes (take tag 2)
  let t := tag.toList[3]?.getD '?'
  let v := drop tag 5
  -- Fresh NM fields from calmd are stored as int32; parsed SAM integers use the shortest form.
  let t := if t == 'i' && !(wideNM && tag.startsWith "NM:") then intType (posInt v) else t
  let pre := k ++ [UInt8.ofNat t.toNat]
  if t == 'A' then return pre ++ [((bytes v).headD 0)]
  if t == 'Z' || t == 'H' then return pre ++ bytes v ++ [0]
  if t == 'B' then
    let vs := v.splitOn ","
    let sub := v.toList.headD 'i'
    return pre ++ [UInt8.ofNat sub.toNat] ++ word vs.tail.length ++ vs.tail.flatMap (number sub)
  if width t == 0 then return []
  return pre ++ number t v

def getTag : Reader String := do
  let k := str (← pull 2)
  let t := Char.ofNat (← getN 1)
  let pre := k ++ ":" ++ String.singleton t ++ ":"
  if t == 'A' then return pre ++ str (← pull 1)
  if t == 'Z' || t == 'H' then return pre ++ (← getZ)
  if t == 'B' then
    let sub := Char.ofNat (← getN 1)
    guard (width sub != 0)
    let n ← getN 4
    let mut v := pre.push sub
    for _ in [0:n] do
      v := v ++ "," ++ (← getNumber sub)
    return v
  let v ← getNumber t
  return if "cCsSiI".contains t then k ++ ":i:" ++ v else pre ++ v

def alphabet := "=ACMGRSVTWYHKDBN".toList
def operations := "MIDNSHP=XB".toList
def absent : Nat := 0xffffffff

def nibble (c : Char) : Nat :=
  if '0' ≤ c && c ≤ '3' then 1 <<< digit c
  else min 15 (alphabet.idxOf c.toUpper)

def pack (s : String) : Bytes := Id.run do
  if s == "*" then return []
  let mut hi := 0
  let mut odd := false
  let mut acc := []
  for c in s.toList do
    if odd then acc := UInt8.ofNat (hi + nibble c) :: acc
    else hi := nibble c * 16
    odd := !odd
  if odd then acc := UInt8.ofNat hi :: acc
  return acc.reverse

def unpack (n : Nat) (bs : Bytes) : String := Id.run do
  if n == 0 then return "*"
  let mut s := ""
  for b in bs do
    let v := b.toNat
    s := s.push (alphabet[v/16]?.getD 'N')
    if s.length < n then s := s.push (alphabet[v%16]?.getD 'N')
  return s

def cigarWord (op : Nat × Char) := 16*op.1 + operations.idxOf op.2

def cigarText (ops : List Nat) : Option String := do
  if ops.isEmpty then return "*"
  let mut s := ""
  for v in ops do
    let c ← operations[v%16]?
    s := (s ++ toString (v/16)).push c
  return s

-- Smallest containing bin, endpoints zero-based and inclusive.
def binOf (r : Rec) : Nat := Id.run do
  if r.pos == 0 then return 4680
  let a := r.pos-1
  let b := if r.has 4 then a else r.last-1
  for (shift, base) in [(14,4681),(17,585),(20,73),(23,9),(26,1)] do
    if (a >>> shift) == (b >>> shift) then return base + (a >>> shift)
  return 0

def refId (refs : Strs) (name : String) : Nat :=
  if name == "*" then absent else
  let i := refs.idxOf name
  if i < refs.length then i else absent

def coord (p : Nat) := word (if p == 0 then absent else p-1)

def frame (bs : Bytes) := word bs.length ++ bs

def encodeRec (refs : Strs) (wideNM : Bool) (r : Rec) : Bytes := Id.run do
  let name := bytes r.name ++ [0]
  let id := refId refs r.ref
  let mid := if r.mate == "=" then id else refId refs r.mate
  let n := r.len
  let ops := if r.cigar == "*" then [] else (cigarOps r.cigar).map cigarWord
  let long := ops.length > 65535
  let inlineOps := if long then [16*n+4,16*cigarLen r.cigar+3] else ops
  let cg := if long then bytes "CGBI" ++ word ops.length ++ ops.flatMap word else []
  let qual := if r.qual == "*" then List.replicate n (255 : UInt8)
    else (((bytes r.qual).take n).map (· - 33)).leftpad n 255
  let core := word id ++ coord r.pos ++ le 1 name.length ++ le 1 r.mq ++ le 2 (binOf r) ++
    le 2 inlineOps.length ++ le 2 r.flag ++ word n ++ word mid ++ coord r.mpos ++ word (twos 4 r.tlen)
  return frame (core ++ name ++ inlineOps.flatMap word ++ pack r.seq ++ qual ++ r.tags.flatMap (tagBytes wideNM) ++ cg)

def encode (s : Sam) (before : Option (List Rec) := none) : Bytes × Bytes :=
  let refs := if s.refs.isEmpty then refsOf s.header else s.refs
  let header := magic ++ frame (bytes (unlines s.header)) ++ word refs.length ++
    refs.flatMap fun (name,n) => frame (bytes name ++ [0]) ++ word n
  let record := encodeRec (refs.map Prod.fst)
  let data := match before with
    | some old =>
      if old.length == s.reads.length then
        (s.reads.zip old).flatMap fun (r,prev) => record (r.tag "NM" != prev.tag "NM") r
      else s.reads.flatMap (record true)
    | none => s.reads.flatMap (record false)
  (header, data)

def getName (n : Nat) : Reader String := do
  let bs ← pull n
  guard (bs.getLast? == some 0)
  return str (bs.takeWhile (· != 0))

def getHeader : Reader Sam := do
  guard ((← pull 4) == magic)
  let h ← pull (← getN 4)
  let count ← getN 4
  let mut refs := []
  for _ in [0:count] do
    let name ← getName (← getN 4)
    let len ← getN 4
    refs := (name,len) :: refs
  return {header := lines (str (h.takeWhile (· != 0))), refs := refs.reverse}

def getRef (refs : Array String) (i : Nat) : Reader String := do
  if i == absent then return "*"
  let some name := refs[i]? | failure
  return name

def getCoord : Reader Nat := do
  let x ← getN 4
  return if x == absent then 0 else x+1

def getRec (refs : Array String) : Reader Rec := do
  let id ← getN 4
  let ref ← getRef refs id
  let pos ← getCoord
  let nl ← getN 1
  let mq ← getN 1
  let _ ← pull 2
  let nc ← getN 2
  let flag ← getN 2
  let n ← getN 4
  let mid ← getN 4
  let mate ← getRef refs mid
  let mpos ← getCoord
  let tlen := signed 4 (← getN 4)
  let name ← getName nl
  let mut ops := []
  for _ in [0:nc] do
    ops := (← getN 4) :: ops
  let seq := unpack n (← pull ((n+1)/2))
  let qs ← pull n
  let qual := if qs.headD 255 == 255 then "*" else str (qs.map (· + 33))
  let mut tags := []
  let mut actual := ops.reverse
  -- A two-op placeholder can carry an oversized CIGAR in the CG array.
  let placeholder := nc == 2 && actual.head? == some (16*n+4) && (ops.headD 0)%16 == 3
  for _ in [0:(← get).length] do
    if (← get).isEmpty then break
    let tag ← getTag
    if placeholder && tag.startsWith "CG:B:I," then
      actual := ((drop tag 7).splitOn ",").map nat
    else tags := tag :: tags
  let some cigar := cigarText actual | failure
  let mate := if mid == id && id != absent then "=" else mate
  return {name,flag,ref,pos,mq,cigar,mate,mpos,tlen,seq,qual,tags := tags.reverse}

def getFrame : Reader Bytes := do pull (← getN 4)

-- On corruption keep complete preceding records; bad is one-based.
def decode (b : Bytes) : Sam := Id.run do
  let some (s, rest) := getHeader.run b | return {bad := 1}
  let refs := (s.refs.map Prod.fst).toArray
  let mut unread := rest
  let mut reads := []
  let mut bad := 0
  for i in [0:rest.length] do
    if unread.isEmpty then break
    let some (body,next) := getFrame.run unread | bad := i+1; break
    let some (r,[]) := (getRec refs).run body | bad := i+1; break
    reads := r :: reads
    unread := next
  return {s with reads := reads.reverse, bad}

end Aln.Bam

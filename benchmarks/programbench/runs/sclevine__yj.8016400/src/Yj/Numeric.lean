import Yj.Types
namespace Yj.Numeric
open Yj.Types

-- Exact ratios are used only while converting decimal literals. The intermediate
-- binary pair is the integer significand and (unbiased) power of two of binary64.
def scale (base : Nat) (power : Int) (n d : Nat) : Nat × Nat :=
  if power >= 0 then (n * base ^ power.toNat, d) else (n, d * base ^ power.natAbs)

def nearest (n d : Nat) : Nat :=
  let q := n / d
  let r := 2 * (n % d)
  if r > d || (r == d && q % 2 == 1) then q + 1 else q

def binary (n d : Nat) : Option (Nat × Int) := Id.run do
  let e0 : Int := (Int.ofNat n.log2) - d.log2
  let (x,y) := scale 2 (-e0) n d
  let e1 := if x < y then e0 - 1 else e0
  let p := max (-1074) (e1 - 52)
  let (x,y) := scale 2 (-p) n d
  let q := nearest x y
  let (q,p) := if q >= 9007199254740992 then (q / 2, p+1) else (q,p)
  if p > 971 then return none
  return some (q,p)

def decimalExp (n d : Nat) : Int :=
  let e := Int.ofNat (toString n).length - (toString d).length
  let (x,y) := scale 10 (-e) n d
  if x < y then e-1 else e

def shortest (m : Nat) (pow2 : Int) : String := Id.run do
  if m == 0 then return "0"
  let (num,den) := scale 2 (pow2 - 2) 1 1
  let center := 4*m*num
  let half := if m == 4503599627370496 && pow2 > -1074 then 1 else 2
  let lo := (4*m-half)*num
  let hi := (4*m+2)*num
  let even := m % 2 == 0
  let e := decimalExp center den
  for k in [:18] do
    let power := e - k
    let (nx,dx) := scale 10 (-power) 1 1
    let c := nearest (center*nx) (den*dx)
    let fits := fun cand =>
      let v := cand*den*dx
      (if even then v >= lo*nx else v > lo*nx) && (if even then v <= hi*nx else v < hi*nx)
    let c := if fits c then c else if fits (c+1) then c+1 else if fits (c-1) then c-1 else 0
    if c > 0 then return toString c ++ "e" ++ toString power
  return toString m

def round64 (s : String) : Option String := Id.run do
  let (sg,ds,ex) := decimalParts (s.replace "_" "")
  if ds == "0" || ex < -324 then return some (sg ++ "0")
  if ex > 308 then return none
  -- A binary64 midpoint has at most 768 significant decimal digits. A sticky
  -- digit past that boundary preserves which side of every midpoint we are on.
  let ds := if ds.length > 800 then String.ofList (ds.toList.take 800) ++ "1" else ds
  let m := ds.toNat?.getD 0
  let (n,d) := scale 10 (ex+1-ds.length) m 1
  if let some (b,p) := binary n d then return some (sg ++ shortest b p)
  return none

def rounded (s : String) : Val :=
  if special s then .float s else
  match round64 s with
  | some ds => .float ds
  | none => .str s

end Yj.Numeric

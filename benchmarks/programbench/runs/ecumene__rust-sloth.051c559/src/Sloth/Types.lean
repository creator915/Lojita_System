import LojitaCtx.Posix.Types
namespace Sloth.Types

structure Options where
  files : List String := []
  image : Bool := false
  plain : Bool := false
  parentYaw : Option String := none
  parentPitch : Option String := none
  parentRoll : Option String := none
  width : Option String := none
  height : Option String := none
  frames : Option String := none
  yaw : Option String := none
  pitch : Option String := none
  roll : Option String := none
  deriving Inhabited, Repr

structure Output where
  code : UInt32 := 0
  out : String := ""
  err : String := ""
  deriving Inhabited, Repr

structure Vec where
  x : Float
  y : Float
  z : Float
  deriving Inhabited, Repr

structure RGB where
  r : Nat
  g : Nat
  b : Nat
  deriving Inhabited, Repr, BEq

structure Tri where
  a : Vec
  b : Vec
  c : Vec
  color : RGB := ⟨255,255,0⟩
  normal : Option Vec := none
  deriving Inhabited, Repr

abbrev Mesh := Array Tri

structure Pixel where
  ch : Char := ' '
  color : RGB := ⟨0,0,0⟩
  deriving Inhabited, Repr, BEq

structure Panic where
  loc : String
  msg : String
  deriving Inhabited, Repr

-- Round the exact significand ratio directly to binary32. A binary64
-- intermediate can change which side of an f32 midpoint the text denotes.
private def binary32 (num den : Nat) : UInt32 := Id.run do
  let k := (num.log2 : Int) - (den.log2 : Int)
  let below := if k >= 0 then num < den * 2^k.toNat else num * 2^k.natAbs < den
  let power := if below then k-1 else k
  if power > 127 then return 0x7f800000
  let e := max (-126) power
  let shift := 23 - e
  let (a,b) := if shift >= 0 then (num * 2^shift.toNat, den) else (num, den * 2^shift.natAbs)
  let q := a/b
  let rem2 := (a%b)*2
  let m := if rem2 > b || (rem2 == b && q%2 == 1) then q+1 else q
  if m < 8388608 then return m.toUInt32
  let (e,m) := if m >= 16777216 then (e+1,m/2) else (e,m)
  if e > 127 then return 0x7f800000
  return ((e+127).toNat * 8388608 + (m-8388608)).toUInt32

def decimal (s : String) : Option Float := do
  let cs := s.toList
  let (neg, cs) := match cs with
    | '-' :: t => (true,t)
    | '+' :: t => (false,t)
    | _ => (false,cs)
  let lower := (String.ofList cs).toLower
  if lower == "nan" then return (0 / 0)
  if lower == "inf" || lower == "infinity" then return (if neg then -1 else 1) / 0
  let mant := cs.takeWhile (fun c => c != 'e' && c != 'E')
  let exp := cs.drop mant.length
  let parts := (String.ofList mant).splitOn "."
  let (before,after) ← match parts with
    | [a] => some (a,"")
    | [a,b] => some (a,b)
    | _ => none
  let digits := before ++ after
  let n ← digits.toNat?
  let e : Int ← match exp with
    | [] => some 0
    | _ :: '+' :: t => (String.ofList t).toNat?.map Int.ofNat
    | _ :: t => (String.ofList t).toInt?
  let power := e - Int.ofNat after.length
  let order := power + Int.ofNat ((digits.toList.dropWhile (· == '0')).length) - 1
  let bits := if n == 0 || order < -46 then (0 : UInt32)
    else if order > 38 then 0x7f800000
    else if power >= 0 then binary32 (n*10^power.toNat) 1
    else binary32 n (10^power.natAbs)
  return (Float32.ofBits (if neg then bits ||| 0x80000000 else bits)).toFloat

end Sloth.Types

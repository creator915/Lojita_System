import Std.Data.HashMap
namespace Tparse.Types

structure Options where
  all : Bool := false
  pass : Bool := false
  skip : Bool := false
  notests : Bool := false
  smallscreen : Bool := false
  slow : Int := 0
  sort : String := "name"
  nocolor : Bool := false
  format : String := "basic"
  file : String := ""
  follow : Bool := false
  followOutput : String := ""
  includeTimestamp : Bool := false
  progress : Bool := false
  compare : String := ""
  trimpath : String := ""
  followVerbose : Bool := false
  deriving Inhabited

structure Event where
  action : String := ""
  pkg : String := ""
  test : String := ""
  elapsed : Float := 0
  output : String := ""
  time : String := ""
  failedBuild : String := ""
  importPath : String := ""
  deriving Inhabited

structure TestResult where
  name : String := ""
  pkg : String := ""
  action : String := ""
  elapsed : Float := 0
  events : List Event := []
  deriving Inhabited

structure Package where
  key : String := ""
  name : String := ""
  action : String := ""
  elapsed : Float := 0
  coverage : String := ""
  cached : Bool := false
  noTest : String := ""
  tests : List TestResult := []
  passCount : Nat := 0
  failCount : Nat := 0
  skipCount : Nat := 0
  events : List Event := []
  compareDelta : String := ""
  buildProblem : String := ""
  deriving Inhabited

def repeatStr (s : String) (n : Nat) : String := String.join (List.replicate n s)

-- Round an IEEE double to fixed decimal places, including ties-to-even.
def fixed (x : Float) (places : Nat) : String := Id.run do
  let raw := x.toBits.toNat
  let exp := (raw / (2^52)) % 2048
  let mant := raw % (2^52) + (if exp == 0 then 0 else 2^52)
  let n := mant * 10^places * 2^(exp - 1075)
  let d := 2^(1075 - max exp 1)
  let q := n / d
  let r := n % d
  let rounded := q + (if r * 2 > d || (r * 2 == d && q % 2 == 1) then 1 else 0)
  let sign := if raw / 2^63 > 0 then "-" else ""
  let intPart := sign ++ toString (rounded / 10^places)
  if places == 0 then return intPart
  let frac := toString (rounded % 10^places)
  return intPart ++ "." ++ repeatStr "0" (places - frac.length) ++ frac

end Tparse.Types

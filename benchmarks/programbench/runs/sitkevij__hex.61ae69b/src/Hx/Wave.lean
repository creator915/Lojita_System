import Hx.Types
namespace Hx.Wave

def zeros (n : Nat) : String := String.ofList (List.replicate n '0')

-- Format the exact binary64 value, rounding ties to an even last digit.
def fixed (x : Float) (places : Nat) : String :=
  let bits := x.toBits.toNat
  let e := bits / 2^52
  let frac := bits % 2^52
  if bits == 0 then
    if places == 0 then "0" else "0." ++ zeros places
  else
    let mant := if e == 0 then frac else 2^52 + frac
    let k := 1075 - max e 1
    let p := min k places
    let d := 2^k
    let scale := 10^p
    let num := mant * scale
    let q := num / d
    let twice := 2 * (num % d)
    let v := if twice > d || (twice == d && q % 2 == 1) then q + 1 else q
    let whole := toString (v / scale)
    if places == 0 then whole
    else
      let tailDigits := toString (v % scale)
      whole ++ "." ++ zeros (p - tailDigits.length) ++ (if p == 0 then "" else tailDigits) ++ zeros (places - p)

def sample (n i places : Nat) : String :=
  let phase := i.toUInt64.toFloat / n.toUInt64.toFloat * Float.ofBits 0x3ff921fb54442d18
  fixed phase.sin places

def block (n i count places : Nat) : String := Id.run do
  let mut acc := ""
  for j in [i:i+count] do
    acc := acc ++ sample n j places ++ (if j % 10 == 9 then ",\n" else ",")
  return acc

end Hx.Wave

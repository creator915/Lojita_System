import Age.Types
namespace Age.CryptoX25519

open Age.Types

private def p : Nat := (1 <<< 255) - 19
private def mask255 : Nat := (1 <<< 255) - 1

@[inline] private def add (a b : Nat) : Nat := (a+b) % p
@[inline] private def sub (a b : Nat) : Nat := (a+p-b) % p
@[inline] private def mul (a b : Nat) : Nat := (a*b) % p
@[inline] private def sq (a : Nat) : Nat := mul a a

private def squareN : Nat → Nat → Nat
  | 0, x => x
  | n+1, x => squareN n (sq x)

-- Fixed addition chain for z^(p-2); maps a zero denominator to zero.
private def inv (z : Nat) : Nat :=
  let z2 := sq z
  let z9 := mul (squareN 2 z2) z
  let z11 := mul z2 z9
  let t5 := mul (sq z11) z9
  let t10 := mul (squareN 5 t5) t5
  let t20 := mul (squareN 10 t10) t10
  let t40 := mul (squareN 20 t20) t20
  let t50 := mul (squareN 10 t40) t10
  let t100 := mul (squareN 50 t50) t50
  let t200 := mul (squareN 100 t100) t100
  let t250 := mul (squareN 50 t200) t50
  mul (squareN 5 t250) z11

-- RFC 7748 Montgomery ladder, x/z coordinates. All coordinates are kept
-- reduced, so mask255 covers every bit in a conditional exchange. The
-- schedule is fixed; no constant-time guarantee is assumed of Lean Nat.
private def ladder (scalar u : Nat) : Nat := Id.run do
  let mut x2 := 1
  let mut z2 := 0
  let mut x3 := u
  let mut z3 := 1
  let mut prev := 0
  for j in [0:255] do
    let bit := (scalar >>> (254-j)) &&& 1
    let m := (prev ^^^ bit) * mask255
    let dx := (x2 ^^^ x3) &&& m
    let dz := (z2 ^^^ z3) &&& m
    let a := add (x2 ^^^ dx) (z2 ^^^ dz)
    let b := sub (x2 ^^^ dx) (z2 ^^^ dz)
    let c := add (x3 ^^^ dx) (z3 ^^^ dz)
    let d := sub (x3 ^^^ dx) (z3 ^^^ dz)
    let aa := sq a
    let bb := sq b
    let e := sub aa bb
    let da := mul d a
    let cb := mul c b
    x3 := sq (add da cb)
    z3 := mul u (sq (sub da cb))
    x2 := mul aa bb
    z2 := mul e (add aa (mul 121665 e))
    prev := bit
  let m := prev * mask255
  let x := x2 ^^^ ((x2 ^^^ x3) &&& m)
  let z := z2 ^^^ ((z2 ^^^ z3) &&& m)
  return mul x (inv z)

def x25519 (scalar u : Data) : Data :=
  if scalar.length != 32 || u.length != 32 then toLE 32 0 else
    let k := (natLE scalar &&& (mask255-7)) ||| (1 <<< 254)
    let x := (natLE u &&& mask255) % p
    toLE 32 (ladder k x)

end Age.CryptoX25519

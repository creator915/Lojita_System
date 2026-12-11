import Rg.RegexAst
import Rg.RegexChar
namespace Rg.RegexInput
open Rg.RegexAst Rg.RegexChar

abbrev Tape := Array UInt8
def invalid := 0x110000

def byte (a : Tape) (i : Nat) : Nat :=
  match a[i]? with | some b => b.toNat | none => invalid

private def cont (n : Nat) := between n 0x80 0xbf

-- Malformed or truncated UTF-8 takes one byte and never satisfies a Unicode atom.
def scalar (a : Tape) (i : Nat) : Nat × Nat :=
  let u := byte a i
  if u < 0x80 then (u,1)
  else if u < 0xc2 || u > 0xf4 then (invalid,1)
  else
    let v := byte a (i+1)
    if !cont v then (invalid,1)
    else if u < 0xe0 then ((u-0xc0)*64 + (v-128),2)
    else
      let w := byte a (i+2)
      if !cont w then (invalid,1)
      else if u < 0xf0 then
        let n := (u-0xe0)*4096 + (v-128)*64 + (w-128)
        if n < 0x800 || between n 0xd800 0xdfff then (invalid,1) else (n,3)
      else
        let x := byte a (i+3)
        let n := (u-0xf0)*262144 + (v-128)*4096 + (w-128)*64 + (x-128)
        if !cont x || n < 0x10000 || n > 0x10ffff then (invalid,1) else (n,4)

def fetch (a : Tape) (i : Nat) (uc : Bool) : Nat × Nat :=
  if uc then scalar a i else (byte a i,1)

private def back (a : Tape) : Nat → Nat → Nat
  | 0, i => i
  | k+1, i => if i > 0 && cont (byte a i) then back a k (i-1) else i

private def wordBefore (a : Tape) (i : Nat) (uc : Bool) : Bool :=
  if i == 0 then false
  else
    let n := byte a (i-1)
    if !uc || n < 128 then word false n
    else
      let j := back a 3 (i-1)
      let (c,w) := scalar a j
      c != invalid && j+w == i && word true c

private def leftValid (a : Tape) (i : Nat) : Bool :=
  if i == 0 || byte a (i-1) < 128 then true else
    let j := back a 3 (i-1)
    let (n,w) := scalar a j
    n != invalid && j+w == i

def allows (a : Tape) (i : Nat) : Guard → Bool
  | .first => i == 0
  | .last => i == a.size
  | .bol crlf delim => i == 0 || byte a (i-1) == delim ||
      (crlf && byte a (i-1) == 13 && byte a i != 10)
  | .eol crlf delim => i == a.size || (byte a i == delim &&
      (!crlf || i == 0 || byte a (i-1) != 13)) || (crlf && byte a i == 13)
  | .wordAt uc w =>
    let l := wordBefore a i uc
    let r := fun _ : Unit =>
      let n := (fetch a i uc).1
      n != invalid && word uc n
    match w with
    | .boundary => l != r ()
    | .nonboundary => l == r () && (!uc || (leftValid a i && (i == a.size || (scalar a i).1 != invalid)))
    | .start => !l && r ()
    | .stop => l && !r ()
    | .leftHalf => !l && (!uc || leftValid a i)
    | .rightHalf => !r () && (!uc || i == a.size || (scalar a i).1 != invalid)

end Rg.RegexInput

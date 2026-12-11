import Xsv.Types
import LojitaCtx.Posix.Types
namespace Xsv.Text
open Xsv.Types LojitaCtx.Posix

def white (c : Char) : Bool :=
  let n := c.toNat
  (9 ≤ n && n ≤ 13) || n == 32 || n == 0x85 || n == 0xa0 || n == 0x1680 ||
    (0x2000 ≤ n && n ≤ 0x200a) || n == 0x2028 || n == 0x2029 || n == 0x202f ||
    n == 0x205f || n == 0x3000

def trimmed (f : Field) : Field :=
  if let some s := String.fromUTF8? f.toByteArray then
    b (String.ofList (((s.toList.dropWhile white).reverse.dropWhile white).reverse))
  else f

structure Utf where
  count : Nat := 0
  lo : UInt8 := 128
  hi : UInt8 := 191
  rev : Bytes := []
  destRev : Bytes := []

def replacement (xs : Bytes) : Bytes := 189 :: 191 :: 239 :: xs

def lead (out : Bytes) (c : UInt8) : Utf :=
  if c < 128 then {destRev := c::out}
  else if c < 194 || c > 244 then {destRev := replacement out}
  else
    {count := if c < 224 then 1 else if c < 240 then 2 else 3,
     lo := if c == 224 then 160 else if c == 240 then 144 else 128,
     hi := if c == 237 then 159 else if c == 244 then 143 else 191, rev := [c], destRev := out}

def accept (s : Utf) (c : UInt8) : Utf :=
  if s.count == 0 then lead s.destRev c
  else if c < s.lo || c > s.hi then lead (replacement s.destRev) c
  else if s.count == 1 then {destRev := (c::s.rev) ++ s.destRev}
  else {count := s.count-1, rev := c::s.rev, destRev := s.destRev}

def lossy (v : Field) : Field :=
  if String.fromUTF8? v.toByteArray |>.isSome then v
  else
    let res := v.foldl accept {}
    (if res.count == 0 then res.destRev else replacement res.destRev).reverse

end Xsv.Text

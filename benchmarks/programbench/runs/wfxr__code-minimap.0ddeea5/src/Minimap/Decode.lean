import Minimap.Types
namespace Minimap.Decode
open Minimap.Types

/-- State of an incremental UTF-8 decoder and line scanner. The byte column
    is in *decoded UTF-8*: each malformed subsequence costs three bytes in
    lossy mode. Only the endpoints of the inked run need to be retained. -/
structure Scan where
  lines : Array Span := #[]
  col : Nat := 0
  ink : Span := none
  left : Nat := 0
  acc : Nat := 0
  width : Nat := 0
  lo : Nat := 128
  hi : Nat := 191
  failed : Bool := false
  deriving Inhabited

def white (u : Nat) : Bool :=
  (u >= 9 && u <= 13) || u == 32 || u == 133 || u == 160 ||
  u == 5760 || (u >= 8192 && u <= 8202) || u == 8232 || u == 8233 ||
  u == 8239 || u == 8287 || u == 12288

def Scan.endLine (s : Scan) : Scan :=
  {s with lines := s.lines.push s.ink, col := 0, ink := none}

def Scan.scalar (s : Scan) (u n : Nat) : Scan :=
  if u == 10 then s.endLine
  else
    let ink := if white u then s.ink
               else some ((s.ink.map Prod.fst).getD s.col, s.col)
    {s with col := s.col+n, ink}

def Scan.malformed (s : Scan) (strict : Bool) : Scan :=
  if strict then {s with failed := true, left := 0}
  else ({s with left := 0} : Scan).scalar 65533 3

def Scan.startByte (s : Scan) (strict : Bool) (v : Nat) : Scan :=
  if v < 128 then s.scalar v 1
  else if v < 194 || v > 244 then s.malformed strict
  else if v < 224 then
    {s with left := 1, acc := v - 192, width := 2, lo := 128, hi := 191}
  else if v < 240 then
    {s with left := 2, acc := v - 224, width := 3,
            lo := if v == 224 then 160 else 128, hi := if v == 237 then 159 else 191}
  else
    {s with left := 3, acc := v - 240, width := 4,
            lo := if v == 240 then 144 else 128, hi := if v == 244 then 143 else 191}

def Scan.pushByte (strict : Bool) (s : Scan) (b : UInt8) : Scan :=
  let v := b.toNat
  if s.failed then s
  else if s.left == 0 then s.startByte strict v
  else if v < s.lo || v > s.hi then
    let r := s.malformed strict
    if strict then r else r.startByte strict v
  else
    let u := s.acc * 64 + (v-128)
    if s.left == 1 then ({s with left := 0} : Scan).scalar u s.width
    else {s with left := s.left-1, acc := u, lo := 128, hi := 191}

def Scan.feed (s : Scan) (strict : Bool) (bytes : ByteArray) : Scan :=
  bytes.data.foldl (Scan.pushByte strict) s

/-- Decoding is independent of where the OS splits a read, including cuts
    in the middle of a malformed or unfinished multibyte character. -/
theorem Scan.feed_concat (s : Scan) (strict : Bool) (a b : Array UInt8) :
    s.feed strict ⟨a ++ b⟩ = (s.feed strict ⟨a⟩).feed strict ⟨b⟩ := by
  simp [Scan.feed, Array.foldl_append]

def Scan.finish (s : Scan) (strict : Bool) : Scan :=
  let r := if s.left != 0 then s.malformed strict else s
  if !r.failed && r.col != 0 then r.endLine else r

end Minimap.Decode

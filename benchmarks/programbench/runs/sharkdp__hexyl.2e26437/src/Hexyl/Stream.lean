import Hexyl.Types
namespace Hexyl.Stream

open Hexyl.Types

/-- A line printer shared by the streaming scheduler and the selected panel layout. -/
structure Rows where
  width : Nat
  heading : String
  dataLine : Nat → Bytes → String
  empty : String
  star : String
  finalPosition : Nat → String
  ending : String
  squeeze : Bool

/-- A short incomplete row is retained across reads. Only completed, homogeneous
    rows can begin or continue a run. -/
structure Dump where
  rows : Rows
  pos : Nat
  pendingRev : Bytes := []
  pendingSize : Nat := 0
  hasRows : Bool := false
  prevByte : Option UInt8 := none
  inRun : Bool := false

def completeRow (s : Dump) (row : Bytes) (out : String) : Dump × String :=
  let uniform := row.head?.bind fun b => if row.all (· == b) then some b else none
  let isRepeat := s.rows.squeeze && uniform.isSome && uniform == s.prevByte
  let line := if isRepeat then (if s.inRun then "" else s.rows.star) else s.rows.dataLine s.pos row
  ({s with pos := s.pos + s.rows.width, pendingRev := [], pendingSize := 0,
           hasRows := true, prevByte := uniform, inRun := isRepeat}, out ++ line)

def feedDump (s : Dump) (bs : Bytes) (out : String) : Dump × String :=
  match bs with
  | [] => (s, out)
  | b :: rest =>
    let buf := b :: s.pendingRev
    let n := s.pendingSize + 1
    if n >= s.rows.width then
      let (s', out') := completeRow s buf.reverse out
      feedDump s' rest out'
    else feedDump {s with pendingRev := buf, pendingSize := n} rest out

def finishDump (s : Dump) : String :=
  if !s.hasRows && s.pendingSize == 0 then s.rows.empty else
    let last := if s.pendingSize != 0 then s.rows.dataLine s.pos s.pendingRev.reverse
                else if s.inRun then s.rows.finalPosition s.pos else ""
    last ++ s.rows.ending

def identifier (file : String) : String :=
  let tail := (file.splitOn "/").getLast?.getD file
  String.ofList <| tail.toList.map fun c => if c.isAlphanum then c else '_'

def hexByte (b : UInt8) : String :=
  let n := b.toNat
  String.ofList [(n / 16).digitChar, (n % 16).digitChar]

def feedInclude (total : Nat) (bs : Bytes) (out : String) : Nat × String :=
  match bs with
  | [] => (total, out)
  | b :: more =>
    let sep := if total == 0 then "  " else if total % 12 == 0 then ",\n  " else ", "
    feedInclude (total+1) more (out ++ sep ++ "0x" ++ hexByte b)

inductive Printer where
  | dump (s : Dump)
  | cArray (name : Option String) (total : Nat)

def Printer.heading : Printer → String
  | .dump _ => ""
  | .cArray none _ => ""
  | .cArray (some name) _ => "unsigned char " ++ name ++ "[] = {\n"

def Printer.feed : Printer → Bytes → Printer × String
  | .dump s, bs =>
    let head := if !s.hasRows && s.pendingSize == 0 && !bs.isEmpty then s.rows.heading else ""
    let (s', out) := feedDump s bs head
    (.dump s', out)
  | .cArray name n, bs =>
    let (count, out) := feedInclude n bs ""
    (.cArray name count, out)

def Printer.finish : Printer → String
  | .dump s => finishDump s
  | .cArray none _ => "\n"
  | .cArray (some name) n => "\n};\nunsigned int " ++ name ++ "_len = " ++ toString n ++ ";\n"

/-- Consuming two fragments in sequence is the same fold as consuming their
    concatenation, including when the split falls inside a row or a squeezed run. -/
theorem feedDump_append (s : Dump) (xs ys : Bytes) (out : String) :
    feedDump s (xs ++ ys) out =
      let mid := feedDump s xs out
      feedDump mid.1 ys mid.2 := by
  induction xs generalizing s out with
  | nil => rfl
  | cons b xs ih =>
    by_cases h : s.pendingSize + 1 >= s.rows.width
    · cases eqn : completeRow s (b :: s.pendingRev).reverse out with
      | mk next acc => simpa only [List.cons_append, feedDump, h, if_true, eqn] using ih next acc
    · simpa only [List.cons_append, feedDump, h, if_false] using
        ih {s with pendingRev := b :: s.pendingRev, pendingSize := s.pendingSize + 1} out

theorem feedInclude_append (n : Nat) (xs ys : Bytes) (out : String) :
    feedInclude n (xs ++ ys) out =
      let mid := feedInclude n xs out
      feedInclude mid.1 ys mid.2 := by
  induction xs generalizing n out with
  | nil => rfl
  | cons b xs ih =>
    simp only [List.cons_append, feedInclude]
    apply ih

end Hexyl.Stream

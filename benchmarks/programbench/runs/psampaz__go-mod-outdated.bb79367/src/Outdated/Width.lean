import Outdated.WidthData
namespace Outdated.Width

private inductive Kind where
  | other | extend | spacing | zwj | pict | prepend | control | regional
  | l | v | t | lv | lvt
  deriving BEq

private def kind (n : Nat) : Kind :=
  if n < 32 then .control else if n < 127 then .other
  else if 0x1f1e6 ≤ n && n ≤ 0x1f1ff then .regional
  else if 0xac00 ≤ n && n ≤ 0xd7a3 then (if (n-0xac00)%28 == 0 then .lv else .lvt)
  else if (0x1100 ≤ n && n ≤ 0x115f) || (0xa960 ≤ n && n ≤ 0xa97c) then .l
  else if (0x1160 ≤ n && n ≤ 0x11a7) || (0xd7b0 ≤ n && n ≤ 0xd7c6) then .v
  else if (0x11a8 ≤ n && n ≤ 0x11ff) || (0xd7cb ≤ n && n ≤ 0xd7fb) then .t
  else match Outdated.WidthData.breakCode n with
    | 1 => .extend
    | 2 => .spacing
    | 3 => .zwj
    | 4 => .pict
    | 5 => .prepend
    | 6 => .control
    | _ => .other

private structure Cluster where
  prev : Kind := .control
  nonzero : Bool := false
  oddRI : Bool := false
  pictSuffix : Bool := false
  pictJoin : Bool := false

private def joins (s : Cluster) (k : Kind) : Bool :=
  if k == .control || s.prev == .control then false
  else match s.prev, k with
    | .l, .l | .l, .v | .l, .lv | .l, .lvt => true
    | .v, .v | .v, .t | .lv, .v | .lv, .t | .lvt, .t | .t, .t => true
    | .prepend, _ | _, .extend | _, .zwj | _, .spacing => true
    | _, .pict => s.pictJoin
    | .regional, .regional => s.oddRI
    | _, _ => false

-- ANSI color/erase sequences: an optional list of 1..3 digit decimal groups.
private def codeLen (cs : List Char) (taken digits : Nat) : Option Nat :=
  match cs with
  | [] => none
  | c :: tail =>
    if c == 'm' || c == 'K' || c == '|' then
      if taken == 0 || digits != 0 then some (taken+1) else none
    else if c.isDigit && digits < 3 then codeLen tail (taken+1) (digits+1)
    else if c == ';' && digits > 0 then codeLen tail (taken+1) 0
    else none

private def skipAnsi (c : Char) (cs : List Char) : Option Nat :=
  if c.toNat != 27 then none else
  match cs with
  | '[' :: rest => (codeLen rest 0 0).map (·+1)
  | _ => none

/-- Width of a grapheme cluster is the first nonzero rune width within it. -/
private def measure (ansi : Bool) (cs : List Char) (skip : Nat) (s : Cluster) (acc : Nat) : Nat :=
  match cs with
  | [] => acc
  | c :: tail =>
    match skip with
    | i+1 => measure ansi tail i s acc
    | 0 =>
      if let some n := if ansi then skipAnsi c tail else none then
        measure ansi tail n s acc
      else
        let k := kind c.toNat
        let used := joins s k && s.nonzero
        let w := if used then 0 else Outdated.WidthData.runeWidth c.toNat
        let next : Cluster := {
          prev := k
          nonzero := used || w != 0
          oddRI := k == .regional && !s.oddRI
          pictSuffix := k == .pict || (k == .extend && s.pictSuffix)
          pictJoin := k == .zwj && s.pictSuffix }
        measure ansi tail 0 next (acc+w)
termination_by structural cs

def visible (s : String) : Nat := measure true s.toList 0 {} 0

def raw (s : String) : Nat := measure false s.toList 0 {} 0

end Outdated.Width

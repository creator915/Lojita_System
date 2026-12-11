import Harden.Types
import Harden.Atoms
namespace Harden.Cond
open Harden.Types

private def operandStart (d : Input) (j endByte : Nat) : Bool :=
  let c := atN d j
  if c == endByte then false
  else if c == 34 || c == 39 || c == 96 || c == 92 then true
  else c == 36 && (let b := atN d (j+1)
    ident b || [123,40,42,64,35,63,36,33,45,39].contains b)

private def rhsAt (d : Input) (j : Nat) : Option Nat :=
  if startsAt d j " = x" then some (j+3)
  else if startsAt d j " == x" || startsAt d j " != x" then some (j+4)
  else none

private def boundary (n t : Nat) : Bool :=
  n ≤ 32 || n == t || [256,59,124,38,40,41,60,62,96].contains n

-- Consume only the special first operand and its operator. Subsequent bytes
-- (even a suffix in the same shell word) go through the ordinary args scanner.
def testCmd (d : Input) (atom : AtomParser) (i endByte : Nat) : Option Parsed := do
  let arg ← if startsAt d i "[ " then some (i+2)
            else if startsAt d i "test " then some (i+5) else none
  guard (atN d arg != 32)
  let cmd := seg d .command i arg
  if (startsAt d arg "-z " || startsAt d arg "-n ") && operandStart d (arg+3) endByte && Harden.Atoms.canStartOperand d (arg+3) 125 then
    let a := atom (arg+3) false endByte .plain
    let op := if atN d (arg+1) == 122 then " = \"\"" else " != \"\""
    let rem := if a.next == arg+3 && a.fault.isSome then seg d .plain arg (arg+3)
      else cut .plain (slice d arg (arg+3))
    let err := match a.fault with
      | some (.syntaxAt p w title expl _) =>
        some (.syntaxAt p w title expl (if a.next == arg+3 then arg else 0))
      | other => other
    return {a with fault := err, pieces := cmd :: rem :: (a.pieces ++ (if a.fault.isNone then [add .plain op] else []))}
  if atN d arg == 120 && operandStart d (arg+1) endByte then
    let lhs := atom (arg+1) false endByte .plain
    let sx := if lhs.fault.isSome && lhs.next == arg+1 then Style.command else Style.plain
    let keepX := {lhs with pieces := cmd :: seg d sx arg (arg+1) :: lhs.pieces}
    if lhs.fault.isSome then return keepX
    let some rhs := rhsAt d lhs.next | return keepX
    let j := rhs+1
    let pieces := cmd :: cut .plain (slice d arg (arg+1)) :: (lhs.pieces ++
      [seg d .plain lhs.next rhs, cut .plain (slice d rhs j)])
    return ⟨j, pieces ++ (if boundary (atN d j) endByte then [add .doubleQ "\"\""] else []), none⟩
  return ⟨arg, [cmd], none⟩

end Harden.Cond


import Tparse.Types
import Tparse.Model
namespace Tparse.Adjust

open Tparse.Types

-- Merge legacy preamble failures with the later structured package records.
def mergeFailed (pkgs : List Package) (failed : List (String × String)) : List Package :=
  failed.foldl (fun ps (key, label) =>
    if ps.any (fun p => p.key == key) then
      ps.map fun p =>
        if p.key != key then p else
          {p with name := key, action := if p.action.isEmpty then "fail" else p.action,
                  buildProblem := if p.events.any Tparse.Model.isPackageResult then "[]" else label}
    else {key, name := key, action := "fail", buildProblem := label} :: ps) pkgs

private def tenths (s : String) : Int :=
  let num := s.takeWhile (· != '%')
  let parts := num.toString.splitOn "."
  let units := (parts.headD "").toNat?.getD 0
  let frac := (((parts[1]?.getD "").take 1).toString.toNat?).getD 0
  Int.ofNat (10 * units + frac)

private def fmtDelta (v : Int) : String :=
  let sign := if v > 0 then "+" else if v < 0 then "-" else ""
  let n := v.natAbs
  sign ++ toString (n / 10) ++ "." ++ toString (n % 10) ++ "%"

def withDeltas (pkgs old : List Package) : List Package :=
  pkgs.map fun p =>
    if p.coverage.isEmpty then p else
      let diff := match old.find? (fun prev => prev.key == p.key) with
        | some prev => fmtDelta (tenths p.coverage - tenths prev.coverage)
        | none => "-"
      {p with compareDelta := " (" ++ diff ++ ")"}

end Tparse.Adjust

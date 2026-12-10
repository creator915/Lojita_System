import Outdated.Types
import Outdated.Decode
namespace Outdated.Report
open Outdated.Types Outdated.Decode

/-- Only rows which survive the filters need to live across input records.
    The timestamp diagnostic, like the table itself, is deferred until EOF. -/
structure Summary where
  rowsRev : List Row := []
  outdated : Bool := false
  missingUpdateTime : Bool := false
  deriving Inhabited

def collect (flags : Flags) (s : Summary) (m : Module) : Summary := Id.run do
  let .mk root up rep := m
  if root.main || (flags.direct && root.indirect) || (flags.update && up.isNone) then
    return s
  -- -update selects original records. Version reporting and the CI status
  -- instead use the effective module (the replacement, when present).
  let .mk actual change _ := rep.getD m
  let (newVersion, valid, missing) := match change with
    | none => ("", true, false)
    | some (.mk newer _ _) =>
      match actual.time, newer.time with
      | some _, none => (newer.version, false, true)
      | some t, some u => (newer.version, decide (t ≤ u), false)
      | _, _ => (newer.version, true, false)
  let row : Row := ⟨root.path, actual.version, newVersion, !root.indirect, valid⟩
  return ⟨row :: s.rowsRev, s.outdated || change.isSome, s.missingUpdateTime || missing⟩

theorem main_omitted (flags : Flags) (s : Summary) (root : Fields) (u r : Option Module) :
    collect flags s (.mk { root with main := true } u r) = s := by
  simp [collect]

theorem update_filter_uses_original (flags : Flags) (s : Summary) (root : Fields)
    (r : Option Module) :
    collect {flags with update := true} s (.mk root none r) = s := by
  simp [collect]

end Outdated.Report

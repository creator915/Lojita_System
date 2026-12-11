import LojitaCtx.Posix.Types
import Amber.Types
namespace Amber.Literal

open LojitaCtx.Posix
open Amber.Types

-- q is the length of the matched prefix of pat. On mismatch, retry
-- the same byte at the longest shorter border of that prefix.
private def advance (pat : Array UInt8) (tab : Array Nat) (c : UInt8) (q : Nat) : Nat :=
  if h : q < pat.size then
    if pat[q] == c then q + 1
    else if q = 0 then 0
    else
      let r := tab.getD (q - 1) 0
      if hr : r < q then advance pat tab c r else 0
  else 0
termination_by q
decreasing_by exact hr

-- tab[i] counts bytes in the longest proper border of pat[0..i].
-- Seed entry 0 separately: a single byte has no nonempty proper border.
private def buildTable (pat : Array UInt8) : Bytes → Nat → Array Nat → Array Nat
  | [], _, tab => tab
  | c :: cs, q, tab =>
    let r := advance pat tab c q
    buildTable pat cs r (tab.push r)

-- pos counts consumed input bytes. A full hit resets q to zero instead
-- of a suffix length: the next match may not reuse a byte of this one.
private def scan (pat : Array UInt8) (tab : Array Nat) (rep : Bytes) :
    Bytes → Nat → Nat → List Hit → List Hit
  | [], _, _, acc => acc.reverse
  | c :: cs, pos, q, acc =>
    let r := advance pat tab c q
    let hi := pos + 1
    if r = pat.size then
      scan pat tab rep cs hi 0 (⟨hi - pat.size, hi, rep⟩ :: acc)
    else
      scan pat tab rep cs hi r acc

/-- Leftmost non-overlapping half-open byte ranges. Literal replacements are
    payloads, not templates. Backend and scheduling options do not affect
    this result; file selection is the caller's responsibility. -/
def «matches» (o : Opts) (key rep data : Bytes) : List Hit :=
  let _ := o
  match key with
  | [] => []
  | first :: rest =>
    let pat := (first :: rest).toArray
    let tab := buildTable pat rest 0 ((Array.mkEmpty pat.size).push 0)
    scan pat tab rep data 0 0 []

theorem matches_empty_key (o : Opts) (rep data : Bytes) :
    «matches» o [] rep data = [] := rfl

theorem matches_options_irrel (o₁ o₂ : Opts) (key rep data : Bytes) :
    «matches» o₁ key rep data = «matches» o₂ key rep data := rfl

/-- The hits lie between floor and limit in list order. Each is a nonempty
    range of the given byte width and carries exactly the given replacement. -/
def WellFormed (width : Nat) (rep : Bytes) : Nat → Nat → List Hit → Prop
  | floor, limit, [] => floor ≤ limit
  | floor, limit, h :: hs =>
    floor ≤ h.lo ∧ h.lo < h.hi ∧ h.hi = h.lo + width ∧ h.replacement = rep ∧
      WellFormed width rep h.hi limit hs

private theorem advance_le (pat : Array UInt8) (tab : Array Nat) (c : UInt8) (q : Nat) :
    advance pat tab c q ≤ q + 1 := by
  induction q using Nat.strongRecOn with
  | ind q ih =>
    rw [advance]
    split
    · split
      · exact Nat.le_refl _
      · split
        · exact Nat.zero_le _
        · dsimp only
          split
          · rename_i hr
            exact Nat.le_trans (ih _ hr) (Nat.succ_le_succ (Nat.le_of_lt hr))
          · exact Nat.zero_le _
    · exact Nat.zero_le _

-- floor is the end of the last emitted match, or 0 at startup. Since
-- q bytes fit between floor and pos, any newly completed match starts
-- at/after floor. hprefix attaches the reversed accumulator to a valid tail.
private theorem scan_wf (pat : Array UInt8) (tab : Array Nat) (rep data : Bytes)
    (pos q : Nat) (acc : List Hit) (floor limit : Nat)
    (hw : 0 < pat.size) (hroom : floor + q ≤ pos) (hlim : pos + data.length ≤ limit)
    (hprefix : ∀ tail, WellFormed pat.size rep floor limit tail →
      WellFormed pat.size rep 0 limit (acc.reverse ++ tail)) :
    WellFormed pat.size rep 0 limit (scan pat tab rep data pos q acc) := by
  induction data generalizing pos q acc floor with
  | nil =>
    have hfit : floor ≤ limit := by
      simp only [List.length_nil, Nat.add_zero] at hlim
      omega
    simpa only [scan, List.append_nil] using hprefix [] hfit
  | cons c cs ih =>
    have hlim' : pos + 1 + cs.length ≤ limit := by
      simp only [List.length_cons] at hlim
      omega
    have hg := advance_le pat tab c q
    rw [scan]
    split
    · rename_i heq
      apply ih (floor := pos + 1)
      · omega
      · exact hlim'
      · intro tail ht
        simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
        apply hprefix
        dsimp only [WellFormed]
        exact ⟨by omega, by omega, by omega, rfl, ht⟩
    · apply ih (floor := floor)
      · omega
      · exact hlim'
      · exact hprefix

theorem matches_wellFormed (o : Opts) (key rep data : Bytes) :
    WellFormed key.length rep 0 data.length («matches» o key rep data) := by
  cases key with
  | nil => exact Nat.zero_le _
  | cons c cs =>
    let pat := (c :: cs).toArray
    let tab := buildTable pat cs 0 ((Array.mkEmpty pat.size).push 0)
    have hw : 0 < pat.size := by simp [pat]
    have h := scan_wf pat tab rep data 0 0 [] 0 data.length hw
      (Nat.le_refl 0) (by omega) (fun _ htail => htail)
    simpa only [tab, pat, List.size_toArray, «matches»] using h

end Amber.Literal

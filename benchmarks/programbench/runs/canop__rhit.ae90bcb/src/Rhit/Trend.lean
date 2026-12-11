import Rhit.Types
namespace Rhit.Trend

private def periodSums (daysBefore : Nat) (xs : List Nat) : Nat × Nat :=
  let (before, recent) := xs.splitAt daysBefore
  (before.sum, recent.sum)

-- Divide two positive masses, large ≥ small. Round outward at the arrow
-- boundaries: if (say) large = 3*small + 1, rounding both masses to Float
-- first could erase the extra byte and classify a double arrow as a single.
private def finiteFold (large small : Nat) : Float :=
  let units := (2 : Nat) ^ (52 - (large / small).log2)
  let ticks := (large * units + (small - 1)) / small
  let f := Float.ofScientific ticks false 0 / Float.ofScientific units false 0
  min f (Float.ofBits 0x7fefffffffffffff)  -- reserve infinity for appearance

/-- Recent share of the selected key divided by its earlier share. One is flat,
zero is disappearance, and positive infinity is appearance. Both input lists run
from oldest to newest. Eligibility uses hits even when the key is bytes. -/
def score (dailyValues : List Nat) (dailyTotals : List Nat) (hits : Nat) : Option Float :=
  let n := dailyTotals.length
  if hits < 10 || n < 2 || dailyValues.length != n then none
  else
    -- Only the two most recent daily bins form the comparison window.
    let cut := n - 2
    let (v₀, v₁) := periodSums cut dailyValues
    let (t₀, t₁) := periodSums cut dailyTotals
    -- (v₁ / t₁) / (v₀ / t₀). Cross-multiply as Nat before converting.
    let p := v₁ * t₀
    let q := v₀ * t₁
    some <| if p == q then 1.0  -- also neutral if a period has zero total mass
      else if q == 0 then 1.0 / 0.0
      else if p == 0 then 0.0
      else if q < p then finiteFold p q
      else 1.0 / finiteFold q p

/-- Empty text means no visible arrow, not necessarily an ineligible row. -/
def arrow (score : Option Float) : String :=
  match score with
  | none => ""
  | some r =>
    if r == 0.0 then "➘ ➘ ➘"
    else if r < 1.0 / 3.0 then "➘ ➘"
    else if r < 2.0 / 3.0 then "➘"
    else if r == 1.0 / 0.0 then "➚ ➚ ➚"
    else if r > 3.0 then "➚ ➚"
    else if r > 1.5 then "➚"
    else ""

end Rhit.Trend

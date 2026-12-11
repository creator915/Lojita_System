import LojitaCtx.Posix.Types
namespace Br.EncodeMath

def lg (x : Nat) : Float := if x == 0 then 0 else x.toFloat.log2

def xlog (n : Nat) : Float := n.toFloat * lg n

def entropy (hist : Array Nat) : Float :=
  xlog (hist.foldl (·+·) 0) - hist.foldl (fun sum c => sum + xlog c) 0

/-- Estimate the complete histogram cost, not just the entropy of its
    messages: simple trees have a fixed description cost, and longer
    trees need a run-coded description of their lengths. -/
def population (hist : Array Nat) : Float := Id.run do
  let mut syms := 0
  let mut total := 0
  let mut small := #[]
  for c in hist do
    if c == 0 then continue
    syms := syms+1
    total := total+c
    if syms ≤ 4 then small := small.push c
  if syms ≤ 1 then return 12
  if syms == 2 then return (20+total).toFloat
  if syms == 3 then return (28+total*2-small.foldl max 0).toFloat
  if syms == 4 then
    let s := small.qsort (· > ·)
    let sub := s[2]!+s[3]!
    return (37+total+sub+s[1]!+min sub s[0]!).toFloat
  let mut cost := 18.0+xlog total
  let logTotal := lg total
  let mut runs := Array.replicate 18 0
  let mut maxD := 1
  let mut zeros := 0
  for c in hist do
    if c == 0 then
      zeros := zeros+1
    else
      if zeros < 3 then runs := runs.modify 0 (·+zeros)
      else
        let k := (zeros-2).log2/3+1
        runs := runs.modify 17 (·+k)
        cost := cost+(3*k).toFloat
      zeros := 0
      let logC := lg c
      let d := min 15 (logTotal-logC+0.5).toUInt64.toNat
      runs := runs.modify d (·+1)
      maxD := max maxD d
      cost := cost - c.toFloat*logC
  return cost + (2*maxD).toFloat + max (runs.foldl (·+·) 0).toFloat (entropy runs)

end Br.EncodeMath


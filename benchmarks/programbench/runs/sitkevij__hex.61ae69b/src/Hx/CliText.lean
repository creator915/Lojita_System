import Hx.Types
namespace Hx.CliText

-- Match characters in a window, then count transpositions in reading order.
private def similarity (x y : String) : Float := Id.run do
  let a := x.toList
  let b := y.toList
  let n := a.length
  let k := b.length
  let radius := (max n k) / 2 - 1
  let targets := b.zipIdx
  let mut hits : List Char := []
  let mut used : List Nat := []
  for (c, i) in a.zipIdx do
    if let some (_, j) := targets.find? (fun (d, j) =>
        c == d && i - radius ≤ j && j ≤ i + radius && !used.contains j) then
      hits := c :: hits
      used := j :: used
  let m := hits.length
  if m == 0 then return 0
  let ordered := (targets.filter (fun (_, j) => used.contains j)).map Prod.fst
  let t := ((hits.reverse.zip ordered).filter (fun (c, d) => c != d)).length / 2
  let mf := m.toUInt64.toFloat
  return (mf / n.toUInt64.toFloat + mf / k.toUInt64.toFloat + (m-t).toUInt64.toFloat / mf) / 3

def closest {α : Type} (q : String) (xs : List α) (spell : α → String) : Option α := Id.run do
  let mut best : Float := 0.7
  let mut found := none
  for x in xs do
    let score := similarity q (spell x)
    if score > 0.7 && score ≥ best then
      found := some x
      best := score
  return found

private inductive AnsiState where
  | text | esc | intermediate | csi | osc | stringArg | stringEsc

-- Clap's plain-text diagnostics do not echo terminal formatting sequences.
def plain (s : String) : String := Id.run do
  let mut out := ""
  let mut st := AnsiState.text
  for c in s.toList do
    let n := c.toNat
    match st with
    | .osc | .stringArg =>
      if n == 27 then st := .stringEsc
      else if n == 7 || n == 24 || n == 26 then st := .text
    | .stringEsc => st := if c == '\\' then .text else .esc
    | .text =>
      if n == 27 then st := .esc
      else if (n ≥ 32 && n != 127) || n == 9 || n == 10 || n == 12 || n == 13 then out := out.push c
    | .esc =>
      if c == '[' then st := .csi
      else if c == ']' then st := .osc
      else if c == 'P' || c == 'X' || c == '^' || c == '_' then st := .stringArg
      else if n ≥ 32 && n ≤ 47 then st := .intermediate
      else
        if n == 9 || n == 10 || n == 12 || n == 13 then out := out.push c
        st := if n == 27 then .esc else .text
    | .intermediate | .csi =>
      if n == 27 then st := .esc
      else if n == 24 || n == 26 || (n ≥ 64 && n ≤ 126) then st := .text
      else if n == 9 || n == 10 || n == 12 || n == 13 then out := out.push c
  return out

end Hx.CliText

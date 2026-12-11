import Rhit.Types
import Rhit.Days
namespace Rhit.Hist

open Rhit.Types

private def roundEven (p q : Nat) : Nat :=
  let d := p / q
  let r := 2 * (p % q)
  if r > q || (r == q && d % 2 == 1) then d + 1 else d

private def scaled (n unit : Nat) (suffix : String) : String :=
  if 100 * n < 995 * unit then
    -- The printed tenth rounds the binary64 quotient, not the input decimal:
    -- e.g. 1.05 is stored just above the midpoint, whereas 1.25 is exact.
    let shift := if n < unit then 53 else if n < 2 * unit then 52
      else if n < 4 * unit then 51 else if n < 8 * unit then 50 else 49
    let denom := 2 ^ shift
    let tenths := roundEven (10 * roundEven (n * denom) unit) denom
    toString (tenths / 10) ++ "." ++ toString (tenths % 10) ++ suffix
  else
    toString (roundEven n unit) ++ suffix

/-- Compact decimal count used by the axes, totals, and summary. -/
def fmt (n : Nat) : String :=
  if n < 10_000 then toString n
  else if n < 999_500 then scaled n 1000 "K"
  else if n < 999_500_000 then scaled n 1_000_000 "M"
  else if n < 999_500_000_000 then scaled n 1_000_000_000 "G"
  else scaled n 1_000_000_000_000 "T"

private structure Counts where
  hits : Nat := 0
  bytes : Nat := 0
  deriving Inhabited

private def Counts.addHit (c : Counts) (h : Hit) : Counts :=
  ⟨c.hits + 1, c.bytes + h.bytes⟩

private abbrev Row := String × Counts

private def byDate (calendar hits : List Hit) : List Row :=
  (Rhit.Days.bins calendar hits).map fun bin =>
    (bin.date, ⟨bin.hitsRev.length, bin.hitsRev.foldl (fun n h => n + h.bytes) 0⟩)

private def byHour (hits : List Hit) : List Row :=
  let counts := hits.foldl (fun (a : Array Counts) h =>
    a.modify h.hour (fun v => v.addHit h)) (Array.replicate 24 {})
  counts.toList.zipIdx.map fun (v, i) => (toString i, v)

private def copies (n : Nat) (c : Char) : String := String.ofList (List.replicate n c)
private def spaces (n : Nat) : String := copies n ' '

private def fg (on : Bool) (color : String) (s : String) : String :=
  if on then "\x1b[38;5;" ++ color ++ "m" ++ s ++ "\x1b[39m" else s

private def heading (on : Bool) (s : String) : String :=
  if on then "\x1b[38;5;11m\x1b[1m" ++ s ++ "\x1b[0m" else s

private inductive Align | left | center | right

-- Style the text, not its padding (even for empty styled text).
private def cell (a : Align) (width : Nat) (style : String → String) (s : String) : String :=
  let extra := width - s.length
  let before := match a with | .left => 0 | .center => extra / 2 | .right => extra
  spaces before ++ style s ++ spaces (extra - before)

private def bar (width value ceiling : Nat) : String :=
  let eighths := if ceiling == 0 then 0 else (2 * width * 8 * value + ceiling) / (2 * ceiling)
  let tail := match eighths % 8 with
    | 0 => "" | 1 => "▏" | 2 => "▎" | 3 => "▍" | 4 => "▌" | 5 => "▋" | 6 => "▊" | _ => "▉"
  copies (eighths / 8) '█' ++ tail

private def rule (style : String → String) (w : List Nat) (left sep right : String) : String :=
  style left ++ String.intercalate (style sep) (w.map (fun n => style (copies n '─'))) ++
    style right ++ "\n"

private def render (c : Config) (hours : Bool) (rows : List Row) : String :=
  let byBytes := c.key == "bytes" || c.key == "b"
  let name := if hours then "hour" else "date"
  let wName := rows.foldl (fun n r => max n r.1.length) name.length
  let maxHits := rows.foldl (fun n r => max n r.2.hits) 0
  let maxBytes := rows.foldl (fun n r => max n r.2.bytes) 0
  let wHits := max 4 (fmt maxHits).length
  let wBytes := max 5 (fmt maxBytes).length
  let ceiling := if byBytes then maxBytes else maxHits
  let limit := fmt ceiling
  let wBar := max (2 + limit.length) (min 20 (c.width - (5 + wName + wHits + wBytes)))
  let widths := [wName, wHits, wBytes, wBar]
  let border := fg c.colored "239"
  let active := fg c.colored "204"
  let header := heading c.colored
  let row := fun (cols : List String) =>
    let v := border "│"
    v ++ String.intercalate v cols ++ v ++ "\n"
  let axis := "0" ++ spaces (wBar - 1 - limit.length) ++ limit
  let title := row [cell .center wName header name, cell .center wHits header "hits",
                    cell .center wBytes header "bytes", header axis]
  let body := rows.map fun (key, t) =>
    let val := if byBytes then t.bytes else t.hits
    row [cell .left wName id key,
         cell (if hours then .center else .right) wHits (if byBytes then id else active) (fmt t.hits),
         cell .right wBytes (if byBytes then active else id) (fmt t.bytes),
         cell .left wBar active (bar wBar val ceiling)]
  rule border widths "┌" "┬" "┐" ++ title ++ rule border widths "├" "┼" "┤" ++
    String.join body ++ rule border widths "└" "┴" "┘"

/-- Render one histogram, including its trailing line break but no report summary. -/
def renderOn (c : Config) (calendar hits : List Hit) (field : String) : String :=
  if field == "date" then render c false (byDate calendar hits)
  else if field == "time" then render c true (byHour hits)
  else ""

def renderField (c : Config) (hits : List Hit) (field : String) :=
  renderOn c hits hits field

end Rhit.Hist

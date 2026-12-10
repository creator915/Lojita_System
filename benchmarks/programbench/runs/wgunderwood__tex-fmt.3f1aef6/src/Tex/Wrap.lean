import Tex.Types
namespace Tex.Wrap

open Tex.Types

private structure Cut where
  afterChar : Nat
  inComment : Bool

private def wrapCharacter (s : String) : Option Char :=
  match s.toList with
  | [c] => some c
  | _ => none

private def isDelimiter (c : Char) : Bool := c == '|' || c == '+'

private def startsInline (c : Char) (tail : List Char) : Bool :=
  c == '\\' &&
    ("verb|".toList.isPrefixOf tail || "verb+".toList.isPrefixOf tail ||
     "mintinline".toList.isPrefixOf tail)

private inductive InlineMode where
  | looking | opening | closing | finished

-- Only the first recognized inline command on each wrapping pass is
-- shielded. A fresh pass on the remainder starts looking again.
private def shield (mode : InlineMode) (c : Char) (tail : List Char) : Bool × InlineMode :=
  match mode with
  | .looking =>
    if startsInline c tail then (true, .opening) else (false, .looking)
  | .opening => (true, if isDelimiter c then .closing else .opening)
  | .closing => (true, if isDelimiter c then .finished else .closing)
  | .finished => (false, .finished)

private structure Scan where
  col : Nat := 0
  seenText : Bool := false
  escaped : Bool := false
  comment : Bool := false
  mode : InlineMode := .looking
  best : Option Cut := none

/-- Choose the last eligible cut at or below the preferred width,
    or the first beyond it if the initial word does not fit. -/
private def missingClose (tail : List Char) : Bool := loop tail false
where
  loop : List Char → Bool → Bool
    | [], _ => true
    | c :: cs, seen => if isDelimiter c then (if seen then false else loop cs true) else loop cs seen

private def findCut (breaks : List Char) (preferred : Nat) : List Char → Scan → Except Unit (Option Cut)
  | [], st => .ok st.best
  | c :: tail, st =>
    if st.col >= preferred && st.best.isSome then .ok st.best else
    if (match st.mode with | .looking => startsInline c tail | _ => false) && missingClose tail then .error () else
    let (hidden, mode) := shield st.mode c tail
    let isBreak := !st.escaped && breaks.contains c
    let n := st.col + 1
    let eligible := !hidden && st.seenText && isBreak && !tail.isEmpty
    let here := some { afterChar := n, inComment := st.comment : Cut }
    if eligible && preferred < n then .ok (st.best.orElse (fun _ => here))
    else
      findCut breaks preferred tail {
        col := n, mode := mode, escaped := c == '\\'
        seenText := st.seenText || (!isBreak && c != '%')
        comment := st.comment || (c == '%' && !st.escaped)
        best := if eligible then here else st.best
      }

private def isSpace (c : Char) : Bool :=
  let n := c.toNat
  (9 ≤ n && n ≤ 13) || n == 32 || n == 133 || n == 160 || n == 5760 ||
    (8192 ≤ n && n ≤ 8202) || n == 8232 || n == 8233 || n == 8239 ||
    n == 8287 || n == 12288

private def noCut : WrapResult := { tried := true, warn := true }

private def finish (limit : Nat) (line first second : String) : WrapResult :=
  if first.utf8ByteSize < line.utf8ByteSize ∧ second.utf8ByteSize < line.utf8ByteSize then
    { tried := true, warn := first.utf8ByteSize > limit + 1, pieces := some (first, second) }
  else noCut

private theorem finish_smaller (limit : Nat) (line first second a b : String)
    (h : (finish limit line first second).pieces = some (a, b)) :
    a.utf8ByteSize < line.utf8ByteSize ∧ b.utf8ByteSize < line.utf8ByteSize := by
  unfold finish at h
  split at h
  · rename_i smaller
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact smaller
  · contradiction

/-- One wrapping decision on an already left-trimmed, tab-normalized line.
    The caller formats/logs each piece again at its own indentation. -/
def step : WrapFn := fun opts level line =>
  let indent := (level * opts.tabsize) % 256
  if !opts.wrap || indent + line.length ≤ opts.wraplen then {}
  else
    let chars := line.toList
    -- When the indentation already exceeds the preferred column the
    -- reference scans through to the last eligible cut.
    let width := if indent > opts.wrapmin then line.length else opts.wrapmin - indent
    match findCut (opts.wrapChars.filterMap wrapCharacter) width chars {} with
    | .error _ => {fault := some ⟨"src/wrap.rs:57:64", "called `Option::unwrap()` on a `None` value"⟩}
    | .ok none => noCut
    | .ok (some cut) =>
      let first := String.ofList (chars.take cut.afterChar)
      let rest := chars.drop cut.afterChar
      let second := if cut.inComment then "% " ++ String.ofList rest
                    else String.ofList (rest.dropWhile isSpace)
      finish opts.wraplen line first second

/-- Each returned piece is strictly smaller, including a continuation
    carrying a fresh comment prefix. Repeated wrapping cannot cycle. -/
theorem pieces_smaller (opts : Opts) (level : Nat) (line a b : String)
    (h : (step opts level line).pieces = some (a, b)) :
    a.utf8ByteSize < line.utf8ByteSize ∧ b.utf8ByteSize < line.utf8ByteSize := by
  simp only [step] at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · contradiction
    · exact finish_smaller _ _ _ _ _ _ h

/-- A linear scan for long runs of ordinary prose. Each accepted cut is a
    space at or before the preferred column. In this domain all cuts fit,
    no inline-code or indentation transitions are possible, and no warning is
    due. If any of those conditions fails, leave the line to the general pass. -/
def proseCuts : ProseCuts := fun o level raw => Id.run do
  if !o.wrap || o.verbosity == "trace" || o.wrapChars != [" "] then return none
  let indent := (level * o.tabsize) % 256
  if indent >= 128 || o.wrapmin <= indent then return none
  let line := raw.toSlice.dropWhile isSpace
  if indent + line.utf8ByteSize <= o.wraplen then return none
  if line.any (fun c => c.toNat < 32 || c.toNat >= 127 || c == '\\' || c == '%' ||
      c == '{' || c == '}' || c == '[' || c == ']' || c == '(' || c == ')') then return none
  return go (line.utf8ByteSize+1) (min (o.wrapmin-indent) (o.wraplen-indent)) (o.wraplen-indent) line []
where
  go : Nat → Nat → Nat → String.Slice → List String.Slice → Option (List String.Slice)
    | 0, _, _, _, _ => none
    | budget+1, preferred, limit, line, acc =>
      if line.utf8ByteSize <= limit then some (line :: acc).reverse else
      let window := line.take preferred
      let stop := preferred - window.toString.toList.reverse.idxOf ' '
      if stop == 0 then none else
      let rest := (line.drop stop).dropWhile (· == ' ')
      if rest.isEmpty then none else go budget preferred limit rest ((line.take stop) :: acc)

end Tex.Wrap


import FdFind.Types
namespace FdFind.Ui
open FdFind.Types

private def spaces (n : Nat) : String := String.ofList (List.replicate n ' ')
private def skip (s : String) (n : Nat) : String := (s.drop n).toString
private def indent (s : String) : Nat := (s.toList.takeWhile (· == ' ')).length

private def cut? (s sep : String) : Option (String × String) :=
  match s.splitOn sep with
  | a :: b :: bs => some (a, sep.intercalate (b :: bs))
  | _ => none

private def bold := "\x1b[1m"
private def heading := "\x1b[1m\x1b[4m"
private def failure := "\x1b[1m\x1b[31m"
private def yellow := "\x1b[33m"
private def green := "\x1b[32m"
private def red := "\x1b[31m"

private def paint (sgr s : String) : String :=
  if s.isEmpty then s else sgr ++ s ++ "\x1b[0m"

private def flagWord (word : String) : String :=
  if word.startsWith "-" then
    let cs := word.toList.takeWhile (fun c => c.isAlphanum || c == '-' || c == '_')
    paint bold (String.ofList cs) ++ skip word cs.length
  else word

private def flags (s : String) : String :=
  " ".intercalate ((s.splitOn " ").map flagWord)

private def usage (s : String) : String :=
  let rest := skip s "Usage:".length
  let n := indent rest
  let tailText := skip rest n
  let exe := ((tailText.splitOn " ").headD "")
  paint heading "Usage:" ++ spaces n ++ paint bold exe ++ flags (skip tailText exe.length)

-- A declaration has a different left margin from examples and description lines.
-- Keep the exact gap: for inline help it also specifies the continuation column.
private structure Decl where
  lhs : String
  gap : String
  first : String

private def decl? (s : String) : Option Decl := Id.run do
  let n := indent s
  if n != 2 && n != 6 then return none
  let body := skip s n
  if !(body.startsWith "-" || body.startsWith "[") || body.startsWith "- " then return none
  let sigText := (body.splitOn "  ").headD body
  let rest := skip body sigText.length
  let gapLen := indent rest
  return some { lhs := spaces n ++ sigText, gap := spaces gapLen, first := skip rest gapLen }

private def styleHelpLine (s : String) : String :=
  if s.startsWith "Usage:" then usage s
  else if !s.startsWith " " && s.endsWith ":" then paint heading s
  else if s.startsWith "          - " then
    let b := skip s 12
    match cut? b ": " with
    | some (word, rest) => if !word.contains ' ' then "          - " ++ paint bold word ++ ": " ++ rest else s
    | none => s
  else match decl? s with
    | some d => flags d.lhs ++ d.gap ++ d.first
    | none => s

-- Surround just the text inside quotes, not the punctuation around it.
private def inQuotes (sgr s : String) : String := "'" ++ paint sgr s ++ "'"

private def quotedTail (sgr : String) : List String → String
  | a :: b :: more => inQuotes sgr a ++ b ++ quotedTail sgr more
  | [a] => "'" ++ a
  | [] => ""

private def quoted (sgr s : String) : String :=
  match s.splitOn "'" with
  | pre :: more => pre ++ quotedTail sgr more
  | [] => s

-- Use the delimiters of the diagnostic, rather than treating apostrophes in a
-- user's value or in the reason supplied by the value parser as markup.
private def errBody (s : String) : String := Id.run do
  for p in ["invalid value '", "unexpected value '"] do
    if s.startsWith p then
      if let some (v, afterFor) := cut? (skip s p.length) "' for '" then
        if let some (arg, reason) := cut? afterFor "'" then
          return p ++ paint yellow v ++ "' for " ++ inQuotes bold arg ++ reason
  let p := "unexpected argument '"
  if s.startsWith p && s.endsWith "' found" then
    let v := ((skip s p.length).take (s.length - p.length - "' found".length)).toString
    return p ++ paint yellow v ++ "' found"
  return quoted yellow s

private def tipBody (s : String) : String := Id.run do
  let p := "to pass '"
  if s.startsWith p && s.endsWith "'" then
    if let some (v, advice) := cut? (skip s p.length) "' as a value, use '" then
      return p ++ paint yellow v ++ "' as a value, use " ++
        inQuotes green ((advice.take (advice.length - 1)).toString)
  return quoted green s

private def clapLine (badList missingList : Bool) (s : String) : String := Id.run do
  let n := indent s
  let b := skip s n
  if s.startsWith "error:" then
    let rest := skip s "error:".length
    return paint failure "error:" ++ spaces (indent rest) ++ errBody (skip rest (indent rest))
  if s.startsWith "Usage:" then return usage s
  if b.startsWith "tip: " then
    return spaces n ++ paint green "tip:" ++ " " ++ tipBody (skip b 5)
  let p := "[possible values: "
  if b.startsWith p && b.endsWith "]" then
    let inner := ((skip b p.length).take (b.length - p.length - 1)).toString
    return spaces n ++ p ++ ", ".intercalate ((inner.splitOn ", ").map (paint green)) ++ "]"
  if n == 2 && !b.isEmpty && (badList || missingList) then
    return spaces n ++ paint (if missingList then green else yellow) b
  if s.startsWith "For more information, try " then return quoted bold s
  return s

private def diagnostics (s : String) : String :=
  if s.startsWith "error:" then
    let lines := s.splitOn "\n"
    let first := lines.headD ""
    "\n".intercalate (lines.map (clapLine (first.endsWith "cannot be used with:")
      (first.endsWith "were not provided:")))
  else s


-- Wrap at spaces, retaining the spacing *within* a line (notably the columns
-- in value lists and examples). A single long token is never fragmented.
private structure WrapState where
  rev : List String := []
  line : String := ""
  gap : Nat := 0
  started : Bool := false

private def wrapLine (room hang : Nat) (s : String) : List String :=
  if s.length <= room then [s] else
  let step (st : WrapState) (w : String) : WrapState :=
    if w.isEmpty then { st with gap := st.gap + 1 }
    else if st.started && st.line.length + st.gap + w.length > room then
      { rev := st.line :: st.rev, line := spaces (if hang < room then hang else 0) ++ w,
        gap := 1, started := true }
    else { st with line := st.line ++ spaces st.gap ++ w, gap := 1, started := true }
  let st := (s.splitOn " ").foldl step {}
  if st.started then ((st.line ++ spaces (st.gap - 1)) :: st.rev).reverse else [s]

private inductive Piece where
  | blank (original : String)
  | paragraph (body : String) (hang : Nat)

private structure Reader where
  rev : List Piece := []
  previous : String := ""

private def hangIndent (s : String) : Nat := Id.run do
  let n := indent s
  let b := skip s n
  if b.startsWith "- " then
    if let some (key, value) := cut? (skip b 2) ": " then
      if !key.contains ' ' then return n + 2
  return n

private def itemStart (s : String) : Bool :=
  let n := indent s
  let b := skip s n
  b.startsWith "- " || b.startsWith "* " || b.startsWith "$ " || b.startsWith "• " ||
    b.startsWith "Possible values:" || (n > 0 && b.startsWith "fd ")

/-- Undo a soft break only if moving the first word of the next line back
    would overflow the original column. Short lines in prose, list items,
    and indented examples can thus retain their explicit newlines. -/
private def bodyLine (col room : Nat) (st : Reader) (line : String) : Reader := Id.run do
  let n := indent line
  if n == line.length then return { rev := .blank line :: st.rev }
  let body := skip line (min col n)
  let pad := indent body
  let wordsText := skip body pad
  let firstWord := (wordsText.splitOn " ").headD ""
  if let .paragraph p h :: rest := st.rev then
    if (pad == 0 || pad == h) && !itemStart body &&
        st.previous.length + 1 + firstWord.length > room then
      return { rev := .paragraph (p ++ " " ++ wordsText) pad :: rest, previous := body }
  return { rev := .paragraph body (hangIndent body) :: st.rev, previous := body }

private def formatDecl (w : Nat) (d : Decl) (tailLines : List String) : List String :=
  let wasInline := !d.first.isEmpty
  let oldCol := if wasInline then d.lhs.length + d.gap.length else 10
  -- Inline columns reserve one extra cell. When the left column would
  -- take over two fifths of the available width, put the descriptions below.
  let inlineNow := wasInline && (oldCol + 1) * 5 <= w * 2
  let col := if inlineNow then oldCol else 10
  let oldRoom := (if wasInline then 100 else 98) - oldCol - (if wasInline then 1 else 0)
  let room := w - col - (if inlineNow then 1 else 0)
  let lines := if wasInline then (spaces oldCol ++ d.first) :: tailLines else tailLines
  let st := lines.foldl (bodyLine oldCol oldRoom) {}
  let formatted := st.rev.reverse.flatMap fun
    | .blank original => [original]
    | .paragraph body h => (wrapLine room h body).map (spaces col ++ ·)
  if inlineNow then
    match formatted with
    | first :: rest => (d.lhs ++ d.gap ++ skip first col) :: rest
    | [] => [d.lhs]
  else d.lhs :: formatted

private def rawLines (w : Nat) (s : String) : List String :=
  if s.startsWith "Usage:" || s.endsWith ":" then [s] else wrapLine w 0 s

-- Collect continuation and blank lines with their own declaration, rather
-- than rewrapping the manual as a single stream of words.
private def layout (w : Nat) (lines : List String) : List String :=
  let step (line : String) (acc : List String × List String) :=
    match decl? line with
    | some d => ([], formatDecl w d acc.1 ++ acc.2)
    | none =>
      if line.isEmpty || indent line >= 10 then (line :: acc.1, acc.2)
      else ([], rawLines w line ++ acc.1 ++ acc.2)
  let (front, rest) := lines.foldr step ([], [])
  front ++ rest

private def isHelp (s : String) : Bool :=
  s.startsWith "A program to find entries in your filesystem"

private def helpText (s : String) (w : Nat) (colored : Bool) : String :=
  let lines := s.splitOn "\n"
  let lines := if w == 100 then lines else layout w lines
  "\n".intercalate (if colored then lines.map styleHelpLine else lines)

private def effectiveWidth (width : Nat) : Nat :=
  if width == 0 then 100 else min 100 width

/-- Format canonical (100-column, plain) parser output for the destination.
    Ordinary stdout, exit codes, and diagnostic text not owned by fd or its
    parser pass through. No terminal queries or ANSI processing upstream are
    needed here. -/
def style (m : Message) (width : Nat) (colored : Bool) : Message :=
  let w := effectiveWidth width
  if w == 100 && !colored then m else
  { m with
    out := if isHelp m.out then helpText m.out w colored else m.out
    err := if isHelp m.err then helpText m.err w colored
           else if colored then diagnostics m.err else m.err }

theorem style_plain_100 (m : Message) : style m 100 false = m := rfl

theorem style_width_cap (m : Message) {w : Nat} (hw : 100 ≤ w) (c : Bool) :
    style m w c = style m 100 c := by
  have hn : w ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < 100) hw)
  simp [style, effectiveWidth, hn, Nat.min_eq_left hw]

theorem style_keeps_code (m : Message) (w : Nat) (c : Bool) :
    (style m w c).code = m.code := by
  by_cases h : (effectiveWidth w == 100 && !c) = true <;> simp [style, h]

end FdFind.Ui

import Outdated.Types
import Outdated.Width
namespace Outdated.Render

open Outdated.Types

private abbrev displayWidth := Outdated.Width.visible

private def whitespace (c : Char) : Bool :=
  let n := c.toNat
  (9 ≤ n && n ≤ 13) || n == 32 || n == 0x85 || n == 0xa0 || n == 0x1680 ||
    (0x2000 ≤ n && n ≤ 0x200a) || n == 0x2028 || n == 0x2029 ||
    n == 0x202f || n == 0x205f || n == 0x3000

private def digit (c : Char) : Bool := '0' ≤ c && c ≤ '9'

private def fractionOk : List Char → Bool
  | [] => true
  | '.' :: c :: cs => digit c && cs.all digit
  | _ => false

private def groupsOk : List Char → Bool
  | ',' :: a :: b :: c :: rest => digit a && digit b && digit c && groupsOk rest
  | rest => fractionOk rest

/-- Only signed (minus) or unsigned decimal numerals get numeric alignment.
    Commas must separate triples; a percent suffix is text. Alignment trims for
    recognition, not for output. -/
private def numeric (s : String) : Bool :=
  let cs := s.toList
  let cs := ((cs.dropWhile whitespace).reverse.dropWhile whitespace).reverse
  let cs := match cs with | '-' :: t => t | t => t
  let headDigits := cs.takeWhile digit
  let tailChars := cs.dropWhile digit
  !headDigits.isEmpty &&
    match tailChars with
    | ',' :: _ => headDigits.length ≤ 3 && groupsOk tailChars
    | _ => fractionOk tailChars

private structure Cell where
  width : Nat
  lines : List String

private structure Word where
  value : String
  width : Nat

/-- Optimal suffix layout at a word boundary. Store a backpointer length,
    not a copy of all the remaining wrapped text. -/
private structure Step where
  word : Word
  span : Nat
  cost : Nat

private structure Cut where
  span : Nat
  cost : Nat

private def bestCut (limit used span : Nat) (best : Option Cut) : List Step → Cut
  | [] => ⟨span, 0⟩
  | s :: more =>
    let slack := limit - used
    let here : Cut := ⟨span, slack * slack + s.cost⟩
    let chosen := match best with
      | some old => if old.cost ≤ here.cost then old else here
      | none => here
    let extended := used + 1 + s.word.width
    if extended > limit then chosen
    else bestCut limit extended (span+1) (some chosen) more

private def buildLines : List Step → Nat → List String → List String → List String
  | [], _, _, revLines => revLines.reverse
  | s :: more, left, revWords, revLines =>
    let k := if left == 0 then s.span else left
    let words := s.word.value :: revWords
    if k ≤ 1 then
      buildLines more 0 [] (String.intercalate " " words.reverse :: revLines)
    else buildLines more (k-1) words revLines

private def layoutWords (tokens : List String) (target : Nat) : Cell :=
  let words : List Word := tokens.map fun s => ⟨s, Outdated.Width.raw s⟩
  let limit := words.foldl (fun w s => max w s.width) target
  let steps := words.foldr (fun w ss =>
    let cut := bestCut limit w.width 1 none ss
    { word := w, span := cut.span, cost := cut.cost } :: ss) []
  let lines := buildLines steps 0 [] []
  ⟨lines.foldl (fun w line => max w (displayWidth line)) target, lines⟩

/-- Reflow a single field at its own width, not the final shared column width.
    Newlines count as spaces for reflow but determine the initial line width. -/
private def prepare (s : String) : Cell :=
  match s.splitOn "\n" with
  | [line] =>
    let width := displayWidth line
    let target := min width 30
    if !line.contains ' ' || Outdated.Width.raw line ≤ target then ⟨width, [line]⟩
    else layoutWords (line.splitOn " ") target
  | raw =>
    let width := raw.foldl (fun w line => max w (displayWidth line)) 0
    layoutWords ((String.intercalate " " raw).splitOn " ") (min 30 width)

private def headers : List String := ["MODULE", "VERSION", "NEW VERSION", "DIRECT", "VALID TIMESTAMPS"]

private def cells (r : Row) : List Cell :=
  [r.path, r.version, r.newVersion, toString r.direct, toString r.valid].map prepare

private def copies (n : Nat) (c : Char) : String := String.ofList (List.replicate n c)

private def padded (header : Bool) (w : Nat) (s : String) : String :=
  let d := w - displayWidth s
  let left := if header then d / 2 else if numeric s then d else 0
  copies left ' ' ++ s ++ copies (d-left) ' '

private def tableLine (fields : List String) : String :=
  "| " ++ String.intercalate " | " fields ++ " |\n"

private def rule (sep : String) (widths : List Nat) : String :=
  sep ++ String.intercalate sep (widths.map fun w => copies (w+2) '-') ++ sep ++ "\n"

private def physicalLines (widths : List Nat) : Nat → List (List String) → List String
  | 0, _ => []
  | n+1, cols =>
    let fields := List.zipWith (fun w col => padded false w (col.head?.getD "")) widths cols
    tableLine fields :: physicalLines widths n (cols.map (·.drop 1))

private def rowText (widths : List Nat) (cs : List Cell) : String :=
  let height := cs.foldl (fun h c => max h c.lines.length) 1
  String.join (physicalLines widths height (cs.map (·.lines)))

def render (style : String) (rows : List Row) : String :=
  if rows.isEmpty then ""
  else
    let table := rows.map cells
    let widths := table.foldl (fun ws cs =>
      List.zipWith (fun w c => max w c.width) ws cs) (headers.map displayWidth)
    let headLine := tableLine (List.zipWith (padded true) widths headers)
    let body := String.join (table.map (rowText widths))
    if style == "markdown" then headLine ++ rule "|" widths ++ body
    else
      let border := rule "+" widths
      border ++ headLine ++ border ++ body ++ border

end Outdated.Render

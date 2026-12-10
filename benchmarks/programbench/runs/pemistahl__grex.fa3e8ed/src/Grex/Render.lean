import Grex.Types
import Grex.Repeat
namespace Grex.Render

open Grex.Types

private def paint (cfg : Config) (style s : String) : String :=
  if cfg.colorize then "\x1b[" ++ style ++ "m" ++ s ++ "\x1b[0m" else s

private def escapedCode (n : Nat) : String :=
  "\\u{" ++ String.ofList (Nat.toDigits 16 n) ++ "}"

/-- White_Space scalars above the ASCII range. In extended mode the ASCII
    whitespace characters each have their own spelling. -/
private def nonAsciiSpace (n : Nat) : Bool :=
  n == 0x85 || n == 0xa0 || n == 0x1680 || (0x2000 ≤ n && n ≤ 0x200a) ||
  n == 0x2028 || n == 0x2029 || n == 0x202f || n == 0x205f || n == 0x3000

private def literalChar (cfg : Config) (c : Char) : String :=
  let n := c.toNat
  if n > 127 && cfg.escape then
    if cfg.surrogates && n > 0xffff then
      let k := n - 0x10000
      escapedCode (0xd800 + k / 0x400) ++ escapedCode (0xdc00 + k % 0x400)
    else escapedCode n
  else
    match c with
    | '\t' => "\\t"
    | '\n' => "\\n"
    | '\r' => "\\r"
    | '\x0b' => "\\v"
    | '\x0c' => "\\f"
    | '^' | '$' | '.' | '|' | '\\' | '-' | '(' | ')' | '[' | ']' | '{' | '}' | '*' | '+' | '?' =>
        "\\" ++ String.singleton c
    | ' ' => if cfg.verbose then "\\ " else " "
    | '#' => if cfg.verbose then "\\#" else "#"
    | _ => if cfg.verbose && nonAsciiSpace n then "\\s" else String.singleton c

private def literal (cfg : Config) (s : String) : String :=
  s.toList.foldl (fun acc c => acc ++ literalChar cfg c) ""

private def member (cfg : Config) (c : Char) : String :=
  if ".|()*+?{}".toList.contains c then String.singleton c else literalChar cfg c

private def runText (cfg : Config) (first last : Char) : String :=
  let s := member cfg first
  if first == last then s
  else if last.toNat == first.toNat + 1 then s ++ member cfg last
  else s ++ paint cfg "1;36" "-" ++ member cfg last

private def classRuns (cfg : Config) (cs : List Char) (first last : Char) (acc : String) : String :=
  match cs with
  | [] => acc ++ runText cfg first last
  | c :: rest =>
    if c == last then classRuns cfg rest first last acc
    else if c.toNat == last.toNat + 1 then classRuns cfg rest first c acc
    else classRuns cfg rest c c (acc ++ runText cfg first last)

private def charClass (cfg : Config) (cs : List Char) : String :=
  let members := match cs.mergeSort (fun a b => a.toNat ≤ b.toNat) with
    | [] => ""
    | c :: rest => classRuns cfg rest c c ""
  paint cfg "1;36" "[" ++ members ++ paint cfg "1;36" "]"

/-- Keep syntax separate from literal text all the way through layout.
    In particular an escaped bar or bracket isn't a line-break opportunity. -/
private inductive Token where
  | text (s : String)
  | openGroup
  | closeGroup
  | bar
  | question
  | count (lo hi : Nat)

private def spelling (cfg : Config) : Token → String
  | .text s => s
  | .openGroup => paint cfg "1;32" (if cfg.captureGroups then "(" else "(?:")
  | .closeGroup => paint cfg "1;32" ")"
  | .bar => paint cfg "1;31" "|"
  | .question => paint cfg "1;35" "?"
  | .count lo hi =>
    let range := if lo == hi then toString lo else toString lo ++ "," ++ toString hi
    paint cfg "104;37" ("{" ++ range ++ "}")

private def slashCount (cfg : Config) : Piece → Nat
  | .lit s => ((literal cfg s).toList.filter (· == '\\')).length
  | .cls _ => 1
  | .cat a b => slashCount cfg a + slashCount cfg b
  | .cluster p | .rep p _ _ => slashCount cfg p

private def hasCount : Piece → Bool
  | .rep .. => true
  | .cat a b => hasCount a || hasCount b
  | _ => false

private def unitPieces (p : Piece) (rest : List Piece) : List Piece :=
  match p with
  | .cat a b => unitPieces a (unitPieces b rest)
  | _ => p :: rest

private def tintBody (cfg : Config) (p : Piece) : Bool :=
  cfg.colorize && (hasCount p || (cfg.minSubstringLength > 1 &&
    (Grex.Repeat.compress {cfg with minSubstringLength := 1} (unitPieces p [])).any hasCount))

private def directCount (cfg : Config) : Piece → Bool
  | .cls _ => true
  | .cluster p => slashCount cfg p == 1
  | .lit s =>
    match s.toList with
    | [c] => c.toNat != 92 && !(cfg.escape && cfg.surrogates && c.toNat > 0xffff)
    | _ => false
  | _ => false

/-- Emit onto a tail so that the cost of a concatenation does not depend
    on its association. Class shorthands within a repeated substring are
    part of its literal text rather than separately highlighted tokens. -/
private def emitPiece (cfg : Config) (tintClass : Bool) (p : Piece)
    (tail : List Token) : List Token :=
  match p with
  | .lit s => .text (literal cfg s) :: tail
  | .cls c =>
    let s := "\\" ++ String.singleton c
    .text (if tintClass then paint cfg "103;30" s else s) :: tail
  | .cluster p => emitPiece cfg false p tail
  | .cat a b => emitPiece cfg tintClass a (emitPiece cfg tintClass b tail)
  | .rep sub lo hi =>
    let after := Token.count lo hi :: tail
    if directCount cfg sub then emitPiece cfg tintClass sub after
    else .openGroup :: emitPiece cfg (tintBody cfg sub) sub (.closeGroup :: after)

private def directOption (cfg : Config) : Regex → Bool
  | .atom (.lit s) =>
    match s.toList with
    | [c] => !(cfg.escape && c.toNat > 127)
    | _ => false
  | .chars _ | .alt _ _ => true
  | _ => false

private def emitRegex (cfg : Config) (inChoice : Bool) (r : Regex)
    (tail : List Token) : List Token :=
  match r with
  | .eps => tail
  | .atom p => emitPiece cfg true p tail
  | .word ps => ps.foldr (fun p ts => emitPiece cfg true p ts) tail
  | .wrap a => emitRegex cfg false a tail
  | .chars cs => .text (charClass cfg cs) :: tail
  | .seq a b => emitRegex cfg false a (emitRegex cfg false b tail)
  | .alt a b =>
    let after := if inChoice then tail else .closeGroup :: tail
    let body := emitRegex cfg true a (.bar :: emitRegex cfg true b after)
    if inChoice then body else .openGroup :: body
  | .opt a =>
    if directOption cfg a then emitRegex cfg false a (.question :: tail)
    else .openGroup :: emitRegex cfg false a (.closeGroup :: .question :: tail)

/-- In verbose mode a close paren ends its own line, but any following
    quantifier still attaches to that paren. -/
private structure Layout where
  level : Nat := 1
  linesRev : List String := []
  line : String := ""
  afterClose : Bool := false
  syntaxLine : Bool := false

private def flush (st : Layout) : Layout :=
  if st.line.isEmpty then st
  else
    -- Highlighted verbose output determines indentation from the visible
    -- punctuation on ANSI-prefixed lines, including literal class members.
    let scan := !st.syntaxLine && st.line.startsWith "\x1b["
    let close := scan && (st.line.contains ")" || st.line.contains "$")
    let opening := scan && (st.line.contains "(" || st.line.contains "^")
    let level := if close then st.level - 1 else st.level
    let indent := String.ofList (List.replicate (2 * level) ' ')
    { linesRev := (indent ++ st.line) :: st.linesRev, line := "", afterClose := false,
      level := if opening then level + 1 else level, syntaxLine := false }

private def layoutStep (cfg : Config) (st : Layout) (t : Token) : Layout :=
  match t with
  | .text s =>
    if s.isEmpty then st else
      let st := if st.afterClose then flush st else st
      { st with line := st.line ++ s }
  | .count .. => { st with line := st.line ++ spelling cfg t }
  | .question => { st with line := st.line ++ spelling cfg t, afterClose := true }
  | .openGroup =>
    let st := flush st
    let st := flush { st with line := spelling cfg t, syntaxLine := true }
    { st with level := st.level + 1 }
  | .closeGroup =>
    let st := flush st
    { st with level := st.level - 1, line := spelling cfg t, afterClose := true, syntaxLine := true }
  | .bar => flush { (flush st) with line := spelling cfg t }

private def modes (cfg : Config) : String :=
  match cfg.ignoreCase, cfg.verbose with
  | true, true => paint cfg "40;93" "(?ix)"
  | true, false => paint cfg "40;93" "(?i)"
  | false, true => paint cfg "40;93" "(?x)"
  | false, false => ""

/-- Render a synthesized expression without the CLI's terminating newline. -/
def render (cfg : Config) (r : Regex) (grouped : Bool := false) : String :=
  let ts := if grouped then .openGroup :: emitRegex cfg false r [.closeGroup] else emitRegex cfg false r []
  let start := if cfg.startAnchor then paint cfg "1;33" "^" else ""
  let stop := if cfg.endAnchor then paint cfg "1;33" "$" else ""
  if cfg.verbose then
    let st : Layout := { linesRev := if cfg.startAnchor then [start, modes cfg] else [modes cfg] }
    let final := flush (ts.foldl (layoutStep cfg) st)
    let stop := String.ofList (List.replicate (2 * (final.level-1)) ' ') ++ stop
    "\n".intercalate (if cfg.endAnchor then stop :: final.linesRev else final.linesRev).reverse
  else (ts.foldl (fun acc t => acc ++ spelling cfg t) (modes cfg ++ start)) ++ stop

end Grex.Render

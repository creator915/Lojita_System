import Tex.Types
namespace Tex.LayoutLex

open Tex.Types

/-- Unicode White_Space, used on the left of formatted lines and at EOF.
    Interior trailing-space removal, by contrast, only strips ASCII spaces. -/
def isWhite (c : Char) : Bool :=
  let n := c.toNat
  (9 ≤ n && n ≤ 13) || n == 32 || n == 0x85 || n == 0xa0 ||
    n == 0x1680 || (0x2000 ≤ n && n ≤ 0x200a) || n == 0x2028 ||
    n == 0x2029 || n == 0x202f || n == 0x205f || n == 0x3000

def ltrim (s : String) : String :=
  if s.isEmpty || !isWhite s.front then s else (s.dropWhile isWhite).toString

def rtrim (s : String) : String :=
  if s.isEmpty || !isWhite s.back then s else (s.dropEndWhile isWhite).toString

def rspace (s : String) : String :=
  if s.endsWith " " then (s.dropEndWhile (· == ' ')).toString else s

def repeatChar (n : Nat) (c : Char) : String := String.ofList (List.replicate n c)

/-- A newline run is shortened *before* spaces are removed; in particular a
    spaces-only input line and a genuinely empty input line can be distinguished. -/
def foldLines {α : Type} (o : Opts) (input : String)
    (f : α → String → α) (init : α) : α := Id.run do
  let tab := if !o.usetabs && input.contains '\t' then repeatChar o.tabsize ' ' else ""
  let expand := fun (s : String) =>
    if !o.usetabs && s.contains '\t' then s.replace "\t" tab else s
  let rec loop (st : α) (newlines : Nat) : List String → α
    | [] => st
    | [last] => if last.isEmpty then st else f st (expand last)
    | raw :: rest =>
      if raw.isEmpty && newlines == 2 then loop st 2 rest
      else
        let s := rspace (expand raw)
        let line := if s.endsWith "\r" then (s.dropEnd 1).toString else s
        loop (f st line) (if raw.isEmpty then newlines + 1 else 1) rest
  return loop init 0 (input.splitOn "\n")

private def isAlpha (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')

private def sectionPrefix (name : String) (cs : List Char) : Bool :=
  let pre := name.toList
  pre.isPrefixOf cs && (match cs.drop pre.length with
    | '{' :: _ | '*' :: '{' :: _ => true
    | _ => false)

/-- Recognize a command immediately following a backslash. -/
private def isCommand : List Char → Bool
  | 'b' :: 'e' :: 'g' :: 'i' :: 'n' :: '{' :: _ => true
  | 'e' :: 'n' :: 'd' :: '{' :: _ => true
  | 'i' :: 't' :: 'e' :: 'm' :: t => !(t.head?.any isAlpha)
  | 'c' :: t => sectionPrefix "hapter" t
  | 'p' :: t => sectionPrefix "art" t
  | 's' :: t => sectionPrefix "ection" t || sectionPrefix "ubsection" t ||
                sectionPrefix "ubsubsection" t
  | _ => false

private def anyCommand : List Char → Bool
  | [] => false
  | c :: t => (c == '\\' && isCommand t) || anyCommand t

/-- Reference counters are signed bytes. All callers here add at most two
    such counters and one two-level environment adjustment. -/
def signedIndent (i : Int) : Int :=
  if i < -128 then i + 256 else if 127 < i then i - 256 else i

structure Scan where
  delta : Int := 0
  low : Int := 0
  command : Bool := false
  item : Bool := false
  cut : Option Nat := none
  whole : Option String := none
  remaining : List Char := []
  deriving Inhabited, Repr

private def hasInline (s : String) : Bool :=
  s.contains "\\verb|" || s.contains "\\verb+" || s.contains "\\mintinline"

/-- The presence of an inline-code command suppresses command splitting,
    even if the command is in a comment. Indentation uses only the actual
    code prefix (up to the first unescaped percent sign). -/
private def beforeComment : List Char → Bool → List Char → List Char
  | [], _, acc => acc.reverse
  | c :: t, sl, acc =>
    if c == '%' && !sl then acc.reverse else beforeComment t (c == '\\') (c :: acc)

private def scanBrackets (s : Scan) (c : Char) : Scan :=
  let step : Int := if c == '{' || c == '[' || c == '(' then 1
              else if c == '}' || c == ']' || c == ')' then -1 else 0
  if step == 0 then s else
    let d := signedIndent (s.delta + step)
    { s with delta := d, low := if d == -128 then s.low else min s.low d }

private def inlineCodeScan (line : String) : Scan :=
  let pre := beforeComment line.toList false []
  let code := String.ofList pre
  let s := pre.foldl scanBrackets {}
  {s with
    command := !hasInline code && anyCommand line.toList
    item := code.contains "\\item"
    whole := some code }

/-- Analyze the first output fragment, not the whole unformatted input line.
    The cut index counts Unicode scalar values. A percent sign is a comment
    unless immediately preceded by a backslash (irrespective of parity). -/
def scanChars (chars : List Char) : Scan := loop chars 0 false {}
where
  loop (cs : List Char) (pos : Nat) (slash : Bool) (s : Scan) : Scan :=
    match cs with
    | [] => s
    | c :: t =>
      if c == '%' && !slash then
        -- The fast command-existence test sees the full line, but the item
        -- and delimiter scans only see the non-comment prefix.
        if s.item && !s.command then {s with command := anyCommand t} else s
      else if c == '\\' then
        let cmd := isCommand t
        if cmd && pos != 0 then { s with command := true, cut := some pos, remaining := cs }
        else
          let item := s.item || "item".toList.isPrefixOf t
          loop t (pos+1) true { s with command := s.command || cmd, item }
      else if c == '{' || c == '[' || c == '(' then
        let delta := signedIndent (s.delta + 1)
        let low := if delta == -128 then s.low else min s.low delta
        loop t (pos+1) false {s with delta, low}
      else if c == '}' || c == ']' || c == ')' then
        let delta := signedIndent (s.delta - 1)
        let low := if delta == -128 then s.low else min s.low delta
        loop t (pos+1) false {s with delta, low}
      else loop t (pos+1) false s

def scan (line : String) : Scan :=
  if hasInline line then inlineCodeScan line else scanChars line.toList

/-- Compute a named environment's indentation weight, including lists and
    no-indent environments. A missing closing brace still counts as a generic
    environment start/end. -/
private def envWeight (o : Opts) (line : String) (head : String) : Int :=
  if o.noIndentEnvs.any (fun e => line.startsWith (head ++ e ++ "}")) then 0
  else if o.lists.any (fun e => line.startsWith (head ++ e ++ "}")) then 2
  else 1

/-- Actual indentation is the state for the next line. Visual indentation
    accounts separately for an end/item command and the lowest bracket prefix. -/
def indentation (o : Opts) (before : Int) (s : Scan) (line : String) : Int × Int :=
  if let some code := s.whole then
    let weight := fun (tag : String) =>
      if o.noIndentEnvs.any (fun e => code.contains (tag ++ e ++ "}")) then (0 : Int)
      else if o.lists.any (fun e => code.contains (tag ++ e ++ "}")) then 2 else 1
    let begin := s.command && code.contains "\\begin{"
    let ends := s.command && code.contains "\\end{"
    let out := if ends then -(weight "\\end{") else 0
    let env := if begin then weight "\\begin{" else out
    let shift := if before == 0 || !s.command then 0 else if ends then out else if s.item then -1 else 0
    (signedIndent (before + env + s.delta), signedIndent (before + shift + s.low))
  else
  let env := if !s.command then 0 else if line.startsWith "\\begin{" then envWeight o line "\\begin{"
    else if line.startsWith "\\end{" then -(envWeight o line "\\end{") else 0
  let shift := if before == 0 || !s.command then 0 else if line.startsWith "\\end{" then env
    else if s.item then -1 else 0
  (signedIndent (before + env + s.delta), signedIndent (before + shift + s.low))

end Tex.LayoutLex

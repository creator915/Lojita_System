import Std
import Ag.Types
namespace Ag.RenderBase
open Ag.Types

def times (s : Char) (n : Nat) : String := String.ofList (List.replicate n s)

def spaces := times ' '

def padRight (s : String) (width : Nat) := s ++ spaces (width - s.length)

def padLeft (s : String) (width : Nat) := spaces (width - s.length) ++ s

def lookup {α : Type} (xs : List (String × α)) (k : String) : Option α :=
  (xs.find? (fun p => p.1 == k)).map Prod.snd

def onFlag (o : Opts) (k : String) : Bool :=
  (o.get? k).any (fun v => !(["0", "false", "never", "no"].contains v))

def showColor (o : Opts) : Bool := match o.get "color" "auto" with
  | "always" | "ansi" => true
  | "never" => false
  | _ => onFlag o "tty" && !o.has "no-color" && o.get "term" != "dumb"

def showHeading (o : Opts) : Bool := match o.get "heading" "auto" with
  | "always" => true
  | "never" => false
  | _ => onFlag o "tty"

def before (o : Opts) : Nat := (o.get "context" (o.get "before")).toNat?.getD 0
def after (o : Opts) : Nat := (o.get "context" (o.get "after")).toNat?.getD 0

def esc : String := "\x1b["
def reset : String := esc ++ "0m"

def paint (color : Bool) (code s : String) : String :=
  if color then esc ++ code ++ "m" ++ s ++ reset else s

def heading (color : Bool) (path : String) := paint color "3;36" path ++ "\n"

def displayPath (o : Opts) (d : Doc) : String :=
  if o.has "stdin" then "STDIN" else (d.path.dropPrefix "./").toString

-- UTF-8 line offsets include the empty final line after a trailing LF.
structure Source where
  bytes : ByteArray
  starts : Array Nat
  deriving Inhabited

def source (s : String) : Source := Id.run do
  let b := s.toUTF8
  let mut starts := #[0]
  for i in [:b.size] do
    if b[i]! == 10 then starts := starts.push (i+1)
  return ⟨b, starts⟩

def byteslice (b : ByteArray) (lo hi : Nat) : String :=
  (String.fromUTF8? (b.extract lo hi)).getD ""

def sub (s : Source) (lo hi : Nat) := byteslice s.bytes lo hi

def Source.line (s : Source) (off : Nat) : Nat :=
  let rec search : Nat → Nat → Nat → Nat
    | 0, lo, _ => lo
    | n+1, lo, hi =>
      if hi ≤ lo+1 then lo else
        let m := (lo+hi)/2
        if s.starts[m]! ≤ off then search n m hi else search n lo m
  search (s.starts.size.log2 + 2) 0 s.starts.size

def Source.beginLine (s : Source) (i : Nat) := s.starts[i]?.getD s.bytes.size
def Source.endLine (s : Source) (i : Nat) := (s.starts[i+1]?).elim s.bytes.size (· - 1)
def Source.textLine (s : Source) (i : Nat) := sub s (s.beginLine i) (s.endLine i)
def Source.column (s : Source) (off : Nat) := (sub s (s.beginLine (s.line off)) off).length

def Source.window (s : Source) (r : Span) (b a : Nat) : Span :=
  ⟨s.beginLine (s.line r.lo - b), s.endLine (s.line r.hi + a)⟩

def Source.view (s : Source) (r : Span) := sub s r.lo r.hi

def Source.loc (s : Source) (path : String) (off : Nat) : String :=
  path ++ ":" ++ toString (s.line off + 1) ++ ":" ++ toString (s.column off + 1)

def isMetaChar (c : Char) : Bool := c.isUpper || c.isDigit || c == '_'

def leadingSpaces (s : String) : Nat := (s.takeWhile (· == ' ')).toString.length

def lineIndentAt (b : ByteArray) (pos : Nat) : Nat :=
  let rec start : Nat → Nat
    | 0 => 0
    | n+1 => if b[n]! == 10 then n+1 else start n
  let hi := min b.size pos
  let lo := start hi
  leadingSpaces (byteslice b lo hi)

def adjustIndent (s : String) (old newInd : Nat) : String :=
  if !s.contains '\n' || old == newInd then s else
    let lines := s.splitOn "\n"
    let plus := spaces (newInd - old)
    let minus := spaces (old - newInd)
    let tail := lines.tail.map (fun l => plus ++ (l.dropPrefix minus).toString)
    String.intercalate "\n" (lines.head! :: tail)

def metaText (b : ByteArray) (h : Hit) (n : Nat) (name : String) (indent : Nat) : String :=
  let valSpan := if n < 3 then lookup h.single name else do
    let rs ← lookup h.multi name
    let l ← rs.head?
    let r ← rs.getLast?
    return ⟨l.lo, r.hi⟩
  match valSpan with
  | some r =>
    let txt := byteslice b r.lo r.hi
    if txt.contains '\n' then adjustIndent txt (lineIndentAt b r.lo) indent else txt
  | none => if n < 3 then (lookup h.transformed name).getD "" else ""

def substLine (b : ByteArray) (h : Hit) (s : String) : String :=
  let indent := leadingSpaces s
  let rec go : Nat → List Char → String → String
    | 0, cs, acc => acc ++ String.ofList cs
    | _+1, [], acc => acc
    | i+1, '$' :: xs, acc =>
      let (n, cs) := match xs with
        | '$' :: '$' :: cs => (3, cs)
        | '$' :: cs => (2, cs)
        | cs => (1, cs)
      let name := cs.takeWhile isMetaChar
      if name.isEmpty then go i xs (acc.push '$') else
        go i (cs.drop name.length) (acc ++ metaText b h n (String.ofList name) indent)
    | i+1, c :: cs, acc => go i cs (acc.push c)
  go (s.length+1) s.toList ""

def substitute (src tmpl : String) (h : Hit) : String :=
  let b := src.toUTF8
  let expanded := if !tmpl.contains '$' then tmpl else
    String.intercalate "\n" ((tmpl.splitOn "\n").map (substLine b h))
  if expanded.contains '\n' then adjustIndent expanded 0 (lineIndentAt b h.span.lo) else expanded

def ordered (hs : List Hit) : List Hit :=
  hs.mergeSort (fun a b => a.span.lo < b.span.lo || (a.span.lo == b.span.lo && a.span.hi ≥ b.span.hi))

-- The first, outermost non-overlapping edit wins. Edits always refer to original byte offsets.
def edits (s : Source) (hs : List Hit) : String × Nat := Id.run do
  let mut off := 0
  let mut count := 0
  let mut acc := ""
  for h in ordered hs do
    if let some repl := h.replacement then
      if off ≤ h.editSpan.lo && h.editSpan.lo ≤ h.editSpan.hi && h.editSpan.hi ≤ s.bytes.size then
        acc := acc ++ sub s off h.editSpan.lo ++ repl
        off := h.editSpan.hi
        count := count + 1
  return (acc ++ sub s off s.bytes.size, count)

end Ag.RenderBase

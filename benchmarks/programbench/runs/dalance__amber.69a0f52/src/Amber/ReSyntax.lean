import Amber.Pattern
import Amber.ReUnicode
namespace Amber.ReSyntax
open Pattern

structure Flags where
  insensitive : Bool := false
  multi : Bool := true
  dotAll : Bool := false
  crlf : Bool := false
  swap : Bool := false
  unicode : Bool := true
  verbose : Bool := false
  deriving Inhabited

abbrev Pred := Char → Bool
abbrev Assertion := Option Char → Option Char → Bool

private def trivia : List Char → Bool → List Char
  | [], _ => []
  | c :: cs, comment =>
    if comment then trivia cs (c != '\n')
    else if c == '#' then trivia cs true
    else if ReUnicode.space c then trivia cs false
    else c :: cs

def skip (f : Flags) (cs : List Char) : List Char :=
  if f.verbose then trivia cs false else cs

def asciiDigit (c : Char) : Bool := '0' ≤ c && c ≤ '9'
def asciiAlpha (c : Char) : Bool := ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')
def asciiSpace (c : Char) : Bool := c == ' ' || (9 ≤ c.toNat && c.toNat ≤ 13)

def word (f : Flags) : Pred :=
  if f.unicode then ReUnicode.word else fun c => c == '_' || asciiAlpha c || asciiDigit c

def foldPred (f : Flags) (p : Pred) : Pred :=
  if f.insensitive then ReUnicode.folded f.unicode p else p

def polar (neg : Bool) (p : Pred) : Pred :=
  if neg then fun c => !(p c) else p

def literal (f : Flags) (c : Char) : Pred := foldPred f (· == c)

-- A byte class in a UTF-8 string regexp must never consume a non-ASCII
-- byte by itself. Check after class algebra, so differences can narrow it.
def safeAtom (f : Flags) (p : Pred) : Option Expr :=
  if f.unicode then some (.atom p)
  else if (List.range 128).any fun i => p (Char.ofNat (i + 128)) then none
  else some (.atom fun c => c.toNat < 128 && p c)

def bol (f : Flags) (l r : Option Char) : Bool :=
  l.isNone || (f.multi && (l == some '\n' || (f.crlf && l == some '\r' && r != some '\n')))

def eol (f : Flags) (l r : Option Char) : Bool :=
  r.isNone || (f.multi && (if f.crlf then r == some '\r' || (r == some '\n' && l != some '\r')
                          else r == some '\n'))

def dot (f : Flags) : Pred :=
  fun c => f.dotAll || (c != '\n' && (!f.crlf || c != '\r'))

inductive WordTest where
  | boundary | nonBoundary | start | stop | startHalf | stopHalf

private def checkWord (f : Flags) (w : WordTest) (l r : Option Char) : Bool :=
  let a := l.any (word f)
  let b := r.any (word f)
  match w with
  | .boundary => a != b
  | .nonBoundary => a == b
  | .start => !a && b
  | .stop => a && !b
  | .startHalf => !a
  | .stopHalf => !b

inductive Escape where
  | lit (ch : Char) (byteEscape : Bool)
  | cls (pred : Pred)
  | anchor (pred : Assertion)

def through (stop : Char) (cs : List Char) : Option (List Char × List Char) :=
  go cs []
where
  go : List Char → List Char → Option (List Char × List Char)
    | [], _ => none
    | c :: rest, acc =>
      if c == stop then some (acc.reverse, rest) else go rest (c :: acc)

private def hexVal (c : Char) : Option Nat :=
  if asciiDigit c then some (c.toNat - 48)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 55)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 87)
  else none

private def hexFixed (f : Flags) : Nat → List Char → Nat → Option (Nat × List Char)
  | 0, cs, n => some (n, cs)
  | k + 1, cs, n => do
    let c :: tail := skip f cs | none
    let v ← hexVal c
    hexFixed f k tail (16 * n + v)

-- Read just one braced token (never measure the entire unparsed
-- suffix). Extended-mode comments may themselves contain a '}'.
private def braceBody (f : Flags) (cs : List Char) : Option (List Char × List Char) :=
  if f.verbose then go cs [] false else through '}' cs
where
  go : List Char → List Char → Bool → Option (List Char × List Char)
    | [], _, _ => none
    | c :: rest, acc, comment =>
      if comment then go rest acc (c != '\n')
      else if c == '}' then some (acc.reverse, rest)
      else if c == '#' then go rest acc true
      else if ReUnicode.space c then go rest acc false
      else go rest (c :: acc) false

private def hexBrace (f : Flags) (cs : List Char) : Option (Nat × List Char) := do
  let (ds, tail) ← braceBody f cs
  if ds.isEmpty then none else
    let n ← ds.foldlM (fun n c => do
      let d ← hexVal c
      let n := 16 * n + d
      if n > 0x10ffff then none else some n) 0
    return (n, tail)

private def hexEscape (f : Flags) (w : Nat) (cs : List Char) : Option (Escape × List Char) := do
  let (braced, n, tail) ← match skip f cs with
    | '{' :: rest => do
      let (n, tail) ← hexBrace f rest
      pure (true, n, tail)
    | rest => do
      let (n, tail) ← hexFixed f w rest 0
      pure (false, n, tail)
  if n > 0x10ffff || (0xd800 ≤ n && n ≤ 0xdfff) then none
  else return (.lit (Char.ofNat n) (!braced && w == 2), tail)

private def perl (f : Flags) (ch : Char) : Pred :=
  let d := if f.unicode then ReUnicode.digit else asciiDigit
  let s := if f.unicode then ReUnicode.space else asciiSpace
  match ch with
  | 'd' => d
  | 'D' => polar true d
  | 's' => s
  | 'S' => polar true s
  | 'w' => word f
  | _ => polar true (word f)

private def propEscape (f : Flags) (neg : Bool) (cs : List Char) : Option (Escape × List Char) := do
  if !f.unicode then none else
    let (name, tail) ← match skip f cs with
      | '{' :: rest => braceBody f rest
      | c :: rest => some ([c], rest)
      | [] => none
    let (invert, p) ← ReUnicode.property? (String.ofList name)
    return (.cls (polar (neg != invert) (foldPred f p)), tail)

private def boundaryEscape (f : Flags) (cs : List Char) : Escape × List Char :=
  let w := match cs with
    | '{' :: rest => do
      let (xs, tail) ← braceBody f rest
      let which ← match String.ofList xs with
        | "start" => some WordTest.start
        | "end" => some .stop
        | "start-half" => some .startHalf
        | "end-half" => some .stopHalf
        | _ => none
      pure (which, tail)
    | _ => none
  let (which, tail) := w.getD (.boundary, cs)
  (.anchor (checkWord f which), tail)

-- Input starts just after the backslash. Do not skip whitespace here:
-- an escaped space or hash remains a literal in extended mode.
def escape (f : Flags) : List Char → Option (Escape × List Char)
  | [] => none
  | c :: cs =>
    match c with
    | 'a' => some (.lit (Char.ofNat 7) false, cs)
    | 'f' => some (.lit (Char.ofNat 12) false, cs)
    | 't' => some (.lit '\t' false, cs)
    | 'n' => some (.lit '\n' false, cs)
    | 'r' => some (.lit '\r' false, cs)
    | 'v' => some (.lit (Char.ofNat 11) false, cs)
    | 'x' => hexEscape f 2 cs
    | 'u' => hexEscape f 4 cs
    | 'U' => hexEscape f 8 cs
    | 'A' => some (.anchor (fun l _ => l.isNone), cs)
    | 'z' => some (.anchor (fun _ r => r.isNone), cs)
    | 'b' => some (boundaryEscape f cs)
    | 'B' => some (.anchor (checkWord f .nonBoundary), cs)
    | '<' => some (.anchor (checkWord f .start), cs)
    | '>' => some (.anchor (checkWord f .stop), cs)
    | 'd' | 'D' | 's' | 'S' | 'w' | 'W' => some (.cls (perl f c), cs)
    | 'p' | 'P' => propEscape f (c == 'P') cs
    | _ =>
      if c.toNat < 128 && !asciiAlpha c && !asciiDigit c then some (.lit c false, cs)
      else none

end Amber.ReSyntax

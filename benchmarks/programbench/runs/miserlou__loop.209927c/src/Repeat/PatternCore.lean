import Repeat.PatternUnicode
namespace Repeat.PatternCore

abbrev Pred := Char → Bool

structure Flags where
  insensitive : Bool := false
  multiline : Bool := false
  dotAll : Bool := false
  crlf : Bool := false
  unicode : Bool := true
  verbose : Bool := false
  deriving Inhabited

def Flags.closeCase (f : Flags) (p : Pred) : Pred :=
  if f.insensitive then PatternUnicode.folded f.unicode p else p

def literal (f : Flags) (c : Char) : Pred := f.closeCase (· == c)
def asciiWord (c : Char) : Bool := c.isAlphanum || c == '_'
def asciiSpace (c : Char) : Bool := c == ' ' || (9 <= c.toNat && c.toNat <= 13)
def wordChar (u : Bool) : Pred := if u then PatternUnicode.word else asciiWord

def perl (f : Flags) (k : Char) : Pred :=
  let p : Pred := match k.toLower with
    | 's' => if f.unicode then PatternUnicode.whiteSpace else asciiSpace
    | 'd' => if f.unicode then PatternUnicode.decimal else Char.isDigit
    | _ => wordChar f.unicode
  if k.isUpper then fun c => !(p c) else p

inductive Assertion where
  | textStart | textEnd | lineStart | lineEnd
  | boundary | nonBoundary | wordStart | wordEnd | wordStartHalf | wordEndHalf
  deriving Inhabited

def asserted (f : Flags) (a : Assertion) (l r : Option Char) : Bool :=
  let w := fun (c : Option Char) => c.any (wordChar f.unicode)
  match a with
  | .textStart => l.isNone
  | .textEnd => r.isNone
  | .lineStart => l.isNone || (f.multiline &&
      (l == some '\n' || (f.crlf && l == some '\r' && r != some '\n')))
  | .lineEnd => r.isNone || (f.multiline && (if f.crlf then
      r == some '\r' || (r == some '\n' && l != some '\r') else r == some '\n'))
  | .boundary => w l != w r
  | .nonBoundary => w l == w r
  | .wordStart => !w l && w r
  | .wordEnd => w l && !w r
  | .wordStartHalf => !w l
  | .wordEndHalf => !w r

inductive Expr where
  | empty
  | atom (test : Pred)
  | check (f : Flags) (a : Assertion)
  | cat (left right : Expr)
  | either (left right : Expr)
  | times (e : Expr) (lo : Nat) (hi : Option Nat)

-- Each endpoint set is sorted without duplicates. Merge implements either
-- union or left difference and never enumerates the paths to an endpoint.
private def mergeAux (both : Bool) : Nat → List Nat → List Nat → List Nat → List Nat
  | _, [], ys, acc => acc.reverseAux (if both then ys else [])
  | _, xs, [], acc => acc.reverseAux xs
  | 0, xs, _, acc => acc.reverseAux xs
  | k+1, x::xs, y::ys, acc =>
    if x < y then mergeAux both k xs (y::ys) (x::acc)
    else if x == y then mergeAux both k xs ys (if both then x::acc else acc)
    else mergeAux both k (x::xs) ys (if both then y::acc else acc)

private def merge (both : Bool) (xs ys : List Nat) :=
  mergeAux both (xs.length + ys.length) xs ys []

private def exactSteps (step : List Nat → List Nat) : Nat → List Nat → List Nat
  | 0, xs => xs
  | _+1, [] => []
  | n+1, xs =>
    let ys := step xs
    if xs == ys then xs else exactSteps step n ys

private def closureSteps (step : List Nat → List Nat) :
    Nat → List Nat → List Nat → List Nat
  | 0, seen, _ => seen
  | _+1, seen, [] => seen
  | n+1, seen, batch =>
    let fresh := merge false (step batch) seen
    if fresh.isEmpty then seen else closureSteps step n (merge true seen fresh) fresh

def endpoints (s : Array Char) : Expr → List Nat → List Nat
  | .empty, xs => xs
  | .atom p, xs => xs.filterMap fun i => if s[i]?.any p then some (i+1) else none
  | .check f a, xs => xs.filter fun i =>
      asserted f a (if i == 0 then none else s[i-1]?) s[i]?
  | .cat a b, xs => endpoints s b (endpoints s a xs)
  | .either a b, xs => merge true (endpoints s a xs) (endpoints s b xs)
  | .times a lo hi, xs =>
    let step := endpoints s a
    -- Endpoint indices never decrease. Any path of more than size positive
    -- or zero steps has a self-loop; extra traversals can be padded there.
    let bound := s.size + 1
    let first := exactSteps step (min lo bound) xs
    closureSteps step (hi.elim bound (fun h => min (h-lo) bound)) first first

def search (e : Expr) (input : String) : Bool :=
  let s := input.toList.toArray
  !(endpoints s e (List.range (s.size + 1))).isEmpty

structure Cursor where
  rest : List Char
  pos : Nat := 0
  deriving Inhabited

def Cursor.advance (c : Cursor) (n : Nat := 1) : Cursor :=
  ⟨c.rest.drop n, c.pos + n⟩

private def omitCount (comment : Bool) : List Char → Nat
  | [] => 0
  | c::cs =>
    if comment then 1 + omitCount (c != '\n') cs
    else if c == '#' then 1 + omitCount true cs
    else if PatternUnicode.whiteSpace c then 1 + omitCount false cs
    else 0

def Cursor.space (c : Cursor) (f : Flags) : Cursor :=
  if f.verbose then c.advance (omitCount false c.rest) else c

structure ErrAt where
  lo : Nat
  hi : Nat
  why : String
  prior : Option (Nat × Nat) := none
  deriving Inhabited, Repr

abbrev Result := Except ErrAt

def bad (lo hi : Nat) (why : String) : Result α :=
  .error { lo, hi, why }

def copies (n : Nat) (c : Char) : String := String.ofList (List.replicate n c)

private def lineCol (cs : List Char) (n : Nat) : Nat × Nat :=
  (cs.take n).foldl (fun (l,k) c => if c == '\n' then (l+1,0) else (l,k+1)) (0,0)

def explain (pattern : String) (e : ErrAt) : String := Id.run do
  let spans := e.prior.toList ++ [(e.lo, e.hi)]
  let lines := pattern.splitOn "\n"
  let multi := lines.length > 1
  let width := (toString lines.length).length
  let divider := copies 79 '~' ++ "\n"
  let mut msg := "regex parse error:\n" ++ (if multi then divider else "")
  let mut start := 0
  for (line, j) in lines.zipIdx do
    if multi && j+1 == lines.length && line.isEmpty then break
    let hasLF := j+1 < lines.length
    let display := if hasLF && line.endsWith "\r" then (line.dropEnd 1).toString else line
    let addr := toString (j+1)
    let lead := if multi then copies (width - addr.length) ' ' ++ addr ++ ": " else "    "
    msg := msg ++ lead ++ display ++ "\n"
    let mut marks := ""
    for (a,b) in spans do
      if start <= a && b <= start + line.length then
        marks := marks ++ copies (a - start - marks.length) ' ' ++ copies (max 1 (b-a)) '^'
    if !marks.isEmpty then msg := msg ++ copies lead.length ' ' ++ marks ++ "\n"
    start := start + line.length + 1
  if multi then
    msg := msg ++ divider
    for (a,b) in spans do
      let (l,k) := lineCol pattern.toList a
      let (l',k') := lineCol pattern.toList b
      if l != l' then
        msg := msg ++ "on line " ++ toString (l+1) ++ " (column " ++ toString (k+1) ++
          ") through line " ++ toString (l'+1) ++ " (column " ++ toString k' ++ ")\n"
  return msg ++ "error: " ++ e.why

end Repeat.PatternCore

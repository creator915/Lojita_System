import Richgo.Unicode
namespace Richgo.Regex

private abbrev RunePred := Char → Bool
private abbrev Assertion := Option Char → Option Char → Bool

private inductive Expr where
  | eps
  | rune (p : RunePred)
  | check (p : Assertion)
  | cat (a b : Expr)
  | alt (a b : Expr)
  | rep (body : Expr) (lo : Nat) (hi : Option Nat)
deriving Inhabited

private inductive Inst where
  | accept
  | takeRune (p : RunePred) (next : Nat)
  | check (p : Assertion) (next : Nat)
  | fork (left right : Nat)
deriving Inhabited

/-- An immutable Thompson NFA; there are no capture registers or path priorities. -/
structure Compiled where
  private mk ::
  private code : Array Inst
  private entry : Nat
deriving Inhabited

private def emit (i : Inst) : StateM (Array Inst) Nat :=
  modifyGet fun code => (code.size, code.push i)

-- Build backwards: k is the instruction immediately after the expression.
private def build : Expr → Nat → StateM (Array Inst) Nat
  | .eps, k => pure k
  | .rune p, k => emit (.takeRune p k)
  | .check p, k => emit (.check p k)
  | .cat a b, k => do build a (← build b k)
  | .alt a b, k => do emit (.fork (← build a k) (← build b k))
  | .rep e lo hi, k => do
    match hi with
    | none =>
      let split ← emit (.fork k k)
      let body ← build e split
      modify fun code => code.setIfInBounds split (.fork body k)
      let mut head := if lo == 0 then split else body
      for _ in [:lo-1] do head ← build e head
      return head
    | some n =>
      let mut head := k
      for _ in [:n-lo] do head ← emit (.fork (← build e head) k)
      for _ in [:lo] do head ← build e head
      return head

private def assemble (e : Expr) : Compiled :=
  let (entry, code) := (build e 0).run #[.accept]
  ⟨code, entry⟩

private inductive Frontier where
  | found
  | advance (marks : Array Nat) (seeds : List Nat)

-- marks[i] = epoch means i has already run at this exact text boundary.
-- Only a first visit enqueues epsilon successors (at most two per instruction).
private def visit (code : Array Inst) (prev cur : Option Char) (epoch : Nat) :
    Nat → List Nat → Array Nat → List Nat → Frontier
  | 0, _, marks, seeds | _, [], marks, seeds => .advance marks seeds
  | fuel+1, i::todo, marks, seeds =>
    if marks[i]? == some epoch then visit code prev cur epoch fuel todo marks seeds
    else
      let marks := marks.setIfInBounds i epoch
      match code[i]? with
      | some .accept => .found
      | some (.fork a b) => visit code prev cur epoch fuel (a::b::todo) marks seeds
      | some (.check p k) =>
        visit code prev cur epoch fuel (if p prev cur then k::todo else todo) marks seeds
      | some (.takeRune p k) =>
        visit code prev cur epoch fuel todo marks (if cur.any p then k::seeds else seeds)
      | none => visit code prev cur epoch fuel todo marks seeds

/-- True if any substring matches, including an empty match at either end. -/
def «matches» (compiled : Compiled) (line : String) : Bool := Id.run do
  let mut marks := Array.replicate compiled.code.size 0
  let mut seeds := []
  let mut prev := none
  let mut epoch := 1
  -- At most |code| seeds from the previous rune, one fresh entry for substring
  -- search, and at most 2 * |code| more work items during epsilon closure.
  let step := fun prev cur epoch marks seeds =>
    visit compiled.code prev cur epoch (3 * compiled.code.size + 1)
      (compiled.entry :: seeds) marks []
  for c in line do
    match step prev (some c) epoch marks seeds with
    | .found => return true
    | .advance ms ss => marks := ms; seeds := ss
    prev := some c
    epoch := epoch + 1
  return match step prev none epoch marks seeds with
    | .found => true
    | .advance .. => false

private abbrev Parsed (α : Type) := α × List Char
private structure Flags where
  icase : Bool := false
  multi : Bool := false
  dotNL : Bool := false

private def inRange (lo hi : Char) : RunePred := fun c => lo ≤ c && c ≤ hi
private def word (c : Char) := c.isAlphanum || c == '_'
private def hex (c : Char) := c.isDigit || inRange 'a' 'f' c.toLower
private def signed (neg : Bool) (p : RunePred) : RunePred := if neg then fun c => !(p c) else p
private def folded (icase : Bool) (p : RunePred) : RunePred :=
  if icase then Richgo.Unicode.withFold p else p

private def posix : String → Option RunePred
  | "alnum" => some Char.isAlphanum
  | "alpha" => some Char.isAlpha
  | "ascii" => some (fun c => c.toNat < 128)
  | "blank" => some (fun c => c == ' ' || c == '\t')
  | "cntrl" => some (fun c => c.toNat < 32 || c.toNat == 127)
  | "digit" => some Char.isDigit
  | "graph" => some (inRange '!' '~')
  | "lower" => some (inRange 'a' 'z')
  | "print" => some (inRange ' ' '~')
  | "punct" => some (fun c => inRange '!' '~' c && !c.isAlphanum)
  | "space" => some (fun c => c == ' ' || inRange '\t' '\r' c)
  | "upper" => some (inRange 'A' 'Z')
  | "word"  => some word
  | "xdigit" => some hex
  | _ => none

private def shorthand : Char → Option RunePred
  | 'd' => some Char.isDigit
  | 'w' => some word
  | 's' => some (fun c => c == ' ' || c == '\t' || c == '\n' || c == '\r' || c.toNat == 12)
  | _ => none

private def caret : List Char → Bool × List Char
  | '^' :: cs => (true, cs)
  | cs => (false, cs)

-- Only advertise properties for which the closed world has character data.
private def property (icase neg : Bool) (cs : List Char) : Option (Parsed RunePred) := do
  let (inv, name, rest) ← match cs with
    | '{'::s => do
      let (inv, s) := caret s
      let (name, r) := s.span (fun c => c.isAlphanum || c == '_')
      let '}'::r := r | none
      some (inv, String.ofList name, r)
    | c::s => some (false, String.singleton c, s)
    | [] => none
  let p ← Richgo.Unicode.property name
  return (signed (neg != inv) (folded icase p), rest)

private def hexVal (c : Char) : Nat :=
  if c.isDigit then c.toNat - 48 else c.toLower.toNat - 97 + 10

private def readHex : List Char → Option (Parsed Char)
  | '{'::s => do
    let (ds, s) := s.span hex
    let '}'::r := s | none
    guard (!ds.isEmpty)
    let n := ds.foldl (fun v d => min 0x110000 (16*v + hexVal d)) 0
    guard (n ≤ 0x10ffff && !(0xd800 ≤ n && n ≤ 0xdfff))
    return (Char.ofNat n, r)
  | a::b::r => do
    guard (hex a && hex b)
    return (Char.ofNat (16 * hexVal a + hexVal b), r)
  | _ => none

private def octTail : Nat → Nat → List Char → Nat × List Char
  | n+1, v, c::s =>
    if inRange '0' '7' c then octTail n (8*v + c.toNat - 48) s else (v, c::s)
  | _, v, s => (v, s)

private inductive Piece where
  | lit (c : Char)
  | set (p : RunePred)

private def Piece.pred (ic : Bool) : Piece → RunePred
  | .lit a => folded ic (· == a)
  | .set p => p

private def escape (ic : Bool) : List Char → Option (Parsed Piece)
  | [] => none
  | c::s => do
    if let some p := shorthand c.toLower then
      return (.set (signed (c != c.toLower) (folded ic p)), s)
    if c == 'p' || c == 'P' then
      let (p, r) ← property ic (c == 'P') s
      return (.set p, r)
    if c == 'x' then
      let (a, r) ← readHex s
      return (.lit a, r)
    if inRange '0' '7' c then
      guard (c == '0' || s.head?.any (inRange '0' '7'))
      let (v, r) := octTail 2 (c.toNat - 48) s
      return (.lit (Char.ofNat v), r)
    let a ← match c with
      | 'a' => some (Char.ofNat 7)
      | 'f' => some (Char.ofNat 12)
      | 'n' => some '\n'
      | 'r' => some '\r'
      | 't' => some '\t'
      | 'v' => some (Char.ofNat 11)
      | _ => if c.toNat < 128 && !c.isAlphanum then some c else none
    return (.lit a, s)

private def classPiece (ic : Bool) : List Char → Option (Parsed Piece)
  | '\\'::s => escape ic s
  | '['::':'::s => do
    let (neg, r) := caret s
    let (name, r) := r.span fun c => c != ':' && c != ']'
    if let ':'::']'::r := r then
      let p ← posix (String.ofList name)
      return (.set (signed neg (folded ic p)), r)
    return (.lit '[', ':'::s)
  | c::s => some (.lit c, s)
  | [] => none

private def readClass (ic neg : Bool) : Nat → List RunePred → List Char → Option (Parsed Expr)
  | 0, _, _ => none
  | fuel+1, acc, cs => do
    if let ']'::rest := cs then
      if !acc.isEmpty then return (.rune (signed neg (fun c => acc.any (· c))), rest)
    let (a, rest) ← classPiece ic cs
    if let (.lit lo, '-'::hi::more) := (a, rest) then
      if hi != ']' then
        let (.lit hi, rest) ← classPiece ic (hi::more) | none
        guard (lo ≤ hi)
        return ← readClass ic neg fuel (folded ic (inRange lo hi) :: acc) rest
    readClass ic neg fuel (a.pred ic :: acc) rest

private def decimal (cs : List Char) : Option (Parsed Nat) := do
  let (ds, r) := cs.span Char.isDigit
  guard (!ds.isEmpty)
  if let '0'::_::_ := ds then none
  else return (ds.foldl (fun n c => min 1001 (10*n + c.toNat - 48)) 0, r)

-- A malformed brace expression (unlike a well-formed but excessive count)
-- is literal text, e.g. x{y} or x{01}.
private def quantifier : List Char → Option (Parsed (Nat × Option Nat))
  | '*'::r => some ((0, none), r)
  | '+'::r => some ((1, none), r)
  | '?'::r => some ((0, some 1), r)
  | '{'::cs => do
    let (lo, cs) ← decimal cs
    match cs with
    | '}'::r => return ((lo, some lo), r)
    | ','::'}'::r => return ((lo, none), r)
    | ','::cs =>
      let (hi, '}'::r) ← decimal cs | none
      return ((lo, some hi), r)
    | _ => none
  | _ => none

private def readFlags (f : Flags) (on anyFlag : Bool) :
    List Char → Option (Parsed (Flags × Bool))
  | ':'::r => if anyFlag then some ((f, true), r) else none
  | ')'::r => if anyFlag then some ((f, false), r) else none
  | '-'::r => if on then readFlags f false false r else none
  | 'i'::r => readFlags { f with icase := on } on true r
  | 'm'::r => readFlags { f with multi := on } on true r
  | 's'::r => readFlags { f with dotNL := on } on true r
  | 'U'::r => readFlags f on true r -- greediness does not affect existence
  | _ => none

-- true opens a new group; false applies a flag directive to the current group.
private def openGroup (f : Flags) : List Char → Option (Parsed (Flags × Bool))
  | '?'::'P'::'<'::cs | '?'::'<'::cs => do
    let (name, '>'::r) := cs.span word | none
    guard (!name.isEmpty)
    return ((f, true), r)
  | '?'::':'::r => some ((f, true), r)
  | '?'::r => readFlags f true false r
  | r => some ((f, true), r)

private structure Frame where
  flags : Flags := {}
  alternatives : Option Expr := none
  before : Expr := .eps
  atom : Option Expr := none
  quantified : Bool := false

private def Frame.sequence (f : Frame) : Expr :=
  match f.before, f.atom with
  | a, none | a, some .eps => a
  | .eps, some b => b
  | a, some b => .cat a b

private def Frame.finish (f : Frame) : Expr :=
  match f.alternatives with
  | none => f.sequence
  | some a => .alt a f.sequence

private def Frame.push (f : Frame) (e : Expr) : Frame :=
  { f with before := f.sequence, atom := some e, quantified := false }

private def Frame.pushChar (f : Frame) (c : Char) : Frame :=
  f.push (.rune ((Piece.lit c).pred f.flags.icase))

private def quoted (f : Frame) : List Char → Parsed Frame
  | [] => (f, [])
  | '\\'::'E'::r => (f, r)
  | c::r => quoted (f.pushChar c) r

private def edge (beginning multi : Bool) : Expr :=
  let atEdge := fun (c : Option Char) => c.isNone || (multi && c == some '\n')
  if beginning then .check (fun l _ => atEdge l) else .check (fun _ r => atEdge r)

-- One iteration consumes at least one source rune. Class/escape/group
-- scanners return suffixes of that input, so this bound is not a search cutoff.
private def parse : Nat → Frame → List Frame → List Char → Option Expr
  | 0, _, _, _ => none
  | fuel+1, f, stack, cs => do
    let next := fun f r => parse fuel f stack r
    let add := fun e r => next (f.push e) r
    if let some ((lo, hi), r) := quantifier cs then
      let e ← f.atom
      guard (!f.quantified && lo ≤ 1000 && hi.all (fun n => lo ≤ n && n ≤ 1000))
      let r := match r with | '?'::r => r | _ => r
      return ← next { f with atom := some (.rep e lo hi), quantified := true } r
    match cs with
    | [] => if stack.isEmpty then some f.finish else none
    | '('::r =>
      let ((flags, opens), r) ← openGroup f.flags r
      if opens then parse fuel { flags } (f::stack) r else next { f with flags } r
    | ')'::r =>
      let parent::stack := stack | none
      parse fuel (parent.push f.finish) stack r
    | '|'::r => next { flags := f.flags, alternatives := some f.finish } r
    | '.'::r => add (.rune (if f.flags.dotNL then fun _ => true else (· != '\n'))) r
    | '^'::r => add (edge true f.flags.multi) r
    | '$'::r => add (edge false f.flags.multi) r
    | '['::r =>
      let (neg, s) := caret r
      let (e, r) ← readClass f.flags.icase neg fuel [] s
      add e r
    | '\\'::'A'::r => add (edge true false) r
    | '\\'::'z'::r => add (edge false false) r
    | '\\'::'Q'::r =>
      let (f, r) := quoted f r
      next f r
    | '\\'::'b'::r => add (.check fun l r => l.any word != r.any word) r
    | '\\'::'B'::r => add (.check fun l r => l.any word == r.any word) r
    | '\\'::r =>
      let (a, r) ← escape f.flags.icase r
      add (.rune (a.pred f.flags.icase)) r
    | c::r => next (f.pushChar c) r

-- Bound nested counted-repeat expansion, not just the individual bounds.
private def repeatLimitOK : Expr → Nat → Bool
  | .cat a b, n | .alt a b, n => repeatLimitOK b n && repeatLimitOK a n
  | .rep e lo hi, n =>
    let copies := max 1 (hi.getD lo)
    copies ≤ n && repeatLimitOK e (n / copies)
  | _, _ => true

/-- Compile a removal pattern. Supports rune ranges, ASCII Perl/POSIX classes,
    grouping, alternation, counted repeats (limit 1000), assertions, quoting
    and scoped i/m/s/U flags. Character properties use ranges and Unicode
    simple case folding.
    Unsupported escapes and group forms return none. -/
def compile (pattern : String) : Option Compiled := do
  let cs := pattern.toList
  let e ← parse (cs.length + 1) {} [] cs
  guard (repeatLimitOK e 1000)
  return assemble e

end Richgo.Regex

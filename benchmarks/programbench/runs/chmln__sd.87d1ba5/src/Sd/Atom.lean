import Sd.Types
import Sd.Unicode
namespace Sd.Atom

open Sd.Types

private def fill (n : Nat) (c : Char) : String :=
  String.ofList (List.replicate n c)

private def ruler (marks : List Span) (offset width : Nat) : String :=
  let localMarks := marks.filterMap fun (lo, hi) =>
    let left := max offset lo
    let right := min (offset + width + 1) hi
    if left < right then some (left - offset, right - offset) else none
  let last := localMarks.foldl (fun n r => max n r.2) 0
  String.ofList <| (List.range last).map fun k =>
    if localMarks.any (fun r => r.1 ≤ k && k < r.2) then '^' else ' '

private def rowsWithMarks (marks : List Span) (digits : Nat) :
    List String → Nat → Nat → List String → List String
  | [], _, _, acc => acc.reverse
  | row :: rows, n, offset, acc =>
    let label := toString n
    -- splitOn retains a final empty field. LF terminates the preceding
    -- display row; the logical row after it is only used for positions.
    if row.isEmpty && rows.isEmpty then acc.reverse else
    let shown := if !rows.isEmpty && row.endsWith "\r" then String.ofList row.toList.dropLast else row
    let drawn := fill (digits - label.length) ' ' ++ label ++ ": " ++ shown ++ "\n"
    let pointer := ruler marks offset row.length
    let acc := drawn :: acc
    let acc := if pointer.isEmpty then acc else (fill (digits + 2) ' ' ++ pointer ++ "\n") :: acc
    rowsWithMarks marks digits rows (n+1) (offset + row.length + 1) acc

-- Row is one-based, column zero-based; LF belongs to the preceding row.
private def lineCol : List String → Nat → Nat → Nat × Nat
  | [], row, i => (row, i)
  | s :: ss, row, i =>
    if i ≤ s.length then (row, i) else lineCol ss (row+1) (i - s.length - 1)

private def displayMarks (rows : List String) (spans : List Span) : List Span × List String :=
  spans.foldr (fun (lo, hi) (marks, notes) =>
    let (l, c) := lineCol rows 1 lo
    let (r, d) := lineCol rows 1 hi
    if l == r then ((lo, max (lo+1) hi) :: marks, notes)
    else
      let note := "on line " ++ toString l ++ " (column " ++ toString (c+1) ++
        ") through line " ++ toString r ++ " (column " ++ toString d ++ ")\n"
      (marks, note :: notes)) ([], [])

/-- Render one or more disjoint source spans, e.g. the two sites of a duplicate name. -/
def errSpans (cs : Array Char) (spans : List Span) (reason : String) : String :=
  let spans := if spans.isEmpty then [(0, 0)] else spans
  let spans := spans.map fun (lo, hi) =>
    let l := min lo cs.size
    (l, max l (min hi cs.size))
  let s := String.ofList cs.toList
  let rows := s.splitOn "\n"
  let (marks, notes) := displayMarks rows spans
  let body :=
    if rows.length ≤ 1 then
      "    " ++ s ++ "\n    " ++ ruler marks 0 cs.size ++ "\n"
    else
      let bar := fill 79 '~' ++ "\n"
      let count := rows.length - (if s.endsWith "\n" then 1 else 0)
      bar ++ String.join (rowsWithMarks marks (toString count).length rows 1 0 []) ++ bar ++
        String.join notes
  "error: invalid regex regex parse error:\n" ++ body ++ "error: " ++ reason ++ "\n"

/-- Indices count pattern scalars. A zero-width span still points to a column (possibly EOF). -/
def err (cs : Array Char) (lo hi : Nat) (reason : String) : String :=
  errSpans cs [(lo, hi)] reason

private def slice (cs : Array Char) (lo hi : Nat) : String :=
  String.ofList (cs.extract lo hi).toList

private def asciiLetter (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')

private def xspace (c : Char) : Bool :=
  let n := c.toNat
  (9 ≤ n && n ≤ 13) || n == 32 || n == 0x85 || n == 0xA0 || n == 0x1680 ||
  (0x2000 ≤ n && n ≤ 0x200A) || n == 0x2028 || n == 0x2029 || n == 0x202F ||
  n == 0x205F || n == 0x3000

private def skipAux (cs : Array Char) : Nat → Nat → Bool → Nat
  | 0, i, _ => i
  | fuel+1, i, inComment =>
    match cs[i]? with
    | none => i
    | some c =>
      if inComment || c == '#' || xspace c then
        skipAux cs fuel (i+1) ((inComment || c == '#') && c != '\n')
      else i

private def skip (cs : Array Char) (f : Flags) (i : Nat) : Nat :=
  if f.ignoreSpace then skipAux cs (cs.size - i) i false else i

private def incomplete := "incomplete escape sequence, reached end of pattern prematurely"
private def noUnicode := "Unicode not allowed here"

private def hexDigit (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

private def finishHex (cs : Array Char) (f : Flags) (byte : Bool) (start digitsEnd stop n : Nat) :
    Except String (Rx × Nat) :=
  if n > 0x10FFFF || (0xD800 ≤ n && n ≤ 0xDFFF) then
    .error (err cs start digitsEnd "hexadecimal literal is not a Unicode scalar value")
  else
    let c := Char.ofNat n
    if byte && !f.unicode && n ≥ 128 then .ok (.cls (.single c) f, stop)
    else .ok (.lit c f, stop)

private def fixedHex (cs : Array Char) (f : Flags) (byte : Bool) (start : Nat) :
    Nat → Nat → Nat → Except String (Rx × Nat)
  | 0, i, n => finishHex cs f byte start i i n
  | k+1, i, n =>
    let j := skip cs f i
    match cs[j]? with
    | none => .error (err cs j j incomplete)
    | some c =>
      match hexDigit c with
      | none => .error (err cs j (j+1) "invalid hexadecimal digit")
      | some d => fixedHex cs f byte start k (j+1) (16*n + d)

private def bracedHex (cs : Array Char) (f : Flags) (brace : Nat) :
    Nat → Nat → Nat → Bool → Except String (Rx × Nat)
  | 0, i, _, _ => .error (err cs brace i incomplete)
  | fuel+1, i, n, seen =>
    let j := skip cs f i
    match cs[j]? with
    | none => .error (err cs brace j incomplete)
    | some '}' =>
      if seen then finishHex cs f false (skip cs f (brace+1)) j (j+1) n
      else .error (err cs brace (j+1) "hexadecimal literal empty")
    | some c =>
      match hexDigit c with
      | none => .error (err cs j (j+1) "invalid hexadecimal digit")
      | some d =>
        bracedHex cs f brace fuel (j+1) (min 0x110000 (16*n + d)) true

private def readHex (cs : Array Char) (idx : Nat) (f : Flags) (width : Nat) :
    Except String (Rx × Nat) :=
  let first := skip cs f (idx+2)
  if cs[first]? == some '{' then
    bracedHex cs f first (cs.size - first) (first+1) 0 false
  else fixedHex cs f (width == 2) first width first 0

private def withNeg (inv : Bool) (s : Cls) : Cls := if inv then .neg s else s

-- Collect the text between braces. Only extended-mode trivia is elided;
-- casing, aliases and property/value syntax are for the Unicode module.
private def scanText (cs : Array Char) (f : Flags) (takeChar : Char → Bool) :
    Nat → Nat → List Char → String × Nat
  | 0, i, acc => (String.ofList acc.reverse, i)
  | fuel+1, i, acc =>
    let j := skip cs f i
    match cs[j]? with
    | none => (String.ofList acc.reverse, j)
    | some c =>
      if takeChar c then scanText cs f takeChar fuel (j+1) (c :: acc)
      else (String.ofList acc.reverse, j)

private def propertyRx (cs : Array Char) (f : Flags) (inv : Bool) (idx stop : Nat) (raw : String) :
    Except String (Rx × Nat) :=
  if f.syntaxOnly then .ok (.cls (withNeg inv (.prop ("p:" ++ raw))) f, stop)
  else if !f.unicode then .error (err cs idx stop noUnicode)
  else if Sd.Unicode.known raw then .ok (.cls (withNeg inv (.prop ("p:" ++ raw))) f, stop)
  else .error (err cs idx stop (Sd.Unicode.badProperty raw))

private def readProp (cs : Array Char) (idx : Nat) (f : Flags) (inv : Bool) :
    Except String (Rx × Nat) :=
  let first := skip cs f (idx+2)
  match cs[first]? with
  | none => .error (err cs first first incomplete)
  | some '{' =>
    let (name, j) := scanText cs f (· != '}') (cs.size - first) (first+1) []
    if cs[j]? == some '}' then propertyRx cs f inv idx (j+1) name
    else .error (err cs j j incomplete)
  | some '\\' => .error (err cs idx (first+1) "invalid Unicode character class")
  | some c => propertyRx cs f inv idx (first+1) (String.singleton c)

private def readBoundary (cs : Array Char) (idx : Nat) (f : Flags) : Except String (Rx × Nat) :=
  let stop := idx+2
  let brace := skip cs f stop
  let first := skip cs f (brace+1)
  let plain : Except String (Rx × Nat) := .ok (.pos .boundary f, stop)
  if cs[brace]? != some '{' then plain else
  -- A counted repetition, e.g. \b{2}, belongs to the surrounding parser.
  match cs[first]? with
  | some c =>
    if asciiLetter c || c == '-' then
      let (name, j) := scanText cs f (fun t => asciiLetter t || t == '-') (cs.size - brace) first []
      if cs[j]? != some '}' then
        .error (err cs brace j "special word boundary assertion is either unclosed or contains an invalid character")
      else
        let a : Option PosTest := match name with
          | "start" => some .wordStart
          | "end" => some .wordEnd
          | "start-half" => some .startHalf
          | "end-half" => some .endHalf
          | _ => none
        match a with
        | some p => .ok (.pos p f, j+1)
        | none => .error (err cs first j
            "unrecognized special word boundary assertion, valid choices are: start, end, start-half or end-half")
    else plain
  | none => .error (err cs idx first
      "found either the beginning of a special word boundary or a bounded repetition on a \\b with an opening brace, but no closing brace")

/-- Parse an escape beginning at the backslash. The returned index excludes
    trailing extended-mode trivia. Fixed two-digit byte escapes above ASCII
    retain their byte identity in non-Unicode mode. -/
def escape (cs : Array Char) (idx : Nat) (f : Flags) : Except String (Rx × Nat) :=
  let stop := idx+2
  let lit (c : Char) : Except String (Rx × Nat) := .ok (.lit c f, stop)
  let pos (p : PosTest) : Except String (Rx × Nat) := .ok (.pos p f, stop)
  let perl (name : String) (inv : Bool) : Except String (Rx × Nat) :=
    .ok (.cls (withNeg inv (.prop name)) f, stop)
  match cs[idx+1]? with
  | none => .error (err cs idx (idx+1) incomplete)
  | some c =>
    match c with
    | 'x' => readHex cs idx f 2
    | 'u' => readHex cs idx f 4
    | 'U' => readHex cs idx f 8
    | 'p' => readProp cs idx f false
    | 'P' => readProp cs idx f true
    | 'd' => perl "d" false
    | 'D' => perl "d" true
    | 'w' => perl "w" false
    | 'W' => perl "w" true
    | 's' => perl "s" false
    | 'S' => perl "s" true
    | 'A' => pos .start
    | 'z' => pos .finish
    | 'b' => readBoundary cs idx f
    | 'B' => pos .nonBoundary
    | '<' => pos .wordStart
    | '>' => pos .wordEnd
    | 'a' => lit (Char.ofNat 7)
    | 'f' => lit (Char.ofNat 12)
    | 't' => lit '\t'
    | 'n' => lit '\n'
    | 'r' => lit '\r'
    | 'v' => lit (Char.ofNat 11)
    | _ =>
      if '0' ≤ c && c ≤ '9' then .error (err cs idx stop "backreferences are not supported")
      else if c.toNat < 128 && !asciiLetter c then lit c
      else .error (err cs idx stop "unrecognized escape sequence")

private inductive SetOp where
  | intersection | difference | symmetric

private def setOpAt (cs : Array Char) (i : Nat) : Option SetOp :=
  match cs[i]?, cs[i+1]? with
  | some '&', some '&' => some .intersection
  | some '-', some '-' => some .difference
  | some '~', some '~' => some .symmetric
  | _, _ => none

private def SetOp.apply : SetOp → Cls → Cls → Cls
  | .intersection => Cls.inter
  | .difference => Cls.diff
  | .symmetric => Cls.symDiff

private structure RangeHead where
  start : Nat
  stop : Nat
  value : Char
  needsUnicode : Bool

-- One frame per still-open bracket. A segment is the implicit union
-- between explicit operators; base holds the reduced left operand and op.
private structure Frame where
  opening : Nat
  openEnd : Nat
  invert : Bool
  segment : Option Cls := none
  base : Option (Cls × SetOp) := none
  rangeLeft : Option RangeHead := none

private def Frame.add (fr : Frame) (s : Cls) : Frame :=
  let u := match fr.segment with
    | some t => Cls.union t s
    | none => s
  { fr with segment := some u }

private def Frame.reduced (fr : Frame) : Cls :=
  let u := fr.segment.getD .empty
  match fr.base with
  | none => u
  | some (l, op) => op.apply l u

private def Frame.initial (fr : Frame) : Bool :=
  fr.segment.isNone && fr.base.isNone && fr.rangeLeft.isNone

private def afterDashes (cs : Array Char) (f : Flags) : Nat → Nat → Nat
  | 0, i => i
  | fuel+1, i =>
    if cs[i]? == some '-' then afterDashes cs f fuel (skip cs f (i+1)) else i

private def openFrame (cs : Array Char) (f : Flags) (i : Nat) : Frame × Nat :=
  let j := skip cs f (i+1)
  let invert := cs[j]? == some '^'
  let start := if invert then skip cs f (j+1) else j
  -- At the very start dashes stand for themselves, not difference/range.
  let k := afterDashes cs f (cs.size - start) start
  let dashed := start < k
  let leadingClose := !dashed && cs[k]? == some ']'
  let stop := if leadingClose then skip cs f (k+1) else k
  let seg := if dashed then some (Cls.single '-') else if leadingClose then some (.single ']') else none
  -- EOF *while* consuming opening dashes points back to the bracket.
  -- Otherwise an unterminated body marks the whole parsed opening prefix.
  let markEnd := if dashed && k == cs.size then i+1 else stop
  ({ opening := i, openEnd := markEnd, invert, segment := seg }, stop)

private def endLower (cs : Array Char) : Nat → Nat → Nat
  | 0, i => i
  | fuel+1, i =>
    match cs[i]? with
    | some c => if 'a' ≤ c && c ≤ 'z' then endLower cs fuel (i+1) else i
    | none => i

-- Only a complete, known [:name:] inside brackets is special. Failure of
-- this lookahead does not consume anything: the '[' opens a nested class.
private def asciiClass (cs : Array Char) (i : Nat) : Option (Cls × Nat) := do
  guard (cs[i+1]? == some ':')
  let inv := cs[i+2]? == some '^'
  let start := if inv then i+3 else i+2
  -- The longest POSIX name (xdigit) has six letters. A failed
  -- lookahead need not traverse an arbitrarily long unknown name.
  let stop := endLower cs 6 start
  guard (cs[stop]? == some ':' && cs[stop+1]? == some ']')
  let name := slice cs start stop
  guard (["alnum", "alpha", "ascii", "blank", "cntrl", "digit", "graph",
          "lower", "print", "punct", "space", "upper", "word", "xdigit"].contains name)
  return (withNeg inv (.prop ("posix:" ++ name)), stop+2)

-- A class carrying just one member isn't necessarily a *syntactic*
-- literal, e.g. a nested [x]. Track range eligibility independently.
private structure Piece where
  set : Cls
  scalar : Option Char
  start : Nat
  stop : Nat
  needsUnicode : Bool

private def literalPiece (c : Char) (i j : Nat) : Piece :=
  ⟨.single c, some c, i, j, c.toNat ≥ 128⟩

private def escapedPiece (cs : Array Char) (i : Nat) (f : Flags) : Except String Piece := do
  let (a, j) ← escape cs i f
  match a with
  | .lit c _ => return literalPiece c i j
  | .cls (.single c) _ => return ⟨.single c, some c, i, j, false⟩ -- byte escape
  | .cls s _ => return ⟨s, none, i, j, false⟩
  | _ => throw (err cs i j "invalid escape sequence found in character class")

private def rangeLiteralError (cs : Array Char) (p : Piece) : String :=
  err cs p.start p.stop "invalid range boundary, must be a literal"

private def acceptPiece (cs : Array Char) (f : Flags) (fr : Frame) (p : Piece) :
    Except String (Frame × Nat) := do
  if let some left := fr.rangeLeft then
    let some right := p.scalar | throw (rangeLiteralError cs p)
    if right < left.value then
      throw (err cs left.start p.stop "invalid character class range, the start must be <= the end")
    if !f.syntaxOnly && !f.unicode && left.needsUnicode then throw (err cs left.start left.stop noUnicode)
    if !f.syntaxOnly && !f.unicode && p.needsUnicode then throw (err cs p.start p.stop noUnicode)
    return (({ fr with rangeLeft := none } : Frame).add (.range left.value right), p.stop)
  let j := skip cs f p.stop
  if cs[j]? == some '-' && cs[j+1]? != some '-' then
    let k := skip cs f (j+1)
    if k < cs.size && cs[k]? != some ']' then
      let some c := p.scalar | throw (rangeLiteralError cs p)
      return ({ fr with rangeLeft := some ⟨p.start, p.stop, c, p.needsUnicode⟩ }, k)
  if !f.syntaxOnly && !f.unicode && p.needsUnicode then throw (err cs p.start p.stop noUnicode)
  return (fr.add p.set, j)

private def unclosed (cs : Array Char) (fr : Frame) : String :=
  err cs fr.opening fr.openEnd "unclosed character class"

-- Iterative descent: an opening bracket pushes its parent, and a close
-- feeds one piece to that parent. Every iteration advances by at least one
-- source scalar; the input length is a structural bound, not a nesting cap.
private def walkClass (cs : Array Char) (f : Flags) :
    Nat → Nat → Frame → List Frame → Except String (Cls × Nat)
  | 0, _, fr, _ => .error (unclosed cs fr)
  | fuel+1, i, fr, parents => do
    let j := skip cs f i
    let some c := cs[j]? | throw (unclosed cs fr)
    if c == ']' && !fr.initial && fr.rangeLeft.isNone then
      let s := withNeg fr.invert fr.reduced
      match parents with
      | [] => return (s, j+1)
      | parent :: rest =>
        return ← walkClass cs f fuel (j+1) (parent.add s) rest
    -- Only a standalone '[' opens a class. To the right of a range
    -- hyphen it is the literal endpoint '['.
    if c == '[' && fr.rangeLeft.isNone then
      match asciiClass cs j with
      | some (s, endPos) =>
        return ← walkClass cs f fuel endPos (fr.add s) parents
      | none =>
        let (child, k) := openFrame cs f j
        return ← walkClass cs f fuel k child (fr :: parents)
    if fr.rangeLeft.isNone then
      if let some op := setOpAt cs j then
        let fr' := { fr with base := some (fr.reduced, op), segment := none }
        return ← walkClass cs f fuel (j+2) fr' parents
    let p ← if c == '\\' then escapedPiece cs j f else pure (literalPiece c j (j+1))
    let (fr', k) ← acceptPiece cs f fr p
    walkClass cs f fuel k fr' parents

/-- Parse the bracketed class at idx, including its closing bracket but no
    following tokens. Ranges bind first, then implicit union, then the three
    left-associative binary set operators, and finally outer negation. -/
def bracket (cs : Array Char) (idx : Nat) (f : Flags) : Except String (Cls × Nat) :=
  let (fr, start) := openFrame cs f idx
  walkClass cs f (cs.size - idx + 1) start fr []

end Sd.Atom

import Rhit.Types
import Rhit.RegexCore
namespace Rhit.Regex

open Rhit.RegexCore

private structure Bad where
  pos : Nat
  width : Nat
  reason : String

private abbrev Read := Except Bad

private def err {α : Type} (i n : Nat) (msg : String) : Read α :=
  .error ⟨i, max 1 n, msg⟩

private structure Cursor where
  cs : List Char
  pos : Nat

private def Cursor.skip (c : Cursor) (n : Nat := 1) : Cursor := ⟨c.cs.drop n, c.pos+n⟩
private def Cursor.head (c : Cursor) := c.cs.head?
private def Cursor.after (c : Cursor) (p : Char → Bool) : Cursor :=
  c.skip ((c.cs.takeWhile p).length)

private def printBad (pat : String) (b : Bad) : String :=
  let bar := "~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~"
  let pad := String.ofList (List.replicate b.pos ' ')
  let marker := String.ofList (List.replicate b.width '^')
  "Error: StrFilter(InvalidRegex(Syntax(\n" ++ bar ++ "\nregex parse error:\n    " ++
    pat ++ "\n    " ++ pad ++ marker ++ "\nerror: " ++ b.reason ++ "\n" ++ bar ++ "\n)))\n"

private def asciiClass : String → Option (Char → Bool)
  | "alnum" => some Char.isAlphanum
  | "alpha" => some Char.isAlpha
  | "ascii" => some (fun c => c.toNat < 128)
  | "blank" => some (fun c => c == '\t' || c == ' ')
  | "cntrl" => some (fun c => c.toNat < 32 || c.toNat == 127)
  | "digit" => some Char.isDigit
  | "graph" => some (fun c => inRange c.toNat 33 126)
  | "lower" => some Char.isLower
  | "print" => some (fun c => inRange c.toNat 32 126)
  | "punct" => some (fun c => inRange c.toNat 33 126 && !c.isAlphanum)
  | "space" => some (space false)
  | "upper" => some Char.isUpper
  | "word" => some (word false)
  | "xdigit" => some (fun c => c.isDigit || inRange c.toLower.toNat 97 102)
  | _ => none

private def property (name : String) : Option (Char → Bool) :=
  let normalize (s : String) := String.ofList ((s.toLower.toList).filter fun c =>
    c != '_' && c != '-' && c != ' ')
  let ns := (normalize name).splitOn "="
  match ns.getLast? with
  | some "any" => some (fun _ => true)
  | some "ascii" => asciiClass "ascii"
  | some "l" | some "letter" | some "alphabetic" | some "alpha" => some (letter true)
  | some "ll" | some "lowercaseletter" | some "lowercase" => some (fun c =>
      c.isLower || inRange c.toNat 0xe0 0xf6 || inRange c.toNat 0xf8 0xff ||
      inRange c.toNat 0x3b1 0x3c9 || inRange c.toNat 0x430 0x44f)
  | some "lu" | some "uppercaseletter" | some "uppercase" => some (fun c =>
      c.isUpper || inRange c.toNat 0xc0 0xd6 || inRange c.toNat 0xd8 0xde ||
      inRange c.toNat 0x391 0x3ab || inRange c.toNat 0x410 0x42f)
  | some "n" | some "number" | some "nd" | some "decimalnumber" => some (digit true)
  | some "whitespace" | some "space" => some (space true)
  | some "z" | some "separator" => some (fun c => space true c && c.toNat ≥ 32 && c.toNat != 0x85)
  | some "greek" | some "grek" => some (fun c => inRange c.toNat 0x370 0x3ff || inRange c.toNat 0x1f00 0x1fff)
  | some "cyrillic" | some "cyrl" => some (fun c => inRange c.toNat 0x400 0x52f)
  | some "han" | some "hani" => some (fun c => inRange c.toNat 0x4e00 0x9fff || inRange c.toNat 0x3400 0x4dbf)
  | some "latin" | some "latn" => some (fun c => c.isAlpha || (letter true c && c.toNat ≤ 0x24f))
  | _ => none

private def hexVal (x : Char) : Option Nat :=
  if x.isDigit then some (x.toNat - 48)
  else if inRange x.toLower.toNat 97 102 then some (x.toLower.toNat - 87)
  else none

private def readHex (c : Cursor) (digits : Nat) : Read (Char × Cursor) := do
  let braced := c.head == some '{'
  let a := if braced then c.skip else c
  let xs := if braced then a.cs.takeWhile (· != '}') else a.cs.take digits
  let stop := a.skip xs.length
  if (braced && stop.head != some '}') || (!braced && xs.length != digits) then
    err (c.pos-2) (stop.pos+2-c.pos) "incomplete escape sequence, reached end of pattern prematurely"
  else if xs.isEmpty then err a.pos 1 "hexadecimal literal empty"
  else
    let n ← xs.foldlM (fun acc ch => match hexVal ch with
      | some d => pure (acc*16 + d)
      | none => err a.pos xs.length "invalid hexadecimal digit") 0
    if n > 0x10ffff || inRange n 0xd800 0xdfff then
      err a.pos xs.length "hexadecimal literal is not a Unicode scalar value"
    else pure (Char.ofNat n, if braced then stop.skip else stop)

private inductive Escaped where
  | sym (v : Symbol)
  | assertion (p : Option Char → Option Char → Bool)

private def readEscape (f : Flags) (inside : Bool) (c : Cursor) : Read (Escaped × Cursor) := do
  let some k := c.cs[1]? | err c.pos 1 "incomplete escape sequence, reached end of pattern prematurely"
  let tail := c.skip 2
  let lit (ch : Char) := pure (Escaped.sym (literal f ch), tail)
  let perl (ch : Char → Bool) := pure (.sym ⟨if k.isUpper then fun x => !ch x else ch, none⟩, tail)
  match k with
  | 'd' | 'D' => perl (digit f.unicode)
  | 's' | 'S' => perl (space f.unicode)
  | 'w' | 'W' => perl (word f.unicode)
  | 'A' | 'z' | 'b' | 'B' =>
    if inside then err c.pos 2 "invalid escape sequence found in character class"
    else
      let p := match k with
        | 'A' => fun (prev _ : Option Char) => prev.isNone
        | 'z' => fun _ next => next.isNone
        | 'b' => wordEdge f
        | _ => fun prev next => !(wordEdge f prev next)
      pure (.assertion p, tail)
  | 'p' | 'P' =>
    let br := tail.head == some '{'
    let a := if br then tail.skip else tail
    let chars := if br then a.cs.takeWhile (· != '}') else a.cs.take 1
    let stop := a.skip chars.length
    if chars.isEmpty || (br && stop.head != some '}') then
      err c.pos (stop.pos-c.pos) "incomplete escape sequence, reached end of pattern prematurely"
    else
      let some p := property (String.ofList chars)
        | err c.pos (stop.pos-c.pos+(if br then 1 else 0)) "Unicode property not found"
      let p := foldPred f p
      pure (.sym ⟨if k == 'P' then fun x => !p x else p, none⟩, if br then stop.skip else stop)
  | 'x' | 'u' | 'U' =>
    let (ch, stop) ← readHex tail (if k == 'x' then 2 else if k == 'u' then 4 else 8)
    pure (.sym (literal f ch), stop)
  | 'a' => lit (Char.ofNat 7)
  | 'f' => lit (Char.ofNat 12)
  | 't' => lit '\t'
  | 'v' => lit (Char.ofNat 11)
  | 'n' => lit '\n'
  | 'r' => lit '\r'
  | _ =>
    if k.isDigit then err c.pos 2 "backreferences are not supported"
    else if k.isAlpha || k.toNat > 127 then err c.pos 2 "unrecognized escape sequence"
    else lit k

private def classSym (f : Flags) (c : Cursor) : Read (Symbol × Cursor) := do
  match c.head with
  | none => err c.pos 1 "unclosed character class"
  | some '\\' =>
    match ← readEscape f true c with
    | (.sym p, tail) => pure (p, tail)
    | _ => err c.pos 2 "invalid escape sequence found in character class"
  | some ch => pure (literal f ch, c.skip)

private inductive SetOp where | union | inter | diff | symDiff

private def SetOp.apply (op : SetOp) (a b : Char → Bool) (x : Char) : Bool :=
  match op with
  | .union => a x || b x
  | .inter => a x && b x
  | .diff => a x && !b x
  | .symDiff => a x != b x

private structure ClassAcc where
  left : Char → Bool := fun _ => false
  op : SetOp := .union
  right : Char → Bool := fun _ => false
  first : Bool := true

private def negative (b : Bool) (p : Char → Bool) := if b then fun x => !p x else p

private def skipSpace (f : Flags) (c : Cursor) : Cursor :=
  if f.extended then c.after (space true) else c

private def classOpen (f : Flags) (c : Cursor) : Bool × Cursor :=
  let start := skipSpace f c.skip
  if start.head == some '^' then (true, start.skip) else (false, start)

private def posix? (f : Flags) (c : Cursor) : Option (Symbol × Cursor) := do
  if c.cs[1]? != some ':' then none else
    let neg := c.cs[2]? == some '^'
    let name := c.skip (if neg then 3 else 2)
    let xs := name.cs.takeWhile Char.isAlpha
    let tail := name.skip xs.length
    if tail.head != some ':' || tail.cs[1]? != some ']' then none else
      let p ← asciiClass (String.ofList xs)
      some (⟨negative neg (foldPred f p), none⟩, tail.skip 2)

private def classLoop (f : Flags) : Nat → Nat → Bool → ClassAcc → Cursor → Read (Symbol × Cursor)
  | 0, start, _, _, _ => err start 1 "unclosed character class"
  | fuel+1, start, neg, acc, cursor => do
    let c := skipSpace f cursor
    let some ch := c.head | err start 1 "unclosed character class"
    if ch == ']' && !acc.first then
      return (⟨negative neg (acc.op.apply acc.left acc.right), none⟩, c.skip)
    if c.cs[1]? == some ch && !acc.first && ['&','-','~'].contains ch then
      let op := if ch == '&' then SetOp.inter else if ch == '-' then .diff else .symDiff
      return ← classLoop f fuel start neg ⟨acc.op.apply acc.left acc.right, op, fun _ => false, false⟩ (c.skip 2)
    let (item, tail) ← if ch == '[' then
        match posix? f c with
        | some pair => pure pair
        | none =>
          let (notSet, a) := classOpen f c
          classLoop f fuel c.pos notSet {} a
      else classSym f c
    let dash := skipSpace f tail
    let endAt := skipSpace f dash.skip
    let (p, stop) ← if dash.head == some '-' && endAt.head.isSome &&
        endAt.head != some ']' && endAt.head != some '-' then do
        let (q, afterEnd) ← classSym f endAt
        match item.point, q.point with
        | some lo, some hi =>
          if lo > hi then err c.pos (afterEnd.pos - c.pos) "invalid character class range, the start must be <= the end"
          else pure (foldPred f (fun x => inRange x.toNat lo.toNat hi.toNat), afterEnd)
        | _, _ => err c.pos (afterEnd.pos-c.pos) "invalid range boundary, must be a literal"
      else pure (item.accept, tail)
    classLoop f fuel start neg {acc with first := false, right := fun x => acc.right x || p x} stop

private structure Segment where
  choices : Option Expr := none
  chain : Option Expr := none
  lastTerm : Option Expr := none
  deriving Inhabited

private def optPair (op : Expr → Expr → Expr) : Option Expr → Option Expr → Option Expr
  | some a, some b => some (op a b)
  | none, b => b
  | a, none => a

private def Segment.push (s : Segment) (e : Expr) : Segment :=
  {s with chain := optPair .cat s.chain s.lastTerm, lastTerm := some e}

private def Segment.result (s : Segment) : Expr :=
  let arm := (optPair .cat s.chain s.lastTerm).getD .eps
  s.choices.elim arm (fun prev => .alt prev arm)

private structure Frame where
  outer : Segment
  flags : Flags
  opening : Nat

private def counted (c : Cursor) : Read (Nat × Option Nat × Cursor) := do
  let a := c.skip.after Char.isWhitespace
  let ns := a.cs.takeWhile Char.isDigit
  let some lo := (String.ofList ns).toNat?
    | err c.pos (1 + a.pos - c.pos) "repetition quantifier expects a valid decimal"
  let b := (a.skip ns.length).after Char.isWhitespace
  let (hi, closeAt) := if b.head == some ',' then
      let d := b.skip.after Char.isWhitespace
      let ms := d.cs.takeWhile Char.isDigit
      ((String.ofList ms).toNat?, (d.skip ms.length).after Char.isWhitespace)
    else (some lo, b)
  if closeAt.head != some '}' then err c.pos (closeAt.pos-c.pos) "unclosed counted repetition"
  else if hi.any (· < lo) then err c.pos (closeAt.pos+1-c.pos) "invalid repetition count range, the start must be <= the end"
  else pure (lo, hi, closeAt.skip)

private def setFlag (f : Flags) (k : Char) (v : Bool) : Option Flags :=
  match k with
  | 'i' => some {f with foldCase := v}
  | 'm' => some {f with multi := v}
  | 's' => some {f with dotAll := v}
  | 'x' => some {f with extended := v}
  | 'R' => some {f with crlf := v}
  | 'u' => some {f with unicode := v}
  | 'U' => some f   -- greediness does not change existence of a match
  | _ => none

private def readFlags : List Char → Nat → Flags → Bool → List Char → Read (Flags × Bool × Cursor)
  | [], p, _, _, _ => err p 1 "expected flag but got end of regex"
  | ch::cs, p, f, v, seen => do
    if ch == ':' || ch == ')' then return (f, ch == ':', ⟨cs,p+1⟩)
    if seen.contains ch then err p 1 "duplicate flag"
    else if ch == '-' then readFlags cs (p+1) f false (ch::seen)
    else
      let some f' := setFlag f ch v | err p 1 "unrecognized flag"
      readFlags cs (p+1) f' v (ch::seen)

private def groupOpen (f : Flags) (c : Cursor) : Read (Flags × Bool × Cursor) := do
  if c.cs[1]? != some '?' then return (f, true, c.skip)
  let a := c.skip 2
  if a.head == some '!' || a.head == some '=' ||
    (a.head == some '<' && (a.cs[1]? == some '=' || a.cs[1]? == some '!')) then
    return ← err c.pos (if a.head == some '<' then 4 else 3)
      "look-around, including look-ahead and look-behind, is not supported"
  if a.head == some '<' || (a.head == some 'P' && a.cs[1]? == some '<') then
    let name := a.skip (if a.head == some '<' then 1 else 2)
    let stop := name.after (· != '>')
    if name.pos == stop.pos then return ← err name.pos 1 "empty capture group name"
    if stop.head.isNone then return ← err name.pos (stop.pos-name.pos) "unclosed capture group name"
    return (f, true, stop.skip)
  readFlags a.cs a.pos f true []

private def loop : Nat → Cursor → Flags → Segment → List Frame → Read Expr
  | 0, c, _, _, _ => err c.pos 1 "unexpected end of regex"
  | n+1, c, f, seg, stack => do
    let some ch := c.head | match stack with
      | [] => pure seg.result
      | h::_ => err h.opening 1 "unclosed group"
    if f.extended && space true ch then return ← loop n (c.after (space true)) f seg stack
    if f.extended && ch == '#' then return ← loop n (c.after (· != '\n')) f seg stack
    match ch with
    | '(' =>
      let (newFlags, inner, a) ← groupOpen f c
      if inner then loop n a newFlags {} (⟨seg,f,c.pos⟩::stack)
      else loop n a newFlags seg stack
    | ')' =>
      match stack with
      | [] => err c.pos 1 "unopened group"
      | h::hs => loop n c.skip h.flags (h.outer.push seg.result) hs
    | '|' => loop n c.skip f {choices := some seg.result} stack
    | '*' | '+' | '?' | '{' =>
      let some prev := seg.lastTerm | err c.pos 1 "repetition operator missing expression"
      let (lo, hi, tail) ← if ch == '{' then counted c else
        pure (if ch == '+' then 1 else 0, if ch == '?' then some 1 else none, c.skip)
      loop n (if tail.head == some '?' then tail.skip else tail) f
        {seg with lastTerm := some (.repeat prev lo hi)} stack
    | '[' =>
      let (neg, a) := classOpen f c
      let (sym, tail) ← classLoop f (n+1) c.pos neg {} a
      loop n tail f (seg.push (.atom sym.accept)) stack
    | '\\' =>
      let (esc, tail) ← readEscape f false c
      let e := match esc with | .sym sym => Expr.atom sym.accept | .assertion p => .boundary p
      loop n tail f (seg.push e) stack
    | '^' => loop n c.skip f (seg.push (.boundary (lineStart f))) stack
    | '$' => loop n c.skip f (seg.push (.boundary (lineEnd f))) stack
    | '.' =>
      loop n c.skip f (seg.push (.atom (fun x => f.dotAll || (x != '\n' && (!f.crlf || x != '\r'))))) stack
    | _ => loop n c.skip f (seg.push (.atom (literal f ch).accept)) stack

def compile (pattern : String) : Except String (String → Bool) :=
  let cs := pattern.toList
  if !(cs.any (fun c => ("^$.|?*+([{)\\".toList).contains c)) then
    .ok (fun s => s.contains pattern)
  else match loop (cs.length+1) ⟨cs,0⟩ {} {} [] with
    | .ok e => .ok (accepts e)
    | .error b => .error (printBad pattern b)


/- A comma selects the simple conjunction language. Otherwise "& ", "| ",
   "( " and " )" delimit operators; remaining ASCII spaces are ignored.
   Grouping and operators here work on predicates, not on regex fragments. -/
private inductive Tok where
  | frag (text : String)
  | gate (either : Bool)
  | openP
  | closeP

private def flush (rev : List Char) (acc : List Tok) : List Tok :=
  if rev.isEmpty then acc else .frag (String.ofList rev.reverse) :: acc

private def lex : List Char → List Char → List Tok → List Tok
  | [], rev, acc => (flush rev acc).reverse
  | '&' :: ' ' :: cs, rev, acc => lex cs [] (.gate false :: flush rev acc)
  | '|' :: ' ' :: cs, rev, acc => lex cs [] (.gate true :: flush rev acc)
  | '(' :: ' ' :: cs, rev, acc => lex cs [] (.openP :: flush rev acc)
  | ' ' :: ')' :: cs, rev, acc => lex cs [] (.closeP :: flush rev acc)
  | ' ' :: cs, rev, acc => lex cs rev acc
  | c :: cs, rev, acc => lex cs (c :: rev) acc

private abbrev Pred := String → Bool

private structure BooleanFrame where
  lhs : Option Pred := none
  pending : Option Bool := none
  invert : Bool := false

private def BooleanFrame.atom (fr : BooleanFrame) (p : Pred) : BooleanFrame :=
  let q := if fr.invert then fun s => !p s else p
  match fr.lhs, fr.pending with
  | none, _ => {lhs := some q}
  | some a, some true => {lhs := some fun s => a s || q s}
  | some a, some false => {lhs := some fun s => a s && q s}
  | _, none => {fr with invert := false}

private def invalidPattern (input why : String) : String :=
  "Error: StrFilter(InvalidPattern(" ++ Rhit.Types.rustQuote input ++ ", " ++
    Rhit.Types.rustQuote why ++ "))\n"

private def result (fr : BooleanFrame) : Except String Pred :=
  if fr.pending.isSome then .error "__incomplete_expr__"
  else fr.lhs.elim (.error "__empty_expr__") .ok

private def finish (fr : BooleanFrame) : List BooleanFrame → Except String Pred
  | [] => result fr
  | parent::rest => do finish (parent.atom (← result fr)) rest

private def booleanExpr (input : String) : List Tok → BooleanFrame → List BooleanFrame → Except String Pred
  | [], fr, stack => finish fr stack
  | .frag s :: ts, fr, stack => do
    let cs := s.toList
    let n := (cs.takeWhile (· == '!')).length
    let fr := {fr with invert := (fr.invert != (n%2 == 1))}
    if n == cs.length then booleanExpr input ts fr stack else
      let p ← compile (String.ofList (cs.drop n))
      booleanExpr input ts (fr.atom p) stack
  | .gate either :: ts, fr, stack =>
    if fr.lhs.isNone || fr.pending.isSome then
      .error (invalidPattern input (if either then "unexpected '|'" else "unexpected '&'"))
    else booleanExpr input ts {fr with pending := some either} stack
  | .openP :: ts, fr, stack =>
    if fr.lhs.isSome && fr.pending.isNone then
      .error (invalidPattern input "unexpected opening parenthesis")
    else booleanExpr input ts {} (fr::stack)
  | .closeP :: ts, fr, stack => do
    let parent::rest := stack | throw (invalidPattern input "unexpected closing parenthesis")
    if fr.lhs.isNone then throw (invalidPattern input "unexpected closing parenthesis")
    booleanExpr input ts (parent.atom (← result fr)) rest

def compileFilter (input : String) : Except String (String → Bool) := do
  if !input.contains "," then return ← booleanExpr input (lex input.toList [] []) {} []
  let ps ← (input.splitOn ",").mapM fun v => do
    let s := v.trimAscii.toString
    if s.isEmpty then throw (invalidPattern input "empty token")
    if s.startsWith "!" then
      let p ← compile (s.drop 1).trimAscii.toString
      return fun x => !p x
    else compile s
  return fun x => ps.all (fun p => p x)

end Rhit.Regex

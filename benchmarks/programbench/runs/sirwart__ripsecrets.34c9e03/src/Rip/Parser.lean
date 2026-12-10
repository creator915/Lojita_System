import Rip.Types
import Rip.CharSet
namespace Rip.Parser
open Rip.Types Rip.CharSet

-- Both lists are reversed. Joining with the new term on the left preserves
-- written order, in particular the priority of the arms of an alternation.
private def joinRev (op : Re → Re → Re) : List Re → Re
  | [] => .eps
  | a :: more => more.foldl (fun tail head => op head tail) a

private structure Pending where
  seq : List Re := []
  arms : List Re := []
  repeatOK : Bool := false

private def pushAtom (p : Pending) (a : Re) : Pending :=
  { p with seq := a :: p.seq, repeatOK := true }

private def finish (p : Pending) : Re := joinRev .alt (joinRev .cat p.seq :: p.arms)

private structure Frame where
  mark : Nat
  cap : Option Nat
  flags : Flags
  pending : Pending

private inductive Group where
  | capture (name : Option (String × Nat × Nat))
  | scoped (flags : Flags)
  | toggle (flags : Flags)

private def setFlag (f : Flags) (enable : Bool) : Char → Option Flags
  | 'i' => some { f with i := enable }
  | 'm' => some { f with m := enable }
  | 's' => some { f with s := enable }
  | 'R' => some { f with crlf := enable }
  | 'U' => some { f with ungreedy := enable }
  | 'u' => some { f with u := enable }
  | 'x' => some { f with x := enable }
  | _ => none

private def flagList : List Char → Nat → Flags → List Char → Bool → Bool → Result (Group × Cursor)
  | [], p, _, _, _, _ => err p p "expected flag but got end of regex"
  | c :: cs, p, f, seen, neg, dangling =>
    if c == ')' || c == ':' then
      if dangling then err (p-1) p "dangling flag negation operator"
      else if c == ')' && seen.isEmpty then err (p-1) p "repetition operator missing expression"
      else .ok (if c == ')' then Group.toggle f else .scoped f, ⟨cs,p+1⟩)
    else if c == '-' then
      if neg then err p (p+1) "flag negation operator repeated"
      else flagList cs (p+1) f seen true true
    else match setFlag f (!neg) c with
      | none => err p (p+1) "unrecognized flag"
      | some f' =>
        if seen.contains c then err p (p+1) "duplicate flag"
        else flagList cs (p+1) f' (c :: seen) neg false

private def nameContinue (c : Char) : Bool :=
  c == '_' || c == '.' || c == '[' || c == ']' || isAlphabetic c ||
    (if c.toNat < 128 then c.isDigit else gcBetween 8 10 c)

private def namedGroup (q : Cursor) : Result (Group × Cursor) := do
  let first :: _ := q.rest | err q.pos q.pos "unclosed capture group name"
  if first == '>' then err q.pos q.pos "empty capture group name"
  else if first != '_' && !isAlphabetic first then err q.pos (q.pos+1) "invalid capture group character"
  else
    let name := q.rest.takeWhile nameContinue
    let t := adv q name.length
    match t.rest with
    | '>' :: _ => return (.capture (some (String.ofList name, q.pos, t.pos)), adv t)
    | [] => err q.pos t.pos "unclosed capture group name"
    | _ => err t.pos (t.pos+1) "invalid capture group character"

private def groupHead (f : Flags) (q : Cursor) : Result (Group × Cursor) :=
  let t := layout f (adv q)
  match t.rest with
  | '?' :: _ =>
    let a := adv t
    match a.rest with
    | '=' :: _ | '!' :: _ =>
      err q.pos (a.pos+1) "look-around, including look-ahead and look-behind, is not supported"
    | '<' :: '=' :: _ | '<' :: '!' :: _ =>
      err q.pos (a.pos+2) "look-around, including look-ahead and look-behind, is not supported"
    | 'P' :: '<' :: _ => namedGroup (adv a 2)
    | '<' :: _ => namedGroup (adv a)
    | _ => flagList a.rest a.pos f [] false false
  | _ => .ok (.capture none, t)

-- Padding around a decimal is accepted without x. It does not turn an
-- absent upper count into a decimal: only the separate comma-close branch
-- of countRange recognizes an unbounded repetition.
private def decimalPadding (f : Flags) (q : Cursor) : Cursor :=
  if f.x then layout f q else adv q (q.rest.takeWhile white).length

private def countedDecimal (f : Flags) (q : Cursor) : Result (Nat × Cursor) :=
  let start := decimalPadding f q
  let rec scan : List Char → Nat → Nat → Bool → Bool → Result (Nat × Cursor)
    | cs, p, n, seen, comment =>
      match cs with
      | c :: more =>
        if comment then scan more (p+1) n seen (c != '\n')
        else if f.x && (white c || c == '#') then scan more (p+1) n seen (c == '#')
        else if c.isDigit then scan more (p+1) (min 4294967296 (n*10 + (c.toNat-48))) true false
        else if !seen then err p (p+1) "repetition quantifier expects a valid decimal"
        else if n > 4294967295 then err start.pos p "decimal literal invalid"
        else .ok (n, decimalPadding f ⟨cs,p⟩)
      | [] =>
        if !seen then err p p "repetition quantifier expects a valid decimal"
        else if n > 4294967295 then err start.pos p "decimal literal invalid"
        else .ok (n, ⟨[],p⟩)
  scan start.rest start.pos 0 false false

private def countRange (f : Flags) (q : Cursor) : Result (Nat × Option Nat × Cursor) := do
  let t := layout f (adv q)
  if t.rest.isEmpty then err q.pos t.pos "unclosed counted repetition"
  else
    let (lower, comma) ← countedDecimal f t
    match comma.rest with
    | '}' :: _ => return (lower, some lower, adv comma)
    | ',' :: _ =>
      let upper := layout f (adv comma)
      if upper.rest.head? == some '}' then return (lower, none, adv upper)
      else if upper.rest.isEmpty then err q.pos upper.pos "unclosed counted repetition"
      else
        let (high, close) ← countedDecimal f upper
        if close.rest.head? != some '}' then err q.pos close.pos "unclosed counted repetition"
        else if lower > high then
          err q.pos (close.pos+1) "invalid repetition count range, the start must be <= the end"
        else return (lower, some high, adv close)
    | _ => err q.pos comma.pos "unclosed counted repetition"

private def bounds (c : Char) (f : Flags) (q : Cursor) : Result (Nat × Option Nat × Cursor) :=
  match c with
  | '*' => .ok (0, none, adv q)
  | '+' => .ok (1, none, adv q)
  | '?' => .ok (0, some 1, adv q)
  | _ => countRange f q

-- Character mode consumes a scalar; -u classes consume a single input byte.
private def classAtom (f : Flags) (p : Pred) : Re :=
  if f.u then .charP p else .octet p

/-- Iterative expression grammar. Frames restore flags and pending terms but
    never the capture counter or the set of names. Each recursive transition
    consumes at least one character, including closing an empty group. -/
private def parseLoop :
    Nat → Cursor → Flags → Pending → List Frame → Nat → List String → Result Re
  | 0, q, _, _, _, _, _ => err q.pos q.pos "unexpected end of regex"
  | fuel+1, input, f, p, stack, nextCap, names => do
    let q := layout f input
    let c :: _ := q.rest | match stack with
      | [] => return finish p
      | up :: _ => err up.mark (up.mark+1) "unclosed group"
    match c with
    | '|' =>
      parseLoop fuel (adv q) f { arms := joinRev .cat p.seq :: p.arms } stack nextCap names
    | '(' =>
      let (g, t) ← groupHead f q
      match g with
      | .toggle f' =>
        parseLoop fuel t f' { p with repeatOK := false } stack nextCap names
      | .scoped f' =>
        parseLoop fuel t f' {} (⟨q.pos, none, f, p⟩ :: stack) nextCap names
      | .capture optName =>
        let names' ← match optName with
          | none => pure names
          | some (name,a,b) =>
            if names.contains name then err a b "duplicate capture group name" else pure (name :: names)
        parseLoop fuel t f {} (⟨q.pos, some nextCap, f, p⟩ :: stack) (nextCap+1) names'
    | ')' =>
      let up :: rest := stack | err q.pos (q.pos+1) "unopened group"
      let body := finish p
      let atom := match up.cap with | none => body | some i => Re.capture i body
      parseLoop fuel (adv q) up.flags (pushAtom up.pending atom) rest nextCap names
    | '*' | '+' | '?' | '{' =>
      let a :: earlier := p.seq | err q.pos (q.pos+1) "repetition operator missing expression"
      if !p.repeatOK then err q.pos (q.pos+1) "repetition operator missing expression"
      else
        let (lo, hi, tail) ← bounds c f q
        let after := layout f tail
        let lazyQ := after.rest.head? == some '?'
        let finalQ := if lazyQ then adv after else after
        let atom := Re.rep a lo hi (lazyQ == f.ungreedy)
        parseLoop fuel finalQ f { p with seq := atom :: earlier } stack nextCap names
    | '[' =>
      let (accept, t) ← bracket f q (fuel+1)
      parseLoop fuel t f (pushAtom p (classAtom f accept)) stack nextCap names
    | '\\' =>
      let (v, t) ← escape f false q
      let a := match v with
        | .lit d =>
          if !f.u && q.rest[1]? == some 'x' && q.rest[2]? != some '{' then Re.octet (literal f d)
          else Re.charP (literal f d)
        | .set pred => classAtom f pred
        | .test pred => Re.check pred
      parseLoop fuel t f (pushAtom p a) stack nextCap names
    | _ =>
      let atom := match c with
        | '.' => classAtom f (dotPred f)
        | '^' => Re.check (anchorStart f)
        | '$' => Re.check (anchorEnd f)
        | _ => Re.charP (literal f c)
      parseLoop fuel (adv q) f (pushAtom p atom) stack nextCap names

/-- Parse exactly the supplied pattern. In particular, the parentheses added
    by 'Rip.Types.expression' are ordinary syntax and receive capture id 1. -/
def parse (pattern : String) : Except Rip.Types.SyntaxErr Rip.Types.Re :=
  let chars := pattern.toList
  parseLoop (chars.length+1) ⟨chars, 0⟩ {} {} [] 1 []

end Rip.Parser

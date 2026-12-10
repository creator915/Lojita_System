import Repeat.PatternClass
import Repeat.PatternCore
import Repeat.PatternUnicode
namespace Repeat.Pattern

open Repeat.PatternCore Repeat.PatternClass

-- The current concatenation keeps its last atom separate, because a postfix
-- operator attaches to that atom, not to the whole preceding branch.
private structure Frame where
  alts : Option Expr := none
  front : Option Expr := none
  last : Option Expr := none

private def Frame.sequence (fr : Frame) : Option Expr :=
  match fr.front, fr.last with
  | some a, some b => some (.cat a b)
  | some a, none => some a
  | none, b => b

private def Frame.push (fr : Frame) (e : Expr) : Frame :=
  {fr with front := fr.sequence, last := some e}

private def Frame.done (fr : Frame) : Expr :=
  let branch := fr.sequence.getD .empty
  match fr.alts with
  | none => branch
  | some a => .either a branch

private structure Outer where
  frame : Frame
  flags : Flags
  start : Nat

private abbrev Names := List (String × (Nat × Nat))

private def repeatMissing (p : Nat) : Result α := bad p p "repetition operator missing expression"

private def modified (f : Flags) (c : Char) (onOff : Bool) : Option Flags :=
  match c with
  | 'i' => some {f with insensitive := onOff}
  | 'm' => some {f with multiline := onOff}
  | 's' => some {f with dotAll := onOff}
  | 'u' => some {f with unicode := onOff}
  | 'x' => some {f with verbose := onOff}
  | 'U' => some f -- changes priority, not existence of a match
  | _ => none

private def flagLoop (intro : Nat) (f : Flags) (seen : List (Char × Nat)) (neg dangling : Bool) :
    List Char → Nat → Result (Flags × Bool × Cursor)
  | [], n => bad n n "expected flag but got end of regex"
  | x::xs, n =>
    if x == ':' || x == ')' then
      if dangling then bad (n-1) n "dangling flag negation operator"
      else if x == ')' && seen.isEmpty then repeatMissing intro
      else .ok (f, x == ':', ⟨xs, n+1⟩)
    else
      match seen.lookup x with
      | some k => .error ⟨n, n+1, if x == '-' then "flag negation operator repeated" else "duplicate flag", some (k, k+1)⟩
      | none =>
        if x == '-' then flagLoop intro f ((x,n)::seen) true true xs (n+1)
        else
          match modified f x (!neg) with
          | some g => flagLoop intro g ((x,n)::seen) neg false xs (n+1)
          | none => bad n (n+1) "unrecognized flag"

private def alphabetic := (PatternUnicode.property "Alphabetic").getD Char.isAlpha
private def numeric := (PatternUnicode.property "Number").getD Char.isDigit

private def readName (c : Cursor) (names : Names) : Result (Names × Cursor) := do
  let bytes := c.rest.takeWhile (· != '>')
  let stop := c.advance bytes.length
  match bytes.zipIdx.find? (fun (x,i) =>
      !(x == '_' || x.isAlpha || (i > 0 && x.isDigit))) with
  | some (_,i) => bad (c.pos+i) (c.pos+i+1) "invalid capture group character"
  | none =>
    if stop.rest.isEmpty then bad stop.pos stop.pos "unclosed capture group name"
    else if bytes.isEmpty then bad c.pos c.pos "empty capture group name"
    else
      let name := String.ofList bytes
      match names.lookup name with
      | some original => throw ⟨c.pos, stop.pos, "duplicate capture group name", some original⟩
      | none => return ((name,(c.pos,stop.pos))::names, stop.advance)

private structure Opened where
  flags : Flags
  hasBody : Bool
  next : Cursor
  names : Names

private def openGroup (f : Flags) (names : Names) (c : Cursor) : Result Opened := do
  let a := c.advance.space f
  let look := "look-around, including look-ahead and look-behind, is not supported"
  match a.rest with
  | '?'::'='::_ | '?'::'!'::_ => bad c.pos (a.pos+2) look
  | '?'::'<'::'='::_ | '?'::'<'::'!'::_ => bad c.pos (a.pos+3) look
  | '?'::'P'::'<'::_ =>
    let (ns, stop) ← readName (a.advance 3) names
    return ⟨f, true, stop, ns⟩
  | ['?'] => bad c.pos (c.pos+1) "unclosed group"
  | '?'::xs =>
    let (g, hasBody, stop) ← flagLoop a.pos f [] false false xs (a.pos+1)
    return ⟨g, hasBody, stop, names⟩
  | _ => return ⟨f, true, a, names⟩

private def trimCount (c : Cursor) : Cursor :=
  c.advance ((c.rest.takeWhile PatternUnicode.whiteSpace).length)

private def decimalCount (f : Flags) (c : Cursor) : Result Nat × Cursor :=
  let a := trimCount c
  let (digits, b) := collect f Char.isDigit a
  let next := trimCount b
  if digits.isEmpty then (bad a.pos b.pos "repetition quantifier expects a valid decimal", next)
  else
    let n := digits.foldl (fun n d => min 4294967296 (10*n + (d.toNat-48))) 0
    (if n > 4294967295 then bad a.pos b.pos "decimal literal invalid" else .ok n, next)

private def lazySuffix (c : Cursor) : Cursor :=
  if c.rest.head? == some '?' then c.advance else c

private def counted (f : Flags) (c : Cursor) : Result (Nat × Option Nat × Cursor) := do
  let a := c.advance.space f
  let (first, b) := decimalCount f a
  if b.rest.isEmpty then return ← bad c.pos b.pos "unclosed counted repetition"
  let (lo, hi, close) ← (do
    if b.rest.head? == some ',' then
      let d := b.advance.space f
      if d.rest.isEmpty then return ← bad c.pos d.pos "unclosed counted repetition"
      let lo ← first
      if d.rest.head? == some '}' then return (lo, none, d)
      else
        let (second, e) := decimalCount f d
        let hi ← second
        return (lo, some hi, e)
    else
      let lo ← first
      return (lo, some lo, b))
  if close.rest.head? != some '}' then bad c.pos close.pos "unclosed counted repetition"
  else
    let stop := lazySuffix (close.advance.space f)
    if hi.any (· < lo) then bad c.pos stop.pos "invalid repetition count range, the start must be <= the end"
    else return (lo, hi, stop)

private def quantify (f : Flags) (c : Cursor) (op : Char) (fr : Frame) : Result (Frame × Cursor) := do
  let some e := fr.last | repeatMissing c.pos
  let (lo, hi, stop) ← match op with
    | '{' => counted f c
    | _ => pure (if op == '+' then 1 else 0, if op == '?' then some 1 else none, lazySuffix c.advance)
  return ({fr with last := some (.times e lo hi)}, stop)

private def parseLoop :
    Nat → Cursor → Flags → Frame → List Outer → Names → Result Expr
  | 0, c, _, _, _, _ => bad c.pos c.pos "unexpected end of pattern"
  | fuel+1, pos, f, fr, stack, names => do
    let c := pos.space f
    match c.rest with
    | [] =>
      match stack with
      | [] => return fr.done
      | t::_ => bad t.start (t.start+1) "unclosed group"
    | '('::_ =>
      let g ← openGroup f names c
      if g.hasBody then parseLoop fuel g.next g.flags {} (⟨fr, f, c.pos⟩ :: stack) g.names
      else parseLoop fuel g.next g.flags {fr with front := fr.sequence, last := none} stack g.names
    | ')'::_ =>
      match stack with
      | [] => bad c.pos (c.pos+1) "unopened group"
      | t::ts => parseLoop fuel c.advance t.flags (t.frame.push fr.done) ts names
    | '|'::_ => parseLoop fuel c.advance f {alts := some fr.done} stack names
    | '['::_ =>
      let (p, stop) ← bracket f c
      parseLoop fuel stop f (fr.push (.atom p)) stack names
    | '\\'::_ =>
      let (p, stop) ← escape f c
      let e ← primExpr f c.pos stop.pos p
      parseLoop fuel stop f (fr.push e) stack names
    | ch::_ =>
      if ch == '?' || ch == '*' || ch == '+' || ch == '{' then
        let (next, stop) ← quantify f c ch fr
        parseLoop fuel stop f next stack names
      else if ch == '.' && !f.unicode then bad c.pos (c.pos+1) invalidUtf8
      else
        let e := match ch with
          | '.' => Expr.atom (fun x => f.dotAll || (x != '\n' && (!f.crlf || x != '\r')))
          | '^' => .check f .lineStart
          | '$' => .check f .lineEnd
          | _ => .atom (literal f ch)
        parseLoop fuel c.advance f (fr.push e) stack names

private def emptyExpr : Expr → Bool
  | .empty => true
  | .atom _ | .check .. => false
  | .cat a b | .either a b => emptyExpr a && emptyExpr b
  | .times a _ hi => hi == some 0 || emptyExpr a

private def emptyBranch : Expr → Bool
  | .either a b => emptyExpr a || emptyExpr b || emptyBranch a || emptyBranch b
  | .cat a b => emptyBranch a || emptyBranch b
  | .times a _ _ => emptyBranch a
  | _ => false

private def sizeBound : Expr → Nat
  | .cat a b => min 327680 (sizeBound a + sizeBound b)
  | .either a b => min 327680 (1 + sizeBound a + sizeBound b)
  | .times a lo hi => min 327680 (sizeBound a * max 1 (hi.getD (lo+1)) + hi.elim 1 (fun n => n-lo))
  | _ => 1

def compile (pattern : String) : Except String Expr :=
  let cs := pattern.toList
  match parseLoop (cs.length + 1) ⟨cs,0⟩ {} {} [] [] with
  | .ok e =>
    if emptyBranch e then .error "alternations cannot currently contain empty sub-expressions"
    else if sizeBound e >= 327680 then .error "Compiled regex exceeds size limit of 10485760 bytes."
    else .ok e
  | .error reason => .error (explain pattern reason)

def validate (pattern : String) : Option String :=
  match compile pattern with
  | .error why => some why
  | .ok _ => none

def matcher (pattern : String) : String → Bool :=
  match compile pattern with
  | .ok e => search e
  | .error _ => fun _ => false

def «matches» (pattern input : String) : Bool :=
  match compile pattern with
  | .ok e => search e input
  | .error _ => false

end Repeat.Pattern

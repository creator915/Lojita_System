import Repeat.PatternCore
import Repeat.PatternUnicode
namespace Repeat.PatternClass

open Repeat.PatternCore

def incomplete := "incomplete escape sequence, reached end of pattern prematurely"
def invalidUtf8 := "pattern can match invalid UTF-8"

private def collectAux (f : Flags) (p : Pred) (comment : Bool) :
    List Char → Nat → List Char → List Char × Cursor
  | [], n, acc => (acc.reverse, ⟨[], n⟩)
  | x::xs, n, acc =>
    if f.verbose && (comment || x == '#' || PatternUnicode.whiteSpace x) then
      collectAux f p ((comment || x == '#') && x != '\n') xs (n+1) acc
    else if p x then collectAux f p false xs (n+1) (x::acc)
    else (acc.reverse, ⟨x::xs, n⟩)

def collect (f : Flags) (p : Pred) (c : Cursor) : List Char × Cursor :=
  collectAux f p false c.rest c.pos []

private def hexDigit (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - 48)
  else if 'a' <= c.toLower && c.toLower <= 'f' then some (c.toLower.toNat - 87)
  else none

inductive Prim where
  | lit (ch : Char)
  | byte (ch : Char)
  | cls (test : Pred)
  | check (k : Assertion)

private def scalar (n lo hi : Nat) : Result Char :=
  if n > 0x10ffff || (n >= 0xd800 && n < 0xe000) then
    bad lo hi "hexadecimal literal is not a Unicode scalar value"
  else .ok (Char.ofNat n)

private def fixedDigits (f : Flags) : Nat → Cursor → Nat → Result (Nat × Cursor)
  | 0, c, n => .ok (n, c)
  | k+1, c, n =>
    match c.rest with
    | [] => bad c.pos c.pos incomplete
    | x::_ =>
      match hexDigit x with
      | none => bad c.pos (c.pos+1) "invalid hexadecimal digit"
      | some d => fixedDigits f k (c.advance.space f) (16*n+d)

private def readHex (f : Flags) (k : Char) (c : Cursor) : Result (Prim × Cursor) := do
  let c := c.space f
  match c.rest with
  | '{'::_ =>
    let start := c.advance
    let (xs, stop) := collect f (fun x => (hexDigit x).isSome) start
    match stop.rest with
    | [] => bad c.pos stop.pos incomplete
    | '}'::_ =>
      let next := stop.advance.space f
      if xs.isEmpty then bad c.pos next.pos "hexadecimal literal empty"
      else
        let val := xs.foldl (fun n d => min 0x110000 (16*n + (hexDigit d).getD 0)) 0
        let x ← scalar val start.pos stop.pos
        return (.lit x, next)
    | _ => bad stop.pos (stop.pos+1) "invalid hexadecimal digit"
  | _ =>
    let (n, next) ← fixedDigits f (if k == 'x' then 2 else if k == 'u' then 4 else 8) c 0
    let x ← scalar n c.pos next.pos
    return (if k == 'x' && !f.unicode then .byte x else .lit x, next)

private def signed (neg : Bool) (p : Pred) : Pred := if neg then fun c => !p c else p

private def readProperty (f : Flags) (neg : Bool) (lo : Nat) (c : Cursor) : Result (Prim × Cursor) := do
  let c := c.space f
  let (name, next) ← match c.rest with
    | [] => bad c.pos c.pos incomplete
    | '\\'::_ => bad c.pos (c.pos+1) "invalid Unicode character class"
    | '{'::_ =>
      let (xs, stop) := collect f (· != '}') c.advance
      if stop.rest.isEmpty then bad stop.pos stop.pos incomplete
      else pure (String.ofList xs, stop.advance)
    | x::_ => pure (String.singleton x, c.advance.space f)
  if !f.unicode then bad lo next.pos "Unicode not allowed here"
  else
    let neq := (name.splitOn "!=").length > 1
    match PatternUnicode.property (name.replace "!=" "=") with
    | some p => return (.cls (signed (neg != neq) (f.closeCase p)), next)
    | none =>
      let k := (((name.replace ":" "=").splitOn "=").head!).toLower
      let msg := if ["sc","scx","gc","script","scriptextensions","generalcategory","age","script_extensions","general_category"].contains k
        then "Unicode property value not found" else "Unicode property not found"
      bad lo next.pos msg

private def boundary (f : Flags) (c : Cursor) : Result (Prim × Cursor) := do
  if c.rest.head? != some '{' then return (.check .boundary, c)
  let start := c.advance.space f
  if !start.rest.head?.any (fun x => x.isAlpha || x == '-') then return (.check .boundary, c)
  let (letters, stop) := collect f (fun x => x.isAlpha || x == '-') start
  if stop.rest.head? != some '}' then
    bad c.pos stop.pos "unclosed special word boundary assertion"
  else
    let kind : Option Assertion := match String.ofList letters with
      | "start" => some .wordStart
      | "end" => some .wordEnd
      | "start-half" => some .wordStartHalf
      | "end-half" => some .wordEndHalf
      | _ => none
    match kind with
    | some k => return (.check k, stop.advance)
    | none => bad start.pos stop.pos "unrecognized special word boundary assertion, valid choices are: start, end, start-half or end-half"

def escape (f : Flags) (c : Cursor) : Result (Prim × Cursor) :=
  let stop := c.advance 2
  match c.rest with
  | _::k::_ =>
    match k with
    | 'x' | 'u' | 'U' => readHex f k stop
    | 'p' | 'P' => readProperty f (k == 'P') c.pos stop
    | 'd' | 's' | 'w' | 'D' | 'S' | 'W' => .ok (.cls (perl f k), stop)
    | 'A' => .ok (.check .textStart, stop)
    | 'z' => .ok (.check .textEnd, stop)
    | 'b' => .ok (.check .boundary, stop)
    | 'B' => .ok (.check .nonBoundary, stop)
    | 't' => .ok (.lit '\t', stop)
    | 'r' => .ok (.lit '\r', stop)
    | 'n' => .ok (.lit '\n', stop)
    | 'a' => .ok (.lit (Char.ofNat 7), stop)
    | 'v' => .ok (.lit (Char.ofNat 11), stop)
    | 'f' => .ok (.lit (Char.ofNat 12), stop)
    | _ =>
      if k.isDigit then bad c.pos stop.pos "backreferences are not supported"
      else if "#$&()*+-.?[\\]^{|}~".contains k then .ok (.lit k, stop)
      else bad c.pos stop.pos "unrecognized escape sequence"
  | _ => bad c.pos (c.pos+1) incomplete

private def hasNonAsciiByte (p : Pred) : Bool :=
  (List.range 128).any (fun i => p (Char.ofNat (128+i)))

def primExpr (f : Flags) (lo hi : Nat) : Prim → Result Expr
  | .lit x => .ok (.atom (literal f x))
  | .byte x => if x.toNat < 128 then .ok (.atom (literal f x)) else bad lo hi invalidUtf8
  | .cls p => if !f.unicode && hasNonAsciiByte p then bad lo hi invalidUtf8 else .ok (.atom p)
  | .check k => .ok (.check f k)

private def asciiClass (name : String) : Option Pred :=
  match name with
  | "alnum" => some Char.isAlphanum
  | "alpha" => some Char.isAlpha
  | "ascii" => some (fun x => x.toNat < 128)
  | "blank" => some (fun x => x == '\t' || x == ' ')
  | "cntrl" => some (fun x => x.toNat < 32 || x.toNat == 127)
  | "digit" => some Char.isDigit
  | "graph" => some (fun x => 33 <= x.toNat && x.toNat < 127)
  | "lower" => some Char.isLower
  | "print" => some (fun x => 32 <= x.toNat && x.toNat < 127)
  | "punct" => some (fun x => 33 <= x.toNat && x.toNat < 127 && !x.isAlphanum)
  | "space" => some asciiSpace
  | "upper" => some Char.isUpper
  | "word" => some asciiWord
  | "xdigit" => some (fun x => (hexDigit x).isSome)
  | _ => none

private def posixClass (f : Flags) (c : Cursor) : Option (Pred × Cursor) := do
  let '[' :: ':' :: _ := c.rest | none
  let neg := (c.advance 2).rest.head? == some '^'
  let start := c.advance (if neg then 3 else 2)
  let (xs, endName) := collect {} Char.isAlpha start
  let ':' :: ']' :: _ := endName.rest | none
  let p ← asciiClass (String.ofList xs)
  return (signed neg (f.closeCase p), endName.advance 2)

inductive Op where
  | inter | diff | symDiff

private structure SetFrame where
  start : Nat
  introEnd : Nat
  neg : Bool
  part : Option Pred := none
  lhs : Option (Op × Pred) := none

private def SetFrame.add (fr : SetFrame) (p : Pred) : SetFrame :=
  {fr with part := some (match fr.part with
    | none => p
    | some q => fun c => q c || p c)}

private def SetFrame.joined (fr : SetFrame) : Pred :=
  let rhs := fr.part.getD fun _ => false
  match fr.lhs with
  | none => rhs
  | some (.inter, l) => fun c => l c && rhs c
  | some (.diff, l) => fun c => l c && !(rhs c)
  | some (.symDiff, l) => fun c => l c != rhs c

private def openSet (f : Flags) (c : Cursor) : Result (SetFrame × Cursor) := do
  let a := c.advance.space f
  let neg := a.rest.head? == some '^'
  let b := if neg then a.advance.space f else a
  if b.rest.isEmpty then bad c.pos b.pos "unclosed character class"
  else
    let (dashes, d) := collect f (· == '-') b
    let hasDash := !dashes.isEmpty
    let bracket := !hasDash && d.rest.head? == some ']'
    let stop := if bracket then d.advance.space f else d
    if stop.rest.isEmpty then bad c.pos (if hasDash then c.pos else stop.pos) "unclosed character class"
    else
      let p := if hasDash then some (literal f '-') else if bracket then some (literal f ']') else none
      return (⟨c.pos, stop.pos, neg, p, none⟩, stop)

private def item (f : Flags) (c : Cursor) : Result (Prim × Cursor) :=
  match c.rest with
  | '\\'::_ => escape f c
  | x::_ => .ok (.lit x, c.advance)
  | [] => bad c.pos c.pos "unclosed character class"

private def classLiteral (f : Flags) (lo hi : Nat) : Prim → Result Char
  | .lit x => if !f.unicode && x.toNat >= 128 then bad lo hi "Unicode not allowed here" else .ok x
  | .byte x => .ok x
  | _ => bad lo hi "invalid range boundary, must be a literal"

private def classItem (f : Flags) (fr : SetFrame) (c : Cursor) : Result (Pred × Cursor) := do
  let (a, endA) ← item f c
  let dash := endA.space f
  let bStart := dash.advance.space f
  if dash.rest.isEmpty then bad fr.start fr.introEnd "unclosed character class"
  else if dash.rest.head? == some '-' && bStart.rest.head? != some ']' && bStart.rest.head? != some '-' then
    if bStart.rest.isEmpty then bad fr.start fr.introEnd "unclosed character class"
    else
      let (b, stop) ← item f bStart
      let l ← classLiteral f c.pos endA.pos a
      let r ← classLiteral f bStart.pos stop.pos b
      if r < l then bad c.pos stop.pos "invalid character class range, the start must be <= the end"
      else return (f.closeCase (fun x => l <= x && x <= r), stop)
  else
    match a with
    | .check _ => bad c.pos endA.pos "invalid escape sequence found in character class"
    | .cls p => return (p, dash)
    | v =>
      let x ← classLiteral f c.pos endA.pos v
      return (literal f x, dash)

private def anyScalar (p : Pred) : Nat → Nat → Bool
  | 0, _ => false
  | k+1, i => ((i < 0xd800 || i >= 0xe000) && p (Char.ofNat i)) || anyScalar p k (i+1)

private def setLoop (f : Flags) : Nat → Cursor → SetFrame → List SetFrame → Result (Pred × Cursor)
  | 0, _, fr, _ => bad fr.start fr.introEnd "unclosed character class"
  | k+1, c, fr, stack => do
    let c := c.space f
    match c.rest with
    | [] => bad fr.start fr.introEnd "unclosed character class"
    | ']'::_ =>
      let stop := c.advance
      let p := signed fr.neg fr.joined
      match stack with
      | parent::ps => setLoop f k stop (parent.add p) ps
      | [] =>
        if !f.unicode && hasNonAsciiByte p then bad fr.start stop.pos invalidUtf8
        else if (fr.neg || fr.lhs.isSome) && !anyScalar p (if f.unicode then 0x110000 else 256) 0 then
          bad fr.start stop.pos "empty character classes are not allowed"
        else return (p, stop)
    | '['::_ =>
      match posixClass f c with
      | some (p, stop) => setLoop f k stop (fr.add p) stack
      | none =>
        let (inner, stop) ← openSet f c
        setLoop f k stop inner (fr::stack)
    | x::y::_ =>
      if x == y && (x == '&' || x == '-' || x == '~') then
        let op := if x == '&' then Op.inter else if x == '-' then Op.diff else Op.symDiff
        setLoop f k (c.advance 2) {fr with lhs := some (op, fr.joined), part := none} stack
      else
        let (p, stop) ← classItem f fr c
        setLoop f k stop (fr.add p) stack
    | _ =>
      let (p, stop) ← classItem f fr c
      setLoop f k stop (fr.add p) stack

def bracket (f : Flags) (c : Cursor) : Result (Pred × Cursor) := do
  let (fr, stop) ← openSet f c
  setLoop f (stop.rest.length + 1) stop fr []

end Repeat.PatternClass

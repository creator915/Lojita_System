import Rnr.RxUnicode
import Rnr.RxBase
import Rnr.RxEscape
import Rnr.RxClass
namespace Rnr.RxParse

open Rnr.RxUnicode Rnr.RxBase Rnr.RxEscape Rnr.RxClass

def decimal (s : Input) (f : Flags) (start : Nat) : Parse (Nat × Nat) := do
  let a := adv s start white
  let mut i := a
  let mut n := 0
  for _ in [:s.size-i] do
    let c := atChar s i
    if !c.isDigit then break
    n := min 4294967296 (10*n + (c.toNat-48))
    i := skip f.verbose s (i+1)
  if i == a then return ← bad i i "repetition quantifier expects a valid decimal"
  if n ≥ 4294967296 then return ← bad a i "decimal literal invalid"
  return (n, adv s i white)

def counts (s : Input) (f : Flags) (start : Nat) : Parse (Nat × Option Nat × Nat) := do
  let i := skip f.verbose s (start+1)
  if adv s i white ≥ s.size then return ← bad start s.size "unclosed counted repetition"
  let (lo,j) ← decimal s f i
  if atChar s j == '}' then return (lo,some lo,j+1)
  if atChar s j != ',' then return ← bad start j "unclosed counted repetition"
  let k := skip f.verbose s (j+1)
  if k ≥ s.size then return ← bad start k "unclosed counted repetition"
  if atChar s k == '}' then return (lo,none,k+1)
  let (hi,e) ← decimal s f k
  if atChar s e != '}' then return ← bad start e "unclosed counted repetition"
  if hi < lo then return ← bad start (e+1) "invalid repetition count range, the start must be <= the end"
  return (lo, some hi, e+1)

def setFlag? (f : Flags) (on : Bool) : Char → Option Flags
  | 'i' => some { f with insensitive := on }
  | 'm' => some { f with multiline := on }
  | 's' => some { f with dotAll := on }
  | 'R' => some { f with crlf := on }
  | 'U' => some { f with ungreedy := on }
  | 'u' => some { f with unicode := on }
  | 'x' => some { f with verbose := on }
  | _ => none

def flags (s : Input) (f : Flags) (a : Nat) : Parse (Flags × Nat) := do
  let mut res := f
  let mut seen : List (Char × Nat) := []
  let mut on := true
  let mut i := a
  for _ in [:s.size-a] do
    let c := atChar s i
    if c == ':' || c == ')' then
      if i > a && atChar s (i-1) == '-' then
        return ← bad (i-1) i "dangling flag negation operator"
      return (res,i)
    if let some (_, p) := seen.find? (fun (k, _) => k == c) then
      return ← .error ⟨[(p,p+1),(i,i+1)], if c == '-' then "flag negation operator repeated" else "duplicate flag"⟩
    seen := (c,i) :: seen
    if c == '-' then on := false
    else
      let some g := setFlag? res on c | return ← bad i (i+1) "unrecognized flag"
      res := g
    i := i+1
  bad i i "expected flag but got end of regex"

structure NameInfo where
  name : String
  idx : Nat
  mark : Span

def groupName (s : Input) (i : Nat) (names : List NameInfo) (idx : Nat) : Parse (NameInfo × Nat) := do
  let mut j := i
  for _ in [:s.size-i] do
    let c := atChar s j
    if c == '>' then
      if j == i then return ← bad i i "empty capture group name"
      let name := part s i j
      if let some prev := names.find? (fun n => n.name == name) then
        return ← .error ⟨[prev.mark, (i,j)], "duplicate capture group name"⟩
      return (⟨name,idx,(i,j)⟩,j+1)
    if !(member std_bin_Alphabetic c || c == '_' ||
      (j > i && (member std_gc_Number c || c == '.' || c == '[' || c == ']'))) then
      return ← bad j (j+1) "invalid capture group character"
    j := j+1
  bad j j "unclosed capture group name"

structure Chunk where
  fl : Flags := {}
  pieces : List Expr := []
  choices : List Expr := []
  quantOK : Bool := false
  deriving Inhabited

def Chunk.push (ch : Chunk) (e : Expr) : Chunk := {ch with pieces := e :: ch.pieces, quantOK := true}

def chain : List Expr → Expr
  | [] => .empty
  | e :: es => es.foldl (fun z a => .seq a z) e

def Chunk.finish (ch : Chunk) : Expr :=
  ch.choices.foldl (fun z a => .alt a z) (chain ch.pieces)

structure Layer where
  outer : Chunk
  pos : Nat
  capture : Option Nat

def lookAround := "look-around, including look-ahead and look-behind, is not supported"
def missing := "repetition operator missing expression"

def scan (s : Input) : Nat → Nat → Chunk → List Layer → Nat → List NameInfo → Parse Pattern
  | 0, _, _, _, _, _ => bad 0 0 "unclosed group"
  | fuel+1, ix, ch, stk, ng, names => do
    let f := ch.fl
    let i := skip f.verbose s ix
    if i ≥ s.size then
      if let l :: _ := stk then return ← bad l.pos (l.pos+1) "unclosed group"
      return ⟨ch.finish, ng, names.map (fun n => (n.name,n.idx))⟩
    let c := atChar s i
    match c with
    | '(' =>
      let j := skip f.verbose s (i+1)
      if atChar s j != '?' || j+1 ≥ s.size || atChar s (j+1) == ')' then
        if j+1 == s.size && atChar s j == '?' then return ← bad i (i+1) "unclosed group"
        scan s fuel j {fl := f} (⟨ch,i,some (ng+1)⟩ :: stk) (ng+1) names
      else
        let k := j+1
        let kind := atChar s k
        if kind == '!' || kind == '=' then return ← bad i (k+1) lookAround
        if kind == '<' && (atChar s (k+1) == '=' || atChar s (k+1) == '!') then
          return ← bad i (k+2) lookAround
        if kind == '<' || (kind == 'P' && atChar s (k+1) == '<') then
          let (info,e) ← groupName s (if kind == '<' then k+1 else k+2) names (ng+1)
          scan s fuel e {fl := f} (⟨ch,i,some (ng+1)⟩ :: stk) (ng+1) (info :: names)
        else
          let (g,e) ← flags s f k
          if atChar s e == ')' then
            scan s fuel (e+1) {ch with fl := g, quantOK := false} stk ng names
          else
            scan s fuel (e+1) {fl := g} (⟨ch,i,none⟩ :: stk) ng names
    | ')' =>
      let l :: tail := stk | return ← bad i (i+1) "unopened group"
      if tail.length ≥ 250 then
        return ← bad l.pos (i+1) "exceed the maximum number of nested parentheses/brackets (250)"
      let e := ch.finish
      let e := match l.capture with | none => e | some k => .cap k e
      scan s fuel (i+1) (l.outer.push e) tail ng names
    | '|' => scan s fuel (i+1) {ch with choices := chain ch.pieces :: ch.choices, pieces := [], quantOK := false} stk ng names
    | '?' | '*' | '+' | '{' =>
      if !ch.quantOK then return ← bad i (i+1) missing
      let e :: rest := ch.pieces | return ← bad i (i+1) missing
      let (lo,hi,j) ← if c == '{' then counts s f i else pure (if c == '+' then 1 else 0, if c == '?' then some 1 else none, i+1)
      let lazyQ := atChar s j == '?'
      let e := Expr.rep e lo hi (lazyQ == f.ungreedy)
      scan s fuel (if lazyQ then j+1 else j) {ch with pieces := e :: rest} stk ng names
    | '[' =>
      let (p,e) ← parseClass s f i
      scan s fuel e (ch.push (.atom p)) stk ng names
    | '\\' =>
      let (it,e) ← escaped f s i false
      scan s fuel e (ch.push (it.expr f)) stk ng names
    | '.' =>
      if f.validate && !f.unicode then return ← bad i (i+1) invalidUtf
      let p := fun a => f.dotAll || (a != '\n' && (!f.crlf || a != '\r'))
      scan s fuel (i+1) (ch.push (.atom p 125)) stk ng names
    | '^' =>
      let e := Expr.look (if f.multiline then .lineStart else .start) f
      scan s fuel (i+1) (ch.push e) stk ng names
    | '$' =>
      let e := Expr.look (if f.multiline then .lineStop else .stop) f
      scan s fuel (i+1) (ch.push e) stk ng names
    | _ => scan s fuel (i+1) (ch.push (lit f c)) stk ng names

-- The reference grammar reports syntax errors before Unicode/UTF-8
-- translation errors, even when the syntax error is later in the pattern.
def parse (s : Input) : Parse Pattern :=
  match scan s (s.size+2) 0 {} [] 0 [] with
  | .error err =>
    if [invalidUtf, noUnicode, "Unicode property not found", "Unicode property value not found"].contains err.message then
      match scan s (s.size+2) 0 {fl := {validate := false}} [] 0 [] with
      | .error syntaxErr => .error syntaxErr
      | .ok _ => .error err
    else .error err
  | .ok pat => .ok pat

end Rnr.RxParse

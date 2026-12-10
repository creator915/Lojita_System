import Hck.RegexAst
import Hck.RegexReader
namespace Hck.RegexParser

open Hck.RegexAst Hck.RegexReader

structure Terms where
  parts : List Expr := []
  choices : List Expr := []

def revJoin (op : Expr → Expr → Expr) : List Expr → Expr
  | [] => .eps
  | h :: t => t.foldl (fun rhs lhs => op lhs rhs) h

def Terms.finish (t : Terms) : Expr := revJoin .alt (revJoin .cat t.parts :: t.choices)

def Terms.push (t : Terms) (e : Expr) : Terms := { t with parts := e :: t.parts }

def pieceExpr (f : Flags) : Piece → Expr
  | .lit n raw =>
    let wide := n ≥ 128 && !raw
    .atom ⟨.range n n, f.unicode || wide, f.icase && (f.unicode || !wide)⟩
  | .guard g => .guard g
  | .chars cl => .atom ⟨cl, f.unicode, f.icase⟩

def dotExpr (f : Flags) : Expr :=
  let set := if f.dotAll then Chars.prop .all false
             else if f.crlf then .neg (.union (.range 10 10) (.range 13 13))
             else .neg (.range 10 10)
  .atom ⟨set, f.unicode, false⟩

def setFlag (f : Flags) (val : Bool) : Char → Option Flags
  | 'i' => some { f with icase := val }
  | 'm' => some { f with multi := val }
  | 's' => some { f with dotAll := val }
  | 'R' => some { f with crlf := val }
  | 'U' => some { f with ungreedy := val }
  | 'u' => some { f with unicode := val }
  | 'x' => some { f with extended := val }
  | _ => none

inductive GroupKind where
  | scoped (f : Flags) (name : Option String)
  | directive (f : Flags)

def flagSeq (r : Input) (start : Nat) :
    Nat → Nat → Flags → List (Char × Nat) → Bool → Bool → Except Err (GroupKind × Nat)
  | 0, _, _, _, _, _ => errAt start "unclosed group"
  | k+1, i, f, seen, neg, dangling => do
    if i ≥ r.size then
      if seen.isEmpty then return ← errAt start "unclosed group"
      return ← errAt i "expected flag but got end of regex"
    match ch r i with
    | ':' | ')' =>
      if dangling then return ← errAt (i-1) "dangling flag negation operator"
      if ch r i == ':' then return (.scoped f none,i+1)
      if seen.isEmpty then return ← errAt i "repetition operator missing expression"
      return (.directive f,i+1)
    | '-' =>
      if let some (_,old) := seen.find? (fun t => t.1 == '-') then
        return ← doubleErr old i "flag negation operator repeated"
      flagSeq r start k (i+1) f (('-',i)::seen) true true
    | c =>
      let some g := setFlag f (!neg) c | errAt i "unrecognized flag"
      if let some (_,old) := seen.find? (fun t => t.1 == c) then return ← doubleErr old i "duplicate flag"
      flagSeq r start k (i+1) g ((c,i) :: seen) neg false

def groupStart (r : Input) (f : Flags) (i : Nat) : Except Err (GroupKind × Nat) := do
  let q := skip r f (i+1)
  if ch r q != '?' then return (.scoped f none,i+1)
  let j := q+1
  let c := ch r j
  if c == '=' || c == '!' || (c == '<' && (ch r (j+1) == '=' || ch r (j+1) == '!')) then
    let width := if c == '<' then j+2-i else j+1-i
    return ← errAt i "look-around, including look-ahead and look-behind, is not supported" width
  if c == '<' || (c == 'P' && ch r (j+1) == '<') then
    let a := if c == '<' then j+1 else j+2
    let e := takeWhile r (fun v => isLetter v.toNat || uniDigit v.toNat || v == '_' ||
                                  v == '.' || v == '[' || v == ']') a
    if ch r a == '>' then return ← errAt a "empty capture group name"
    if e == r.size then return ← errAt a "unclosed capture group name" (e-a)
    if !isLetter (ch r a).toNat && ch r a != '_' then return ← errAt a "invalid capture group character"
    if ch r e != '>' then return ← errAt e "invalid capture group character"
    return (.scoped f (some (slice r a e)),e+1)
  flagSeq r i (r.size-j+1) j f [] false false

def decimal (r : Input) (i : Nat) : Except Err (Nat × Nat) := do
  let e := takeWhile r (fun c => asciiDigit c.toNat) i
  if e == i then return ← errAt i "repetition quantifier expects a valid decimal"
  let v : Nat := (r.extract i e).foldl (fun a c => min 4294967296 (a*10 + (c.toNat-48))) 0
  if v > 4294967295 then return ← errAt i "decimal literal invalid" (e-i)
  return (v,e)

def countSpec (r : Input) (f : Flags) (i : Nat) : Except Err (Nat × Option Nat × Nat) := do
  let space := fun j => skip r f (takeWhile r (fun c => white c.toNat) j)
  let a := space (i+1)
  if a == r.size then return ← errAt i "unclosed counted repetition" (a-i)
  let (lo,e) ← decimal r a
  let j := space e
  if ch r j == '}' then return (lo,some lo,j+1)
  if ch r j != ',' then return ← errAt i "unclosed counted repetition" (j-i)
  let b := space (j+1)
  if ch r b == '}' then return (lo,none,b+1)
  if b == r.size then return ← errAt i "unclosed counted repetition" (b-i)
  let (hi,t) ← decimal r b
  let z := space t
  if ch r z != '}' then return ← errAt i "unclosed counted repetition" (z-i)
  if lo > hi then return ← errAt i "invalid repetition count range, the start must be <= the end" (z+1-i)
  return (lo,some hi,z+1)

def repeatSpec (r : Input) (f : Flags) (i : Nat) : Except Err (Nat × Option Nat × Nat) :=
  match ch r i with
  | '?' => .ok (0,some 1,i+1)
  | '*' => .ok (0,none,i+1)
  | '+' => .ok (1,none,i+1)
  | _ => countSpec r f i

structure Frame where
  start : Nat
  saved : Terms
  flags : Flags

def parseLoop (r : Input) :
    Nat → Nat → Flags → Terms → List Frame → List (String × Nat) → Except Err Expr
  | 0, i, _, _, _, _ => errAt i "unexpected end of pattern"
  | fuel+1, pos, f, acc, stack, names => do
    let i := skip r f pos
    if i ≥ r.size then
      if let h :: _ := stack then return ← errAt h.start "unclosed group"
      return acc.finish
    match ch r i with
    | '(' =>
      let (how,j) ← groupStart r f i
      match how with
      | .directive g => parseLoop r fuel j g (acc.push .eps) stack names
      | .scoped g name =>
        if stack.length ≥ 250 then
          return ← errAt i "exceed the maximum number of nested parentheses/brackets (250)"
        let ns ← match name with
          | none => pure names
          | some n =>
            let pos := j-1-n.length
            if let some (_,old) := names.find? (fun x => x.1 == n) then doubleErr old pos "duplicate capture group name" n.length
            else pure ((n,pos) :: names)
        parseLoop r fuel j g {} (⟨i,acc,f⟩ :: stack) ns
    | ')' =>
      match stack with
      | [] => errAt i "unopened group"
      | h :: t => parseLoop r fuel (i+1) h.flags (h.saved.push acc.finish) t names
    | '|' =>
      parseLoop r fuel (i+1) f ⟨[],revJoin .cat acc.parts :: acc.choices⟩ stack names
    | '*' | '+' | '?' | '{' =>
      let a :: as := acc.parts | errAt i "repetition operator missing expression"
      let (lo,hi,j) ← repeatSpec r f i
      let k := skip r f j
      let lazyQ := ch r k == '?'
      let rep := Expr.rep a lo hi (lazyQ == f.ungreedy)
      parseLoop r fuel (if lazyQ then k+1 else k) f { acc with parts := rep :: as } stack names
    | '[' =>
      let (set,j) ← readClass r f i
      parseLoop r fuel j f (acc.push (pieceExpr f (.chars set))) stack names
    | '\\' =>
      let (v,j) ← escape r f i
      parseLoop r fuel j f (acc.push (pieceExpr f v)) stack names
    | c =>
      let e := match c with
        | '.' => dotExpr f
        | '^' => Expr.guard (if f.multi then .startLine f.crlf else .startText)
        | '$' => Expr.guard (if f.multi then .endLine f.crlf else .endText)
        | _ => pieceExpr f (.lit c.toNat false)
      parseLoop r fuel (i+1) f (acc.push e) stack names

private def copies (c : Char) (n : Nat) := String.ofList (List.replicate n c)

private def underline (base width : Nat) (e : Err) : String := Id.run do
  let hi := min (base + width + 1) (max e.pos (e.other.getD 0) + max 1 e.width)
  let mut s := ""
  for i in [base:hi] do
    let hit := (e.pos <= i && i < e.pos + max 1 e.width) ||
      e.other.any (fun k => k <= i && i < k + max 1 e.width)
    s := s.push (if hit then '^' else ' ')
  return s.trimAsciiEnd.toString

def renderErr (s : String) (e : Err) : String := Id.run do
  let tail := "\nerror: " ++ e.msg
  if !s.contains '\n' then
    return "regex parse error:\n    " ++ s ++ "\n    " ++ underline 0 s.length e ++ tail
  let bar := copies '~' 79
  let lines := s.splitOn "\n"
  let lines := if lines.getLast? == some "" then lines.dropLast else lines
  let digits := (toString lines.length).length
  let mut acc := "regex parse error:\n" ++ bar ++ "\n"
  let mut base := 0
  for (l,i) in lines.zipIdx do
    let num := toString (i+1)
    acc := acc ++ copies ' ' (digits-num.length) ++ num ++ ": " ++ l ++ "\n"
    let mark := underline base l.length e
    if !mark.isEmpty then acc := acc ++ copies ' ' (digits+2) ++ mark ++ "\n"
    base := base + l.length + 1
  return acc ++ bar ++ tail

def parse (s : String) : Except String Expr :=
  let r := s.toList.toArray
  match parseLoop r (r.size+1) 0 {} {} [] [] with
  | .error e => .error (renderErr s e)
  | .ok re => .ok re

end Hck.RegexParser

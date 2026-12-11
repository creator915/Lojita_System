import Rg.RegexAst
import Rg.RegexChar
import Rg.RegexLex
import Rg.RegexClass
namespace Rg.RegexParser
open Rg.RegexAst Rg.RegexChar Rg.RegexLex Rg.RegexClass

structure Frame where
  atChar : Nat := 0
  capNum : Option Nat := none
  saveFlags : Flags := {}
  seqRev : List Rx := []
  altRev : List Rx := []

private def seqRx (fr : Frame) : Rx := combine .cat fr.seqRev.reverse.toArray
private def finish (fr : Frame) : Rx :=
  let r := seqRx fr
  let body := if fr.altRev.isEmpty then r else combine .alt (r :: fr.altRev).reverse.toArray
  match fr.capNum with
  | none => body
  | some n => .cap n body

private def digitCount : P Nat := do
  let p ← atPos
  let dig ← takeIf Char.isDigit
  if dig.isEmpty then return ← failAt p 1 "repetition quantifier expects a valid decimal"
  let n := dig.toList.foldl (fun v c => min 0x100000000 (10*v + (c.toNat-48))) 0
  if n > 0xffffffff then return ← failAt p dig.length "decimal literal invalid"
  return n

private def countSpace : P Unit := do
  let _ ← takeIf Char.isWhitespace
  skip

private def bounds (p : Nat) (c : Char) : P (Nat × Option Nat) := do
  if c == '*' then return (0,none)
  if c == '+' then return (1,none)
  if c == '?' then return (0,some 1)
  countSpace
  let lo ← digitCount
  countSpace
  let mut hi := some lo
  if (← peek) == ',' then
    adv
    countSpace
    hi ← if (← peek) == '}' then pure none else some <$> digitCount
    countSpace
  if (← peek) != '}' then return ← failAt p ((← atPos)-p) "unclosed counted repetition"
  adv
  if hi.any (· < lo) then
    return ← failAt p ((← atPos)-p) "invalid repetition count range, the start must be <= the end"
  return (lo,hi)

private def newCap (name : String) : P Nat := do
  let s ← get
  let k := s.nextCap
  set { s with nextCap := k+1, groups := (k,name) :: s.groups }
  return k

private def namedCap : P Nat := do
  let p ← atPos
  let name ← takeIf (· != '>')
  let first := name.toList.head?.getD (Char.ofNat 0)
  if name.isEmpty then return ← failAt p 1 "empty capture group name"
  if !(alpha first.toNat || first == '_') then return ← failAt p 1 "invalid capture group character"
  let valid := name.toList.takeWhile (fun c => alpha c.toNat || decimal c.toNat || ['_','.','[',']'].contains c)
  if valid.length < name.length then return ← failAt (p+valid.length) 1 "invalid capture group character"
  if ← eof then return ← failAt p name.length "unclosed capture group name"
  adv
  if let some (_,atName) := (← get).namedPos.find? (fun x => x.1 == name) then
    return ← failPair atName p name.length "duplicate capture group name"
  modify fun s => {s with namedPos := (name,p) :: s.namedPos}
  newCap name

private def setFlag (f : Flags) (c : Char) (v : Bool) : Option Flags :=
  match c with
  | 'i' => some { f with icase := v }
  | 'm' => some { f with multi := v }
  | 's' => some { f with dotAll := v }
  | 'R' => some { f with crlf := v }
  | 'U' => some { f with swap := v }
  | 'u' => some { f with unicode := v }
  | 'x' => some { f with verbose := v }
  | _ => none

-- true denotes a scoped flag list (ends in a colon), false a flag-only group.
private def flagsLoop (p : Nat) : Nat → Flags → List Char → Bool → Bool → P Bool
  | 0, _, _, _, _ => failAt p 1 "unclosed group"
  | k+1, f, seen, enable, lastDash => do
    if ← eof then return ← failAt p 1 "unclosed group"
    let j ← atPos
    let c ← pop
    if c == ':' || c == ')' then
      if lastDash then return ← failAt (j-1) 1 "dangling flag negation operator"
      if c == ')' && seen.isEmpty then return ← failAt (p+1) 1 "repetition operator missing expression"
      modify fun s => { s with flags := f, raw := s.raw || !f.unicode }
      return c == ':'
    if c == '-' then
      if !enable then
        let old := ((← get).input.extract (p+2) j).toList.idxOf '-'
        return ← failPair (p+2+old) j 1 "flag negation operator repeated"
      return ← flagsLoop p k f seen false true
    let some f' := setFlag f c enable | return ← failAt j 1 "unrecognized flag"
    if seen.contains c then
      let old := ((← get).input.extract (p+2) j).toList.idxOf c
      return ← failPair (p+2+old) j 1 "duplicate flag"
    flagsLoop p k f' (c :: seen) enable false

private def groupHead (p : Nat) : P (Bool × Option Nat) := do
  if (← peek) != '?' then return (true, some (← newCap ""))
  adv
  let c ← peek
  let d ← peek 1
  if c == '=' || c == '!' || (c == '<' && (d == '=' || d == '!')) then
    return ← failAt p (if c == '<' then 4 else 3)
      "look-around, including look-ahead and look-behind, is not supported"
  if c == '<' || (c == 'P' && d == '<') then
    adv (if c == 'P' then 2 else 1)
    return (true, some (← namedCap))
  if c == ':' then adv; return (true,none)
  let s ← get
  return (← flagsLoop p (s.input.size - p + 1) s.flags [] true false, none)

private def simple (c : Char) (f : Flags) : P Rx := do
  if c == '[' then
    let item ← parseClass 250
    if let some n := item.one then
      note n
    return .cls f.unicode item.test
  if c == '\\' then
    let a ← escapeAtom
    if let .lit n _ := a then note n
    return a.toRx f
  adv
  match c with
  | '^' => return .anchor (if f.multi then .bol f.crlf f.delim else .first)
  | '$' => return .anchor (if f.multi then .eol f.crlf f.delim else .last)
  | '.' => return .cls f.unicode fun n => f.dotAll || (n != f.delim && (!f.crlf || n != 13))
  | _ => note c.toNat; return literal f c.toNat

private def loop : Nat → Nat → Frame → List Frame → P Rx
  | 0, _, fr, _ => failAt fr.atChar 1 "unclosed group"
  | fuel+1, depth, fr, stack => do
    skip
    if ← eof then
      if !stack.isEmpty then return ← failAt fr.atChar 1 "unclosed group"
      return finish fr
    let p ← atPos
    let f := (← get).flags
    let c ← peek
    match c with
    | '(' =>
      adv
      let (scope, num) ← groupHead p
      if !scope then return ← loop fuel depth fr stack
      if depth ≥ 250 then return ← failAt p 1 "exceed the maximum number of nested parentheses/brackets (250)"
      loop fuel (depth+1) {atChar := p, capNum := num, saveFlags := f} (fr :: stack)
    | ')' =>
      adv
      let parent :: rest := stack | return ← failAt p 1 "unopened group"
      modify fun s => { s with flags := fr.saveFlags }
      loop fuel (depth-1) {parent with seqRev := finish fr :: parent.seqRev} rest
    | '|' =>
      adv
      loop fuel depth {fr with seqRev := [], altRev := seqRx fr :: fr.altRev} stack
    | '+' | '?' | '*' | '{' =>
      let r :: rs := fr.seqRev | return ← failAt p 1 "repetition operator missing expression"
      adv
      let (lo,hi) ← bounds p c
      skip
      let lazyQ := (← peek) == '?'
      if lazyQ then adv
      loop fuel depth {fr with seqRev := .rep r lo hi (lazyQ == f.swap) :: rs} stack
    | _ =>
      let r ← simple c f
      loop fuel depth {fr with seqRev := r :: fr.seqRev} stack

def parse (src : String) (flags : Flags) : Except String Parsed := do
  let a := src.toList.toArray
  let (r,s) ← (loop (a.size+2) 0 {} []).run {input := a, flags, raw := !flags.unicode}
  return {rx := r, groups := s.groups.reverse, upper := s.upper, sawLiteral := s.sawLiteral,
          hasLF := s.hasLF, hasNul := s.hasNul, raw := s.raw}

end Rg.RegexParser

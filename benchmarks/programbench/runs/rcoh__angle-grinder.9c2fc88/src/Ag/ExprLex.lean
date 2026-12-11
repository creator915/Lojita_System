import Ag.Types
namespace Ag.ExprLex

open Ag.Types

inductive Kind | word | quoted | sym
  deriving Inhabited, BEq

structure Token where
  kind : Kind
  val : String
  lo : Nat
  hi : Nat
  deriving Inhabited

def badSyntax : Diag := {msg := "unrecognized syntax"}

private def hex? (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat-'0'.toNat)
  else if c.toLower ≥ 'a' && c.toLower ≤ 'f' then some (c.toLower.toNat - 'a'.toNat + 10)
  else none

private def u? (a b c d : Char) : Option Nat := do
  return (((← hex? a)*16 + (← hex? b))*16 + (← hex? c))*16 + (← hex? d)

private def quoted (q : Char) : List Char → List Char → Nat → Option (String × Nat × List Char)
  | [], _, _ => none
  | '\\' :: 'u' :: a :: b :: c :: d :: '\\' :: 'u' :: e :: f :: g :: h :: rest, acc, i => do
    let u ← u? a b c d
    let v ← u? e f g h
    if u ≥ 0xD800 && u ≤ 0xDBFF && v ≥ 0xDC00 && v ≤ 0xDFFF then
      quoted q rest (Char.ofNat (65536 + (u-0xD800)*1024 + (v-0xDC00)) :: acc) (i+12)
    else quoted q rest (Char.ofNat v :: Char.ofNat u :: acc) (i+12)
  | '\\' :: 'u' :: a :: b :: c :: d :: rest, acc, i => do
    let u ← u? a b c d
    quoted q rest (Char.ofNat u :: acc) (i+6)
  | '\\' :: e :: rest, acc, i =>
    let esc := match e with
      | 'n' => ['\n'] | 'r' => ['\r'] | 't' => ['\t'] | '0' => [Char.ofNat 0]
      | 'b' => [Char.ofNat 8] | 'f' => [Char.ofNat 12]
      | '\\' | '"' | '\'' | '/' => [e]
      | _ => [e, '\\']
    quoted q rest (esc ++ acc) (i+2)
  | c :: rest, acc, i =>
    if c == q then some (str acc.reverse, i+1, rest) else quoted q rest (c::acc) (i+1)

private def wordChar (c : Char) : Bool := c.isAlpha || c.isDigit || c == '_' || c == '@' || c == 'µ'

private def isDouble (a b : Char) : Bool :=
  ((a == '=' || a == '!' || a == '<' || a == '>') && b == '=') ||
  (a == '<' && b == '>') || (a == '&' && b == '&') || (a == '|' && b == '|')

private def scan : Nat → List Char → Nat → List Token → Except Diag (Array Token)
  | _, [], _, acc => .ok acc.reverse.toArray
  | 0, _::_, _, _ => .error badSyntax
  | n+1, c :: cs, i, acc =>
    if c.isWhitespace then scan n cs (i+1) acc else
    if c == '"' || c == '\'' then
      match quoted c cs [] (i+1) with
      | some (s,k,tail) => scan n tail k (⟨.quoted,s,i,k⟩ :: acc)
      | none => .error {msg := "unrecognized syntax"}
    else if wordChar c then
      let (word,rest) := cs.span wordChar
      let hi := i + 1 + word.length
      scan n rest hi (⟨.word, str (c::word), i, hi⟩ :: acc)
    else
      match cs with
      | d :: rest =>
        if isDouble c d then scan n rest (i+2) (⟨.sym, str [c,d], i, i+2⟩ :: acc)
        else scan n cs (i+1) (⟨.sym, String.singleton c, i, i+1⟩ :: acc)
      | [] => scan n [] (i+1) (⟨.sym, String.singleton c, i, i+1⟩ :: acc)

def lex (s : String) : Except Diag (Array Token) :=
  let cs := s.toList
  scan cs.length cs 0 []

end Ag.ExprLex

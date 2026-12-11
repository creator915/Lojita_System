import Ag.Types
namespace Ag.AggSyntax

open Ag.Types

def nameChar (c : Char) : Bool := c.isAlphanum || c == '_' || c == '.'

/-- Separate the initial operator token without consuming its argument. -/
def headTail (s : String) : String × String :=
  let cs := (trim s).toList
  (str (cs.takeWhile nameChar), trim (str (cs.dropWhile nameChar)))

def opens (c : Char) := c == '(' || c == '['
def closes (c : Char) := c == ')' || c == ']'
def quoteChar (c : Char) := c == '"' || c == '\'' || c == '`'

/-- Locate an unquoted top-level keyword, preserving the spelling of both
    substrings (in particular a group-by expression used as a column name). -/
private def keywordAux (key : List Char) :
    List Char → List Char → Nat → Option Char → Bool → Bool → Option (String × String)
  | [], _, _, _, _, _ => none
  | c::cs, acc, depth, some q, esc, _ =>
    let q' := if c == q && !esc then none else some q
    keywordAux key cs (c::acc) depth q' (c == '\\' && !esc) false
  | c::cs, acc, depth, none, _, canStart =>
    let rest := c::cs
    if depth == 0 && canStart && rest.take key.length == key &&
        ((rest.drop key.length).head?.all fun k => !nameChar k) then
      some (trim (str acc.reverse), trim (str (rest.drop key.length)))
    else
      let depth' := if opens c then depth+1 else if closes c then depth-1 else depth
      keywordAux key cs (c::acc) depth' (if quoteChar c then some c else none)
        false (c.isWhitespace || closes c)

def keyword (s w : String) := keywordAux w.toList s.toList [] 0 none false true

private def parenAux : List Char → List Char → Nat → Option Char → Bool → Option (String × String)
  | [], _, _, _, _ => none
  | c::cs, acc, depth, some q, esc =>
    parenAux cs (c::acc) depth (if c == q && !esc then none else some q)
      (c == '\\' && !esc)
  | c::cs, acc, depth, none, _ =>
    if c == ')' && depth == 0 then some (trim (str acc.reverse), trim (str cs))
    else parenAux cs (c::acc)
      (if c == '(' then depth+1 else if c == ')' then depth-1 else depth)
      (if quoteChar c then some c else none) false

/-- Parse one balanced parenthesized expression and keep the stage suffix. -/
def parens (s : String) : Option (String × String) :=
  match (trim s).toList with
  | '(' :: cs => parenAux cs [] 0 none false
  | _ => none

def parseError (msg : String) (frag label : String := "") : Diag :=
  { msg, frag, label }

def trailing (s : String) : Diag :=
  parseError "unrecognized syntax" s "unrecognized syntax"

def aliasName (s dflt : String) : Except Diag String :=
  if s.isEmpty then .ok dflt else
  match keyword s "as" with
  | some ("", name) =>
    if name.isEmpty then .error (parseError "expecting a column name")
    else if name.toList.all fun c => c.isAlphanum || c == '_' then .ok name
    else .error (trailing name)
  | _ => .error (trailing s)

end Ag.AggSyntax

import Ag.Types
import Ag.RegexBase
import Ag.RegexLex
import Ag.RegexParse
import Ag.RegexMachine
namespace Ag.Regex
open Ag.Types Ag.RegexBase
open Ag.RegexLex (Input span part)

def ws (c : Char) := spaceCode c.toNat false
def ident (c : Char) := c.isAlpha || c.isDigit || c == '_'

def start? (s : Input) : Option Nat := do
  let i := span s 0 ws
  let j := span s i ident
  if part s i j != "parse" then none else
  let k := span s j ws
  let z := span s k ident
  if part s k z == "regex" then some z else none

structure Quoted where
  pattern : String
  rawToken : String
  stop : Nat

def expectQuote (frag : String) : Diag := {
  msg := "expecting a quoted string"
  frag := frag
  helps := ["Enclose the text in a single or double-quoted string"]
}

-- Remove the query's quoting layer only: unknown escapes (e.g. backslash-w)
-- are passed on intact to the regexp parser.
def readQuote (s : Input) (start : Nat) (q : Char) :
    Nat → Nat → List Char → Except Diag Quoted
  | 0, _, _ => .error (expectQuote (part s start s.size))
  | fuel+1, i, acc =>
    match s[i]? with
    | none => .error (expectQuote (part s start s.size))
    | some c =>
      if c == q then .ok ⟨String.ofList acc.reverse,part s start (i+1),i+1⟩
      else if c == '\\' then
        match s[i+1]? with
        | none => .error (expectQuote (part s start s.size))
        | some n =>
          let acc := if n == q || n == '\\' then n::acc else n::c::acc
          readQuote s start q fuel (i+2) acc
      else readQuote s start q fuel (i+1) (c::acc)

def quote (s : Input) (after : Nat) : Except Diag Quoted := do
  let i := span s after ws
  let some q := s[i]? | return ← .error (expectQuote "regex")
  if q != '"' && q != '\'' then
    return ← .error (expectQuote (part s i (span s i (fun c => !ws c))))
  readQuote s i q (s.size+1-i) (i+1) []

structure Token where
  text : String
  gap : Nat
  start : Nat
  stop : Nat

-- Only split top-level whitespace. A source expression may contain nested
-- calls, indexing, or quoted strings whose contents look like modifiers.
def tokEnd (s : Input) : Nat → Nat → Nat → Option Char → Bool → Nat
  | 0, i, _, _, _ => i
  | n+1, i, d, q, esc =>
    match s[i]? with
    | none => i
    | some c =>
      match q with
      | some delim => tokEnd s n (i+1) d
          (if c == delim && !esc then none else q) (c == '\\' && !esc)
      | none =>
        if ws c && d == 0 then i
        else if c == '"' || c == '\'' then tokEnd s n (i+1) d (some c) false
        else if c == '(' || c == '[' || c == '{' then tokEnd s n (i+1) (d+1) none false
        else if c == ')' || c == ']' || c == '}' then tokEnd s n (i+1) (d-1) none false
        else tokEnd s n (i+1) d none false

def tokens (s : Input) : Nat → Nat → List Token → List Token
  | 0, _, out => out.reverse
  | n+1, gap, out =>
    let i := span s gap ws
    if i ≥ s.size then out.reverse else
    let j := tokEnd s (s.size-i) i 0 none false
    tokens s n j (⟨part s i j,gap,i,j⟩::out)

structure Options where
  field : Option String := none
  nodrop : Bool := false
  noconvert : Bool := false
  deriving Inhabited

def clause (t : Token) :=
  t.text == "as" || t.text == "from" || t.text == "nodrop" || t.text == "noconvert"

def asErr (frag : String) : Diag := {
  msg := "the parse regex operator does not support an 'as' clause"
  frag := frag, label := "remove this"
  helps := ["remove the 'as' clause, the named capture groups in the regular expression determine the output column"]
}

def unexpected (frag : String) : Diag := {
  msg := "unrecognized option, only the 'from' and 'nodrop' options are available", frag := frag
}

-- Keep a spaced infix expression together, but leave an adjacent bare word
-- after a complete field selector for option diagnostics (e.g. "from x foo").
def fieldEnd (last : Token) : List Token → Token × List Token
  | [] => (last,[])
  | t :: ts =>
    let op := fun (c : Char) => "+-*/%<>=!~&|?.".toList.contains c
    let connected := last.text.toList.getLast?.any op || t.text.toList.head?.any
      (fun c => op c || c == '(' || c == '[')
    if !clause t && connected then fieldEnd t ts else (last,t::ts)

def clauses (s : Input) : Nat → List Token → Options → Except Diag Options
  | _, [], opts => .ok opts
  | 0, t :: _, _ => .error (unexpected t.text)
  | n+1, t :: rest, opts =>
    if opts.noconvert || (opts.nodrop && t.text != "noconvert") then .error (unexpected t.text) else
    match t.text with
    | "as" =>
      let names := rest.takeWhile (fun x => !clause x)
      let j := (names.getLast?.map Token.stop).getD t.stop
      .error (asErr (part s t.gap j))
    | "from" =>
      if opts.field.isSome then .error (unexpected t.text) else
      match rest with
      | a :: ts =>
        if clause a then .error { msg := "expecting an expression", frag := t.text } else
        let (b,more) := fieldEnd a ts
        clauses s n more { opts with field := some (part s a.start b.stop) }
      | [] => .error { msg := "expecting an expression", frag := t.text }
    | "nodrop" => clauses s n rest { opts with nodrop := true }
    | "noconvert" => clauses s n rest { opts with noconvert := true }
    | _ => .error (unexpected t.text)

def repeatChar (n : Nat) (c : Char) : String := String.ofList (List.replicate n c)

def issueDiag (q : Quoted) (e : Issue) : Diag :=
  let underline := match e.first with
    | none => repeatChar e.atPos ' ' ++ repeatChar e.width '^'
    | some (a,k) => repeatChar a ' ' ++ repeatChar k '^' ++
        repeatChar (e.atPos-(a+k)) ' ' ++ repeatChar e.width '^'
  { msg := "invalid regular expression", frag := q.rawToken
    label := "regex parse error:\n    " ++ q.pattern ++ "\n    " ++ underline ++ "\nerror: " ++ e.msg }

def unnamedDiag (q : Quoted) (n : Nat) : Diag := {
  msg := "regular expression for the parse operator cannot have unnamed captures"
  frag := q.rawToken, label := "contains " ++ toString n ++ " unnamed capture(s)"
  helps := ["name the capture groups by adding -- ?P<capname> -- right after the left parenthesis"]
}

def inputText (source : Option Eval) (r : Row) : Except String String :=
  match source with
  | none => .ok r.raw
  | some get => do
    match ← get r with
    | .str s => return s
    | .null => .error "Found None, expected String"
    | _ => .error "Expected string, found other"

def evalRow (m : Ag.RegexMachine.Machine) (source : Option Eval) (opts : Options)
    (r : Row) : Except String (Option Row) := do
  let s ← inputText source r
  let vals := Ag.RegexMachine.run m (trimU s)
  if vals.isNone && !opts.nodrop then return none
  let vs := vals.getD #[]
  let mut out := r
  for i in [:m.names.size] do
    if let some name := m.names[i]? then
      let v : V := match vs[i]?.join with
        | none => .null
        | some x => if opts.noconvert then .str (trimU x) else convert x
      out := out.put name v
  return some out

def stage (expr : ExprCompiler) (s : Input) (after : Nat) : Except Diag Step := do
  let q ← quote s after
  let ts := tokens s (s.size+1-q.stop) q.stop []
  let opts ← clauses s (ts.length+1) ts {}
  let p ← (Ag.RegexParse.parse q.pattern).mapError (issueDiag q)
  if p.unnamed != 0 then return ← .error (unnamedDiag q p.unnamed)
  let some m := Ag.RegexMachine.build? p | return ← .error {
    msg := "invalid regular expression", frag := q.rawToken, label := "compiled regex exceeds size limit" }
  let source ← match opts.field with
    | some text => (expr text).map some
    | none => pure none
  return .row (evalRow m source opts)

def compile (expr : ExprCompiler) (s : String) : Option (Except Diag Step) :=
  let input := s.toList.toArray
  (start? input).map (stage expr input)

end Ag.Regex

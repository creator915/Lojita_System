import LojitaCtx.Posix.Program
import Pier.Host
namespace Pier.Words
open Pier.Host

-- Words retain their original quoting until the command actually runs.
-- This matters for $? and for variables assigned by earlier commands.
structure Command where
  words : List String
  after : String := ""
  line : Nat := 1
  deriving Repr, Inhabited

structure Lex where
  commands : List Command := []
  words : List String := []
  word : String := ""
  quote : Char := '\x00'
  pairs : List (Char × Char) := []
  escape : Bool := false
  comment : Bool := false
  line : Nat := 1
  deriving Inhabited

def Lex.flush (s : Lex) : Lex :=
  if s.word.isEmpty then s else {s with words := s.word :: s.words, word := ""}

def Lex.separator (s : Lex) (op : String) : Lex :=
  let s := s.flush
  if s.words.isEmpty then s
  else {s with words := [], commands := ⟨s.words.reverse,op,s.line⟩ :: s.commands}

def Lex.push (s : Lex) (c : Char) : Lex := {s with word := s.word.push c}

def tokenize (input : String) : Except (Nat × String) (List Command) := do
  let mut s : Lex := {}
  let mut skip := false
  let chars := input.toList.toArray
  for i in [:chars.size] do
    if skip then
      skip := false
      continue
    let c := chars[i]?.getD '\x00'
    let next := chars[i+1]?.getD '\x00'
    let line := s.line + (if c == '\n' then 1 else 0)
    if s.comment then
      if c == '\n' then
        s := {(s.separator ";") with line, comment := false}
      continue
    if s.escape then
      s := {s.push c with line, escape := false}
    else if c == '\\' && s.quote != '\'' then
      if next == '\n' then
        s := {s with line := line+1}
        skip := true
      else s := {s.push c with escape := true}
    else if s.quote != '\'' && c == '$' && (next == '(' || next == '{') then
      let endChar := if next == '(' then ')' else '}'
      s := {(s.push c).push next with pairs := (endChar,s.quote)::s.pairs, quote := '\x00'}
      skip := true
    else if s.quote != '\x00' then
      s := {s.push c with line, quote := if s.quote == c then '\x00' else s.quote}
    else if c == '\'' || c == '"' || c == '\x60' then
      s := {s.push c with quote := c}
    else if let (endChar,prev) :: tail := s.pairs then
      if c == endChar then s := {s.push c with pairs := tail, quote := prev}
      else if c == '(' then s := {s.push c with pairs := (')',s.quote)::s.pairs}
      else s := {s.push c with line}
    else if c == '#' && s.word.isEmpty then s := {s with comment := true}
    else if c == ' ' || c == '\t' then s := s.flush
    else if c == '\n' then s := {s.separator ";" with line}
    else if c == ';' || c == '|' || c == '&' then
      let double := next == c && c != ';'
      let op := String.singleton c
      s := s.separator (if double then op ++ op else op)
      skip := double
    else if c == '<' || c == '>' then
      let numeric := ["0","1","2"].contains s.word
      let fd := if numeric then s.word else ""
      s := if numeric then {s with word := ""} else s.flush
      let op := fd.push c
      skip := next == c || next == '&'
      s := {s with words := (if skip then op.push next else op) :: s.words}
    else s := s.push c
  if s.quote != '\x00' then throw (s.line, "Unterminated quoted string")
  if let (c,_) :: _ := s.pairs then throw (s.line, "end of file unexpected (expecting \"" ++ String.singleton c ++ "\")")
  return (s.separator "").commands.reverse

structure Context where
  name : String
  args : List String
  env : Env
  localVars : Env := []
  code : Nat := 0
  exited : Bool := false
  errexit : Bool := false
  readAhead : String := ""
  deriving Inhabited, Repr

def Context.get (s : Context) (name : String) : Option String :=
  match name with
  | "#" => some (toString s.args.length)
  | "?" => some (toString s.code)
  | "@" | "*" => some (String.intercalate " " s.args)
  | "-" => some (if s.errexit then "e" else "")
  | _ =>
    match name.toNat? with
    | some i => (s.name::s.args)[i]?
    | none => (s.localVars.lookup name).orElse fun _ => s.env.lookup name

def varStart (c : Char) := c.isAlpha || c == '_'
def varChar (c : Char) := varStart c || c.isDigit

def identifier (s : String) : Bool :=
  s.toList.head?.any varStart && s.all varChar

def splitFields (s : String) :=
  (s.splitToList (fun c => c == ' ' || c == '\t' || c == '\n')).filter (!·.isEmpty)

def param (ctx : Context) (expr : String) : String :=
  if expr.length == 1 then (ctx.get expr).getD ""
  else if expr.startsWith "#" && expr.length > 1 then
    let key := (expr.drop 1).toString
    toString (((ctx.get key).getD "").utf8ByteSize)
  else
    let name := String.ofList (expr.toList.takeWhile (fun c => !"=:+-?".contains c))
    let op := (expr.drop name.length).toString
    let v := ctx.get name
    let absent := v.isNone || (op.startsWith ":" && v == some "")
    let op := if op.startsWith ":" then (op.drop 1).toString else op
    let alt := (op.drop 1).toString
    let alt := if alt.length >= 2 && ((alt.startsWith "\"" && alt.endsWith "\"") ||
        (alt.startsWith "'" && alt.endsWith "'")) then ((alt.drop 1).dropEnd 1).toString else alt
    let alt := if alt.startsWith "$" then (ctx.get (alt.drop 1).toString).getD "" else alt
    if op.startsWith "+" then (if absent then "" else alt)
    else if absent then alt else v.getD ""

-- Arithmetic expansions use a token count as the descent bound. Binary
-- operators associate left; the last least-precedence operator is the root.
def arithmeticTokens (ctx : Context) (expression : String) : List String := Id.run do
  let mut ts : List String := []
  let mut group := ""
  let mut braced := false
  for c in expression.toList ++ [' '] do
    if c == '{' && group == "$" then braced := true
    else if braced && c != '}' || varChar c || c == '$' then group := group.push c
    else
      if group != "" then
        let atom := if group.startsWith "$" then param ctx (group.drop 1).toString
          else if identifier group then (ctx.get group).getD "0" else group
        ts := atom :: ts
        group := ""
      if braced then braced := false
      else if !c.isWhitespace then ts := String.singleton c :: ts
  return ts.reverse

def precedenceOf : String → Nat
  | "+" | "-" => 1
  | "*" | "/" | "%" => 2
  | _ => 3

def calculate (budget : Nat) (ts : List String) : Int := Id.run do
  match budget with
  | 0 => return 0
  | n+1 =>
    if ts.length < 2 then return ((ts.headD "0").toInt?).getD 0
    let mut depth := 0
    let mut unary := true
    let mut priority := 3
    let mut splitAt := 0
    for (token,i) in ts.zipIdx do
      if token == "(" then depth := depth + 1
      else if token == ")" then depth := depth - 1
      else if depth == 0 && !unary && precedenceOf token < 3 && precedenceOf token ≤ priority then
        splitAt := i
        priority := precedenceOf token
      unary := token == "(" || precedenceOf token < 3
    if priority == 3 then
      let h := ts.headD ""
      if h == "(" then return calculate n ts.tail.dropLast
      return (if h == "-" then -1 else 1) * calculate n ts.tail
    let a := calculate n (ts.take splitAt)
    let b := calculate n (ts.drop (splitAt+1))
    return match ts[splitAt]?.getD "+" with
      | "*" => a * b
      | "/" => a.tdiv b
      | "%" => a.tmod b
      | "-" => a - b
      | _ => a + b

def group (cs : List Char) (l r : Char) : String × List Char := Id.run do
  let mut depth := 0
  let mut acc := ""
  for (c,i) in cs.zipIdx do
    if c == r && depth == 0 then return (acc, cs.drop (i+1))
    if c == l then depth := depth+1 else if c == r then depth := depth-1
    acc := acc.push c
  return (acc, [])

structure Fields where
  done : List String := []
  word : String := ""
  keep : Bool := false
  deriving Inhabited

def Fields.add (f : Fields) (words : List String) : Fields :=
  match words with
  | [] => f
  | w :: ws =>
    ws.foldl (fun a v => ⟨a.word :: a.done,v,true⟩) {f with word := f.word ++ w, keep := true}

def dollar (ctx : Context) (sub : String → Sys String) (quoted : Bool) (xs : List Char) :
    Sys (List String × List Char) := do
  let c::cs := xs | return (["$"], [])
  let split := fun (v : String) => if quoted then [v] else splitFields v
  if c == '(' then
    let (inner,tail) := group cs '(' ')'
    if inner.startsWith "(" && inner.endsWith ")" then
      let ts := arithmeticTokens ctx ((inner.drop 1).dropEnd 1).toString
      return ([toString (calculate (ts.length+1) ts)],tail)
    return (split (← sub inner), tail)
  let (key, rest) := if c == '{' then group cs '{' '}'
    else if varStart c then
      let key := xs.takeWhile varChar
      (String.ofList key,xs.drop key.length)
    else if c.isDigit || "@*#?$!-".contains c then (String.singleton c, cs)
    else ("",xs)
  if key == "" then return (["$"], rest)
  if key == "@" && quoted then return (ctx.args, rest)
  return (split (param ctx key), rest)

def expand (ctx : Context) (sub : String → Sys String) (raw : String) (single := false) :
    Sys (List String) := do
  let mut xs := raw.toList
  let mut fields : Fields := {}
  let mut quote := '\x00'
  if raw == "~" || raw.startsWith "~/" then
    fields := fields.add [((ctx.get "HOME").getD "~")]
    xs := xs.tail
  for _ in [:xs.length] do
    let c::cs := xs | break
    xs := cs
    if c == quote then
      quote := '\x00'
    else if quote == '\x00' && (c == '\'' || c == '"') then
      quote := c
      if xs.head? == some c then fields := fields.add [""]
    else if c == '\\' && quote != '\'' then
      if let d::ds := cs then
        if quote == '\x00' || "\\\"$\x60".contains d then
          fields := fields.add [String.singleton d]
          xs := ds
        else fields := fields.add ["\\"]
      else fields := fields.add ["\\"]
    else if c == '$' && quote != '\'' then
      let (ws,rest) ← dollar ctx sub (single || quote == '"') cs
      xs := rest
      fields := fields.add ws
    else if c == '\x60' && quote != '\'' then
      let (inner,rest) := group cs c c
      let v ← sub inner
      fields := fields.add (if single || quote == '"' then [v] else splitFields v)
      xs := rest
    else fields := {fields with word := fields.word.push c, keep := true}
  return if fields.keep then (fields.word :: fields.done).reverse else fields.done.reverse

end Pier.Words

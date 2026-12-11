import Chrom.Types
import Chrom.ProgScan
import Chrom.ProgWords
namespace Chrom.ProgRust

open Chrom.Types Chrom.ProgScan Chrom.ProgWords

inductive Scope where | normal | ty | functionName | modName
  deriving Inhabited, BEq
structure St where
  sc : Scope := .normal
  attr : Nat := 0
  strMode : Option Bool := none
  initial : Bool := true
  deriving Inhabited

def blockLen (cs : Cs) : Nat :=
  let rec scan : Cs → Nat → Nat → Nat
    | [], _, n => n
    | '/' :: '*' :: rest, d, n => scan rest (d+1) (n+2)
    | '*' :: '/' :: rest, d, n => if d == 1 then n+2 else scan rest (d-1) (n+2)
    | _ :: rest, d, n => scan rest d (n+1)
  scan (cs.drop 2) 1 2

def escapeLen (s : Cs) : Nat := Id.run do
  if starts s "\\u{" then
    let n := count hex (s.drop 3)
    if n > 0 && n ≤ 6 && atC s (3+n) == '}' then return 4+n
  if starts s "\\\n" then return 1
  return escLen s "0tnr\\\"'" 0 2 false

def number (s : Cs) : String × Nat := Id.run do
  if let some r := baseNum s "xX" "LiteralNumberHex" hex true then return r
  if let some r := baseNum s "b" "LiteralNumberBin" binary true then return r
  if let some r := baseNum s "o" "LiteralNumberOct" octal true then return r
  let digit := fun c => c.isDigit || c == '_'
  let n := count digit s
  let rest := s.drop n
  let dot := has rest '.' && !starts rest ".."
  let m := if dot then count digit (rest.drop 1) + 1 else 0
  let er := rest.drop m
  let sign := if charIn "+-" (atC er 1) then 2 else 1
  let e := if (!dot || m > 1) && charIn "eE" (atC er) && digit (atC er sign) then sign+count digit (er.drop sign) else 0
  return (if dot || e > 0 then "LiteralNumberFloat" else "LiteralNumberInteger",n+m+e)

def numberSuffixes := ["usize","isize","u64","u32","u16","u8","i64","i32","i16","i8","f64","f32"]

def upperName (s : String) : Bool :=
  let cs := s.toList
  let cs := if has cs '_' then cs.drop 1 else cs
  (atC cs).isUpper && cs.all (fun c => c.isUpper || c.isDigit || c == '_') &&
    (cs.filter Char.isUpper).length ≥ 2

def formatMacros := ["format","format_args","format_args_nl","print","println","eprint","eprintln","panic","todo","unreachable","unimplemented"]

def step (st : St) (c : Char) (tail : Cs) : St × Frag := Id.run do
  let s := c::tail
  let state := {st with initial := false}
  let norm := {state with sc := Scope.normal}
  let take := fun (next : St) k n => (next,part k s n)
  if let some format := st.strMode then
    if c == '"' then return take {norm with strMode := none} "LiteralString" 1
    if c == '\\' then
      let n := escapeLen s
      if n > 0 then return take state "LiteralStringEscape" n
    if format then
      if starts s "{{" || starts s "}}" then return take state "LiteralStringEscape" 2
      if c == '{' then
        if let some n := endDelim "}" false true tail then return take state "LiteralStringInterpol" (1+n)
    return take state "LiteralString" (1+count (fun d => d != '"' && d != '\\' && (!format || !(charIn "{}" d))) tail)
  if st.attr > 0 then
    if c == '"' then return take {state with strMode := some false} "LiteralString" 1
    if c == '[' then return take {state with attr := st.attr+1} "CommentPreproc" 1
    if c == ']' then return take {state with attr := st.attr-1} "CommentPreproc" 1
    return take state "CommentPreproc" (1+count (fun d => !(charIn "[]\"" d)) tail)
  if white c then return take state (if st.sc == .normal then "TextWhitespace" else "Text") (count white s)
  if st.sc != .normal && asciiStart c then
    let n := count ident s
    let w := getS s n
    let k := classify w "Name" rustGroups
    if st.sc == .ty && (k == "NameBuiltin" || k == "KeywordType") then return take state k n
    if st.sc == .functionName then return take norm "NameFunction" n
    if st.sc == .modName then return take norm "NameNamespace" n
    return take norm "NameClass" n
  if st.sc == .ty && c == '&' then return take state "KeywordPseudo" 1
  if starts s "//" then
    let doc := starts s "//!" || (starts s "///" && !starts s "////")
    return take norm (if doc then "LiteralStringDoc" else "CommentSingle") (lineLen s true)
  if starts s "/*" then
    let doc := starts s "/*!" || (starts s "/**" && !starts s "/***")
    return take norm (if doc then "LiteralStringDoc" else "CommentMultiline") (blockLen s)
  if starts s "#[" || starts s "#![" then return take {norm with attr := 1} "CommentPreproc" (if has tail '[' then 2 else 3)
  if st.initial && starts s "#!" then return take norm "CommentPreproc" (lineLen s)
  if c == '$' then return take norm "CommentPreproc" (if has tail '(' then 2 else 1+(if asciiStart (atC tail) then count ident tail else 0))
  if c == ':' || starts s "->" then
    let n := if c != ':' || has tail ':' then 2 else 1
    let enterTy := !(starts s "::" && !white (atC s 2))
    return take {norm with sc := if enterTy then .ty else .normal} "Text" n
  if c == 'r' || starts s "br" then
    let a := if c == 'r' then 1 else 2
    let h := count (· == '#') (s.drop a)
    if atC s (a+h) == '"' then
      let delim := String.ofList ('"' :: List.replicate h '#')
      if let some n := endDelim delim false false (s.drop (a+h+1)) then
        return (norm,prepend "LiteralStringAffix" (getS s a) (part "LiteralString" (s.drop a) (h+1+n)))
  if c == '"' || starts s "b\"" then
    let a := if c == '"' then 0 else 1
    return ({norm with strMode := some false},prepend "LiteralStringAffix" (getS s a) (part "LiteralString" (s.drop a) 1))
  if c == '\'' || starts s "b'" then
    let a := if c == '\'' then 0 else 1
    let r := s.drop (a+1)
    let n := if has r '\\' then escapeLen r else 1
    if n > 0 && atC r n == '\'' then
      return (norm,prepend "LiteralStringAffix" (getS s a) (part "LiteralStringChar" (s.drop a) (2+n)))
    if c == '\'' then
      let i := if asciiStart (atC tail) then count ident tail else 0
      let w := getS tail i
      return take (if st.sc == .ty then state else norm) (if w == "_" || w == "static" then "NameBuiltin" else "NameAttribute") (i+1)
  if c.isDigit then
    let (k,n) := number s
    let r := s.drop n
    if let some suffixStr := findOp r numberSuffixes then
      return (norm,prepend k (getS s n) (part "Keyword" r suffixStr.length))
    return take norm k n
  if starts s "r#" && asciiStart (atC s 2) then return take norm "Name" (2+count ident (s.drop 2))
  if asciiStart c then
    let n := count ident s
    let w := getS s n
    let r := s.drop n
    let k := classify w (if upperName w then "NameConstant" else "Name") rustGroups
    if w == "fn" || w == "mod" || ["type","struct","enum","union"].contains w then
      let sc := if w == "fn" then Scope.functionName else if w == "mod" then .modName else .ty
      return take {norm with sc := sc} k n
    if w == "break" || w == "continue" then
      let m := count white r
      let label := r.drop m
      if has label '\'' && asciiStart (atC label 1) then return (norm,prepend k w (prepend "TextWhitespace" (getS r m) (part "NameLabel" label (1+count ident (label.drop 1)))))
    if ["Name","NameConstant","NameBuiltin"].contains k && has r '!' then
      let after := r.drop 1
      let m := count white after
      let p := after.drop m
      if charIn "([{" (atC p) then
        if has p '(' && formatMacros.contains w then
          let ws := count white (p.drop 1)
          let sr := p.drop (1+ws)
          if has sr '"' then return ({norm with strMode := some true},
            prepend "NameFunctionMagic" (w++"!") (prepend "TextWhitespace" (getS after m) (prepend "Punctuation" "(" (prepend "TextWhitespace" (getS (p.drop 1) ws) (part "LiteralString" sr 1)))))
        return take norm "NameFunctionMagic" (n+1)
    return take norm k n
  if starts s ".." then return take norm "Operator" 2
  if charIn "(){}[],.;" c then return take norm "Punctuation" 1
  if charIn "+-*/=&|!~%^<>?@" c then return take norm "Operator" 1
  if c == '#' then return take norm "Text" 1
  return take norm "Error" 1

def lex (src : String) : List Tok := runSteps step {} src true

end Chrom.ProgRust


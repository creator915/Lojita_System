import Chrom.Types
import Chrom.ProgScan
import Chrom.ProgWords
namespace Chrom.ProgJava

open Chrom.Types Chrom.ProgScan Chrom.ProgWords

def word (c : Char) := ident c || c == '$'

inductive Expect where | none | className | namespaceName | variable
  deriving BEq, Inhabited
structure St where
  expect : Expect := .none
  bol : Bool := true
  typ : Bool := false
  gap : Bool := false
  deriving Inhabited

def step (st : St) (c : Char) (tail : Cs) : St × Frag := Id.run do
  let s := c::tail
  let fresh : St := {bol := false}
  let take := fun (state : St) k n => (state,part k s n)
  if white c then
    let n := count white s
    let k := if st.expect == .className then "Text" else "TextWhitespace"
    return take {st with bol := atC s (n-1) == '\n', gap := true} k n
  if st.expect != .none then
    let pred := if st.expect == .namespaceName then (fun d => word d || charIn ".*" d) else word
    let n := count pred s
    if n == 0 then return take {st with bol := false} "Error" 1
    let fnName := st.expect == .variable && has ((s.drop n).dropWhile white) '('
    let k := if st.expect == .className then "NameClass" else if st.expect == .namespaceName then "NameNamespace"
      else if fnName then "NameFunction" else "Name"
    return take {fresh with typ := st.expect != .namespaceName} k n
  if starts s "//" then
    let n := lineLen s
    if atC s n == '\n' then return take fresh "CommentSingle" n
  if starts s "/*" then
    if let some n := endDelim "*/" false false (s.drop 2) then return take fresh "CommentMultiline" (n+2)
  if c == '"' then return take fresh "LiteralString" (1+(endDelim "\"" true false tail).getD tail.length)
  if c == '\'' then
    let n := if has tail '\\' then (if atC tail 1 == 'u' && exactHex (tail.drop 2) 4 then 6 else 2) else 1
    if atC tail n == '\'' then return take fresh "LiteralStringChar" (2+n)
  if c == '@' && word (atC tail) then return take fresh "NameDecorator" (1+count (fun d => word d || d == '.') tail)
  if c == '.' && word (atC tail) then
    return ({fresh with typ := true},prepend "Punctuation" "." (spanPart "NameAttribute" tail word))
  if word c then
    let n := count word s
    let w := getS s n
    let r := s.drop n
    let ws := count white r
    let nr := r.drop ws
    let k := classify w "Name" javaGroups
    if w == "package" || w == "import" then
      if ws > 0 then
        let staticImport := w == "import" && starts nr "static" && white (atC nr 6)
        return take {fresh with expect := .namespaceName} "KeywordNamespace" (if staticImport then n+ws+6 else n)
      return take fresh (if st.typ && st.gap && has nr '(' then "NameFunction" else "Name") n
    if ["class","interface","record"].contains w then
      return take {fresh with expect := .className} "KeywordDeclaration" n
    if w == "var" && ws > 0 then return take {fresh with expect := .variable} k n
    let k := if w == "var" then "Name" else k
    if st.bol && has r ':' && !starts r "::" then return take fresh "NameLabel" n
    if st.typ && st.gap && has nr '(' && k != "Keyword" && k != "KeywordType" then return take fresh "NameFunction" n
    return take {fresh with typ := k == "Name" || k == "KeywordType" || k == "KeywordDeclaration"} k n
  if charIn "(){};:,." c then return take fresh "Punctuation" 1
  if charIn "+~!%^&*-|/?=[]<>" c then return take {fresh with typ := st.typ && !st.gap && charIn "[]<>" c} "Operator" 1
  return take fresh "Error" 1

def lex (src : String) : List Tok := runSteps step {} src

end Chrom.ProgJava


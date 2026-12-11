import Chrom.Types
import Chrom.ProgScan
import Chrom.ProgWords
namespace Chrom.ProgGo

open Chrom.Types Chrom.ProgScan Chrom.ProgWords

def number (cs : Cs) : String × Nat := Id.run do
  let n := count Char.isDigit cs
  let rest := cs.drop n
  let dot := has rest '.'
  let m := if dot then 1 + count Char.isDigit (rest.drop 1) else 0
  let e := exponent (rest.drop m)
  let i := n+m+e
  if atC cs i == 'i' then return ("LiteralNumber",i+1)
  if dot || e > 0 then return ("LiteralNumberFloat",i)
  if let some res := baseNum cs "xX" "LiteralNumberHex" hex true then return res
  if let some res := baseNum cs "b" "LiteralNumberBin" binary true then return res
  if has cs '0' && octal (atC cs 1) then return ("LiteralNumberOct",count octal cs)
  let m := if has cs '0' && !((atC cs 1).isDigit) then 1 else count (fun c => c.isDigit || c == '_') cs
  return ("LiteralNumberInteger",m)

def opList := ["<<=",">>=","&^=","...",":=","||","++","--","==","!=","<=",">=","<-","<<",">>","&&","&^","+=","-=","*=","/=","%=","&=","|=","+","-","*","/","%","&"]

def step (c : Char) (tail : Cs) : Frag := Id.run do
  let s := c :: tail
  if white c then return spanPart "TextWhitespace" s white
  if starts s "//" && !(s.drop 2).isEmpty then
    let body := s.drop 2
    let n := count white body
    let k := if n > 0 then "CommentSingle" else "CommentPreproc"
    return part k s (2+n+lineLen (body.drop n))
  if starts s "/*" then
    if let some n := endDelim "*/" false false (s.drop 2) then return part "CommentMultiline" s (2+n)
  if c == '"' || c.toNat == 96 then
    if let some n := endDelim (String.singleton c) (c == '"') false tail then return part "LiteralString" s (n+1)
  if c == '\'' then
    let k := if has tail '\\' then escLen tail "abfnrtv\\'\"" else if !has tail '\'' then 1 else 0
    if k > 0 && atC tail k == '\'' then return part "LiteralStringChar" s (2+k)
  if c.isDigit || (c == '.' && (atC tail).isDigit) then
    let (k,n) := number s
    return part k s n
  if ident c then
    let n := count ident s
    let w := getS s n
    let rest := s.drop n
    let k := if has rest '(' then classify w "NameFunction" goCallGroups else
      classify w (if has (rest.dropWhile white) '(' then "NameFunction" else "NameOther") goGroups
    return ⟨[token k w],rest⟩
  if let some op := findOp s opList then return part "Operator" s op.length
  if charIn "|^<>=!~:;.,(){}[]" c then return part "Punctuation" s 1
  return part "Error" s 1

def lex (src : String) : List Tok := runSteps (fun u c tail => (u,step c tail)) () src

end Chrom.ProgGo


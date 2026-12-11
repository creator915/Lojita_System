import Chrom.Types
import Chrom.ProgScan
import Chrom.ProgWords
namespace Chrom.ProgC

open Chrom.Types Chrom.ProgScan Chrom.ProgWords

inductive Mode where | code | stringLit | macroLine | disabled (depth : Nat)
  deriving Inhabited, BEq

structure St where
  mode : Mode := .code
  lineStart : Bool := true
  declStart : Bool := true
  seenWord : Bool := false
  prototype : Bool := false
  bodyDepth : Nat := 0
  deriving Inhabited

def cNumber (cpp : Bool) (s : Cs) : String × Nat := Id.run do
  let ds := if cpp then Char.isDigit else decimal
  let n := count ds s
  let r := s.drop n
  let dot := has r '.'
  let m := if dot then 1+count ds (r.drop 1) else 0
  let e := exponent (r.drop m)
  if e > 0 then return ("LiteralNumberFloat",n+m+e+count (charIn "lL") (r.drop (m+e)))
  let f := charIn "fF" (atC r m)
  if dot || f then return ("LiteralNumberFloat",n+m+(if f then 1 else 0))
  let allow := fun (p : Char → Bool) c => p c || (cpp && c == '\'')
  let num := if has s '0' && (if cpp then charIn "xX" else (· == 'x')) (atC s 1) && hex (atC s 2) then
      ("LiteralNumberHex",2+count (allow hex) (s.drop 2))
    else if cpp && has s '0' && charIn "bB" (atC s 1) && binary (atC s 2) then
      ("LiteralNumberBin",2+count (allow binary) (s.drop 2))
    else if has s '0' && octal (atC s 1) then ("LiteralNumberOct",count (allow octal) s)
    else ("LiteralNumberInteger",count (allow ds) s)
  return (num.1,num.2 + count (charIn "uUlL") (s.drop num.2))

def charLit (s : Cs) : Nat := Id.run do
  let r := s.drop 1
  if !has r '\\' then return if atC r 1 == '\'' && atC r != '\'' then 3 else 0
  let d := atC r 1
  let m := if d == 'x' then 2 + min 2 (count hex (r.drop 2))
    else if octal d then 1+min 3 (count octal (r.drop 1)) else 2
  return if atC r m == '\'' then m+2 else 0

def escapedLine (s : Cs) : Nat :=
  let rec go : Cs → Nat → Nat
    | [], n => n
    | '\\' :: '\n' :: more, n => go more (n+2)
    | '\n' :: _, n => n+1
    | _ :: more, n => go more (n+1)
  go s 0

def specCWord (cpp : Bool) (w : String) : String :=
  let numeric := ["int","uint"].any fun start =>
    ["8","16","32","64"].any fun digits => ["","_least","_fast"].any (fun infixStr => w == start ++ infixStr ++ digits ++ "_t")
  if numeric then "KeywordType" else classify w "Name" (if cpp then cppGroups else cGroups)

def cppProto (r : Cs) : Bool :=
  let body := (r.dropWhile white).drop 1
  match endDelim ")" false false body with
  | none => false
  | some n =>
    !(body.take (n-1)).any (charIn ";{}") &&
      (((body.drop n).dropWhile (fun c => !(charIn ";{}" c))).head?.any (charIn ";{"))

def step (cpp : Bool) (st : St) (c : Char) (tail : Cs) : St × Frag := Id.run do
  let s := c::tail
  let take := fun (state : St) k n => (state,part k s n)
  let normal : St := {st with mode := .code, lineStart := false}
  let nonDecl : St := {normal with declStart := false}
  let atRoot := {normal with declStart := true, seenWord := false, prototype := false}
  let commentLen := fun (_ : Unit) => 2 + (endDelim "*/" false false (s.drop 2)).getD ((s.drop 2).length)
  match st.mode with
  | .stringLit =>
    if c == '"' then return take normal "LiteralString" 1
    if c == '\n' then return take {normal with lineStart := true} "Text" 1
    if starts s "\\\n" then return take st "LiteralString" 2
    if c == '\\' then
      let x := count hex (s.drop 2)
      let n := if has tail 'x' && x ≥ 2 then 2+min 4 x else escLen s "abfnrtv'\"\\"
      if n > 0 then return take st "LiteralStringEscape" n
    return take st "LiteralString" (1+count (fun d => !(charIn "\"\\\n" d)) tail)
  | .macroLine =>
    if c == '\n' then return take {normal with lineStart := true} "CommentPreproc" 1
    if starts s "\\\n" then return take st "CommentPreproc" 2
    if starts s "//" then return take {normal with lineStart := true} "CommentSingle" (escapedLine s)
    if starts s "/*" then return take st "CommentMultiline" (commentLen ())
    return take st "CommentPreproc" (1+count (fun d => !(charIn "/\\\n" d)) tail)
  | .disabled depth =>
    let w := count (charIn " \t") s
    let afterWs := s.drop w
    let r := (afterWs.drop 1).dropWhile (charIn " \t")
    if has afterWs '#' && (starts r "if" || starts r "endif" || starts r "else" || starts r "elif") then
      let inc := starts r "if"
      let next := if inc then Mode.disabled (depth+1) else if depth == 1 then .code
        else .disabled (if starts r "endif" then depth-1 else depth)
      return take {st with mode := next, lineStart := true} "CommentPreproc" (lineLen s true)
    return take st "Comment" (lineLen s true)
  | .code => pure ()
  if white c then
    let n := count white s
    return take {st with lineStart := st.lineStart || (s.take n).contains '\n'} "Text" n
  if starts s "//" then return take {st with lineStart := true} "CommentSingle" (escapedLine s)
  if starts s "/*" then return take st "CommentMultiline" (commentLen ())
  if starts s "\\\n" then return take st "Text" 2
  if st.lineStart && c == '#' then
    let w := count (charIn " \t") tail
    let cmd := tail.drop w
    let ws := count (charIn " \t") (cmd.drop 2)
    if starts cmd "if" && ws > 0 && atC cmd (2+ws) == '0' then
      return take {st with mode := .disabled 1} "CommentPreproc" (4+w+ws)
    let macroSt := {normal with mode := Mode.macroLine}
    if starts s "#include" then
      let after := s.drop 8
      let n := count white after
      let file := after.drop n
      let h := atC file
      let m := if !cpp then lineLen file else if n > 0 && charIn "<\"" h then
          1+(endDelim (if h == '<' then ">" else "\"") false true (file.drop 1)).getD 0
        else 0
      if m > 0 then return (macroSt,prepend "CommentPreproc" "#include" (prepend "Text" (getS after n) (part "CommentPreprocFile" file m)))
    return take macroSt "CommentPreproc" 1
  let aff := if starts s "L\"" || starts s "L'" || (cpp && (starts s "u\"" || starts s "U\"")) then 1
    else if cpp && starts s "u8\"" then 2 else 0
  let lit := s.drop aff
  if has lit '"' then return ({nonDecl with mode := .stringLit}, prepend "LiteralStringAffix" (getS s aff) (part "LiteralString" lit 1))
  if has lit '\'' then
    let n := charLit lit
    if n > 0 then return (nonDecl,prepend "LiteralStringAffix" (getS s aff) (part "LiteralStringChar" lit n))
  let ds := if cpp then Char.isDigit else decimal
  if ds c || (c == '.' && ds (atC tail)) then
    let (k,n) := cNumber cpp s
    return take nonDecl k n
  if asciiStart c then
    let n := count ident s
    let w := getS s n
    let k := specCWord cpp w
    let r := s.drop n
    let ws := count white r
    let nr := r.drop ws
    let wordSt := {normal with seenWord := true}
    if cpp && ["struct","enum","union","class"].contains w && !(w == "enum" && starts nr "class") && asciiStart (atC nr) then
      return (nonDecl,prepend k w (prepend "Text" (getS r ws) (spanPart "NameClass" nr ident)))
    if has nr '(' && (if cpp then st.bodyDepth == 0 && st.declStart && st.seenWord && cppProto nr else k == "Name") then
      return take {nonDecl with prototype := true} "NameFunction" n
    if k == "Name" && has nr ':' && !(starts nr "::") then
      return (nonDecl,prepend "NameLabel" w (prepend "Text" (getS r ws) (part "Punctuation" nr 1)))
    return take wordSt k n
  if charIn ";{}" c then
    let d := if c == '{' && (st.prototype || st.bodyDepth > 0) then st.bodyDepth+1 else if c == '}' then st.bodyDepth-1 else st.bodyDepth
    return take {atRoot with bodyDepth := d} "Punctuation" 1
  if charIn "()[],." c then return take nonDecl "Punctuation" 1
  if charIn "+-*/%&|^~!=<>?:" c then return take (if charIn "*&" c then normal else nonDecl) "Operator" 1
  return take nonDecl "Error" 1

def lex (cpp : Bool) (src : String) : List Tok := runSteps (step cpp) {} src true

inductive MethodPart where
  | idle | sel | resultTy | arg | argTy | argName
  deriving BEq, Inhabited

structure ObjState where
  core : St := {}
  methodPart : MethodPart := .idle
  boxed : List Char := []
  deriving Inhabited

def objWord (w : String) : String :=
  if ["Class","instancetype","id","BOOL","SEL","IMP","IBOutlet","IBAction","unichar"].contains w then "KeywordType"
  else if ["self","super","YES","NO","nil"].contains w then "NameBuiltin"
  else if ["in","out","inout","atomic","assign","retain","strong","copy","weak","readonly","readwrite","nonatomic","getter","setter","typeof","class"].contains w then "Keyword"
  else if w.endsWith "_t" && !(["wchar_t","char16_t","char32_t"].contains w) then "Name"
  else specCWord false w

def objStep (st : ObjState) (c : Char) (tail : Cs) : ObjState × Frag := Id.run do
  let s := c::tail
  let baseStep := fun (_ : Unit) =>
    let (core,f) := step false st.core c tail
    ({st with core},f)
  if st.core.mode != .code then return baseStep ()
  if white c then return baseStep ()
  let core := {st.core with lineStart := false}
  let normal := {st with core}
  let take := fun next k n => ((next : ObjState),part k s n)
  if st.core.lineStart && charIn "+-" c then
    let d := atC (tail.dropWhile white)
    if d == '(' || asciiStart d then return take {normal with methodPart := .sel} "Punctuation" 1
  if st.methodPart != .idle then
    let methodTake := fun mp k n => take {normal with methodPart := mp} k n
    if c == '(' && st.methodPart == .sel then return methodTake .resultTy "Punctuation" 1
    if c == ')' && st.methodPart == .resultTy then return methodTake .sel "Punctuation" 1
    if c == '(' && st.methodPart == .arg then return methodTake .argTy "Punctuation" 1
    if c == ')' && st.methodPart == .argTy then return methodTake .argName "Punctuation" 1
    if asciiStart c then
      let n := count ident s
      if st.methodPart == .sel then
        let label := atC s n == ':'
        return methodTake (if label then .arg else .idle) "NameFunction" (n+(if label then 1 else 0))
      if st.methodPart == .arg || st.methodPart == .argName then return methodTake .sel "NameVariable" n
  if c == '@' then
    let n := count ident tail
    let w := getS tail n
    let r := tail.drop n
    if ["interface","implementation","protocol","class"].contains w then
      let ws := count white r
      let cl := r.drop ws
      let m := count ident cl
      let am := cl.drop m
      let spaces := count (charIn " \t") am
      let spc := am.drop spaces
      let header := fun f => prepend "Keyword" ("@"++w) (prepend "Text" (getS r ws) (prepend "NameClass" (getS cl m) f))
      if has spc ':' then
        let x := 1+spaces+count white (spc.drop 1)
        return (normal,header (prepend "Text" (getS am x) (spanPart "NameClass" (am.drop x) ident)))
      if has spc '(' && ident (atC spc 1) then
        let i := count ident (spc.drop 1)
        if atC spc (1+i) == ')' then return (normal,header (prepend "Text" (getS am spaces) (part "NameLabel" spc (2+i))))
      if w == "class" && has spc ';' then return (normal,header (part "Text" am (1+spaces)))
      return (normal,header ⟨[],am⟩)
    if ["property","end","public","protected","private","required","optional","synthesize","dynamic","selector","encode","defs","synchronized","autoreleasepool","try","catch","finally","throw","package","compatibility_alias"].contains w then return take normal "Keyword" (1+n)
    if has tail '"' then return take {normal with core := {core with mode := .stringLit}} "LiteralString" 2
    if has tail '\'' then
      let i := charLit tail
      if i > 0 then return take normal "LiteralStringChar" (i+1)
    if w == "YES" || w == "NO" then return take normal "LiteralNumber" (1+n)
    if (atC tail).isDigit then
      let (k,m) := cNumber false tail
      return take normal k (m+1)
    if charIn "[({" (atC tail) then
      let cl := if has tail '[' then ']' else if has tail '(' then ')' else '}'
      return take {normal with boxed := cl :: st.boxed} "Literal" 2
    return take normal "Punctuation" 1
  if st.boxed.head? == some c then return take {normal with boxed := st.boxed.drop 1} "Literal" 1
  if asciiStart c && !(starts s "L\"" || starts s "L'") then
    let n := count ident s
    let w := getS s n
    let k := objWord w
    let r := s.drop n
    let nr := r.dropWhile white
    if k == "Name" && has nr '(' && st.core.bodyDepth == 0 && st.core.declStart && st.core.seenWord && cppProto nr then
      return take {normal with core := {core with prototype := true, declStart := false}} "NameFunction" n
    if k == "Name" && has nr ':' && !starts nr "::" then return baseStep ()
    return take {normal with core := {core with seenWord := true}} k n
  if starts s "//" && !(s.contains '\n') then return take normal "Operator" 1
  let (next,f) := baseStep ()
  return ({next with methodPart := if c == ';' || c == '{' then .idle else st.methodPart},f)

def lexObj (src : String) : List Tok := runSteps objStep {} src

end Chrom.ProgC


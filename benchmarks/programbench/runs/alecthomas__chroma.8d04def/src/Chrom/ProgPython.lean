import Chrom.Types
import Chrom.ProgScan
import Chrom.ProgWords
namespace Chrom.ProgPython

open Chrom.Types Chrom.ProgScan Chrom.ProgWords

structure Lit where
  quote : Char
  triple : Bool
  rawStr : Bool
  formatted : Bool
  deriving Inhabited

def Lit.delim (l : Lit) : String := String.ofList (List.replicate (if l.triple then 3 else 1) l.quote)
def Lit.kind (l : Lit) : String := if l.quote == '"' then "LiteralStringDouble" else "LiteralStringSingle"
inductive Mode where
  | stringLit (l : Lit)
  | expr (depth : Nat)
  | importTail
  deriving Inhabited
structure St where
  modes : List Mode := []
  afterDot : Bool := false
  initial : Bool := true
  deriving Inhabited

def wordKind (old : Bool) (w : String) : String :=
  classify w "Name" (if old then python2Groups else pythonGroups)

def number (old : Bool) (s : Cs) : String × Nat := Id.run do
  if has s '0' then
    let b := atC s 1
    let (k,p) : String × (Char → Bool) := if charIn "bB" b then ("LiteralNumberBin",binary)
      else if charIn "xX" b then ("LiteralNumberHex",hex)
      else if !old && charIn "oO" b then ("LiteralNumberOct",octal) else ("",fun _ => false)
    let n := if old then count p (s.drop 2) else digitsSep p (s.drop 2)
    if n > 0 then return (k,n+2)
  let ds := if old then count decimal else digitsSep decimal
  let n := ds s
  let rest := s.drop n
  let dot := has rest '.'
  let m := if dot then 1 + (if decimal (atC rest 1) then ds (rest.drop 1) else 0) else 0
  let e := exponent (rest.drop m) "eE" (!old)
  let i := n+m+e
  if dot || e > 0 then
    let j := if atC s i == 'j' && (old || !dot) then 1 else 0
    return ("LiteralNumberFloat",i+j)
  if old && has s '0' && octal (atC s 1) then return ("LiteralNumberOct",count octal s)
  if old && has rest 'L' then return ("LiteralNumberIntegerLong",n+1)
  return ("LiteralNumberInteger",n + (if old && has rest 'j' then 1 else 0))

def percentLen (s : Cs) : Nat := Id.run do
  let body := s.drop 1
  let m := if has body '(' then ((endDelim ")" false true (body.drop 1)).map (·+1)).getD 0 else 0
  let rest := body.drop m
  let n := count (charIn "#0- +") rest
  let r := rest.drop n
  let w := if has r '*' then 1 else count decimal r
  let r := r.drop w
  let prec := if has r '.' then 1 + (if atC r 1 == '*' then 1 else count decimal (r.drop 1)) else 0
  let sz := if charIn "hlL" (atC r prec) then 1 else 0
  if charIn "diouxXeEfFgGcrsa%" (atC r (prec+sz)) then return 2+m+n+w+prec+sz
  return 0

def fieldTrailers : Nat → Cs → Nat
  | 0, _ => 0
  | fuel+1, s =>
    if has s '.' && ident (atC s 1) then
      let n := 1+count ident (s.drop 1)
      n + fieldTrailers fuel (s.drop n)
    else if has s '[' then
      let n := 1+count (fun c => c != ']' && c != '}' && c != '\n') (s.drop 1)
      if atC s n == ']' then n+1+fieldTrailers fuel (s.drop (n+1)) else 0
    else 0

def braceLen (s : Cs) : Nat := Id.run do
  let n := 1+count ident (s.drop 1)
  let t := fieldTrailers (count (fun c => c != '}' && c != '\n') (s.drop n)) (s.drop n)
  let rest := s.drop (n+t)
  let cv := if has rest '!' && charIn "rsa" (atC rest 1) then 2 else 0
  let fmt := if atC rest cv == ':' then 1 + count (fun c => !(charIn "{}'\"\n" c)) (rest.drop (cv+1)) else 0
  return if atC rest (cv+fmt) == '}' then n+t+cv+fmt+1 else 0

def stringStep (old : Bool) (l : Lit) (stack : List Mode) (c : Char) (tail : Cs) : St × Frag := Id.run do
  let s := c :: tail
  let advance := fun modes k n => ((⟨modes, false, false⟩ : St), part k s n)
  let stay := advance (.stringLit l :: stack)
  if starts s l.delim then return advance stack l.kind l.delim.length
  if !l.triple && c == '\n' then return advance [] "Text" 1
  if c == '\\' then
    let n := if l.rawStr then
        (if atC tail == l.quote || atC tail == '\\' || atC tail == '\n' then 2 else 0)
      else if starts tail "N{" then ((endDelim "}" false true (tail.drop 2)).map (·+3)).getD 0
      else escLen s "abfnrtv\\'\"\n"
    if n > 0 then return stay "LiteralStringEscape" n
  if l.formatted then
    if starts s "{{" || starts s "}}" then return stay "LiteralStringEscape" 2
    if c == '{' then return advance (.expr 0 :: .stringLit l :: stack) "LiteralStringInterpol" 1
    if c == '}' then return stay "LiteralStringInterpol" 1
  else
    if !old && (starts s "{{" || starts s "}}") then return stay l.kind 2
    let n := if c == '%' then percentLen s else if !old && c == '{' then braceLen s else 0
    if n > 0 then return stay "LiteralStringInterpol" n
  let n := count (fun d => d != l.quote && !(charIn "\\{}%\n" d)) tail
  return stay l.kind (1+n)

def strOpen (old : Bool) (s : Cs) : Option (Lit × Nat) := Id.run do
  let a := count Char.isAlpha (s.take 3)
  let pre := (getS s a).toLower
  let q := atC s a
  if !(charIn "\"'" q) then return none
  let ok := if old then ["","r","u","ur","b","br","rb"].contains pre
    else ["","r","b","u","f","br","rb","fr","rf"].contains pre
  if !ok then return none
  return some (⟨q, atC s (a+1) == q && atC s (a+2) == q, pre.contains 'r', pre.contains 'f'⟩,a)

def decoratorLen (s : Cs) : Nat := Id.run do
  if !idStart (atC s 1) then return 0
  let rec more : Nat → Cs → Nat
    | 0, _ => 0
    | fuel+1, cs =>
      let w := count white cs
      if atC cs w == '.' then
        let n := w+1+count white (cs.drop (w+1))
        let i := count ident (cs.drop n)
        if i > 0 then n+i+more fuel (cs.drop (n+i)) else 0
      else 0
  let n := 1+count ident (s.drop 1)
  return n+more (s.length-n) (s.drop n)

def rootStep (old : Bool) (st : St) (c : Char) (tail : Cs) : St × Frag := Id.run do
  let s := c::tail
  let state : St := ⟨st.modes,false,false⟩
  let take := fun k n => (state,part k s n)
  if white c then return (state,spanPart "Text" s white)
  if c == '#' then return take (if st.initial && has tail '!' then "CommentHashbang" else "CommentSingle") (lineLen s)
  if let some (l,n) := strOpen old s then
    let f := part l.kind (s.drop n) l.delim.length
    return ({state with modes := .stringLit l :: st.modes}, prepend "LiteralStringAffix" (getS s n) f)
  if decimal c || (!old && c == '.' && decimal (atC tail)) then
    let (k,n) := number old s
    return take k n
  if (if old then asciiStart c else idStart c) then
    let n := count ident s
    let w := getS s n
    let rest := s.drop n
    let ws := count white rest
    let remn := rest.drop ws
    let combined := fun k k2 n2 => prepend k w (prepend "Text" (getS rest ws) (part k2 remn n2))
    if w == "def" || w == "class" then
      if ws == 0 then return take "Name" n
      let m := if (if old then asciiStart else idStart) (atC remn) then count ident remn else 0
      let kind := if w == "class" then "NameClass" else if wordKind old (getS remn m) == "NameFunctionMagic" then "NameFunctionMagic" else "NameFunction"
      return (state,combined "Keyword" kind m)
    if w == "yield" && starts rest " from" && !ident (atC rest 5) then return take "Keyword" (n+5)
    if w == "import" || w == "from" then
      if ws == 0 then return take "Name" n
      let m := count (fun d => ident d || d == '.') remn
      let f := combined "KeywordNamespace" "NameNamespace" m
      if w == "import" then return ({state with modes := .importTail :: st.modes},f)
      let after := remn.drop m
      let ws2 := count white after
      let rm := after.drop ws2
      if starts rm "import" && !ident (atC rm 6) then
        return (state,⟨f.ts ++ [token "Text" (getS after ws2),token "KeywordNamespace" "import"],rm.drop 6⟩)
      return (state,f)
    let k := wordKind old w
    return take (if st.afterDot && ["NameBuiltin","NameBuiltinPseudo","NameException"].contains k then "Name" else k) n
  if c == '@' then
    let n := decoratorLen s
    if n > 0 then return take "NameDecorator" n
  if old && c.toNat == 96 then
    if let some n := endDelim (String.singleton c) false true tail then return take "LiteralStringBacktick" (1+n)
  if starts s "!=" || (!old && starts s ":=") then return take "Operator" 2
  if charIn "()[]{}:,;" c then return take "Punctuation" 1
  if c == '\\' then return take "Text" 1
  if charIn "+-*%=|~&<>^/." c || (!old && c == '@') then return ({state with afterDot := c == '.'},part "Operator" s 1)
  return take "Error" 1

def step (old : Bool) (st : St) (c : Char) (tail : Cs) : St × Frag := Id.run do
  let s := c::tail
  match st.modes with
  | .stringLit l :: modes => return stringStep old l modes c tail
  | .expr depth :: modes =>
    let paired := fun ms k n => ((⟨ms,false,false⟩ : St),part k s n)
    if depth == 0 then
      let e := if c == '=' then 1 + count white tail else 0
      let f := if atC s e == '!' && charIn "sra" (atC s (e+1)) then 2 else 0
      if charIn ":}" (atC s (e+f)) then return paired modes "LiteralStringInterpol" (e+f+1)
    if charIn "([{" c then return paired (.expr (depth+1) :: modes) "Punctuation" 1
    if depth > 0 && charIn ")]}" c then return paired (.expr (depth-1) :: modes) "Punctuation" 1
    return rootStep old st c tail
  | .importTail :: modes =>
    let ws := count white s
    let r := s.drop ws
    let m := if has r ',' then 1 else if ws > 0 && starts r "as" && white (atC r 2) then 2 else 0
    if m > 0 then
      let endOp := r.drop m
      let ws2 := count white endOp
      let ns := endOp.drop ws2
      let f := spanPart "NameNamespace" ns (fun d => ident d || d == '.')
      let k := if m == 1 then "Operator" else if old then "KeywordNamespace" else "Keyword"
      return (st,prepend "Text" (getS s ws) (prepend k (getS r m) (prepend "Text" (getS endOp ws2) f)))
    return rootStep old {st with modes := modes} c tail
  | [] => return rootStep old st c tail

def lex (old : Bool) (src : String) : List Tok := runSteps (step old) {} src

end Chrom.ProgPython


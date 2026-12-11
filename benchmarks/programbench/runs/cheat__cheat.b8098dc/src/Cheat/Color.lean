import Cheat.Types
import Cheat.ColorStyle
import Cheat.ColorLex
namespace Cheat.Color
open Cheat.Types (Config)
open Cheat.ColorStyle Cheat.ColorLex

private def hexDigit (c : Char) := c.isDigit || among c "abcdefABCDEF"

private def number (a : Source) (i : Nat) (js := false) (under := true) : Kind × Nat := Id.run do
  if ch a i == '0' then
    let c := (ch a (i+1)).toLower
    let ok := fun d : Char =>
      if c == 'x' then hexDigit d else if c == 'o' then among d "01234567" else among d "01"
    if among c "xob" && ok (ch a (i+2)) then
      let k := if c == 'x' then Kind.hexLit else if c == 'o' then .octLit else .binLit
      return (k, skip a (i+2) (fun d => ok d || (under && d == '_')))
  let dec := fun c : Char => c.isDigit || (under && c == '_')
  let j := skip a i dec
  let dot := ch a j == '.'
  let j := if dot then skip a (j+1) dec else j
  if (!js || !dot) && among (ch a j) "Ee" then
    let t := j+1+(if among (ch a (j+1)) "-+" then 1 else 0)
    if (ch a t).isDigit then return (.floatLit,skip a t dec)
  return (if dot then .floatLit else .intLit,j)

private inductive PyMode
  | quote (delim : Char) (triple raw fmt : Bool)
  | expr (depth : Nat)
  | specifier
  deriving Inhabited

private inductive Expect
  | ordinary | funName | className | fromPkg | modules
  deriving BEq, Inhabited

private structure PyState where
  modes : List PyMode := []
  expect : Expect := .ordinary
  flags : String := ""
  deriving Inhabited

private def pyKind (w : String) (afterDot : Bool) : Kind := Id.run do
  if inWords w "and in is not or" then return .wordOp
  if inWords w "True False None" then return .constant
  if inWords w "as assert async await break case class continue def del elif else except finally for global if lambda match nonlocal pass raise return try while with yield" then return .kw
  if afterDot then return .name
  if inWords w "self cls Ellipsis NotImplemented" then return .pseudo
  if inWords w "__init__ __call__ __del__ __enter__ __exit__ __eq__ __getattr__ __getitem__ __hash__ __iter__ __len__ __new__ __next__ __repr__ __setattr__ __setitem__ __str__" then return .fn
  if inWords w "ArithmeticError AssertionError AttributeError BaseException BlockingIOError BrokenPipeError BufferError ChildProcessError ConnectionError ConnectionRefusedError DeprecationWarning EOFError EnvironmentError Exception FileExistsError FileNotFoundError FloatingPointError GeneratorExit IOError ImportError ImportWarning IndentationError IndexError InterruptedError IsADirectoryError KeyError KeyboardInterrupt LookupError MemoryError ModuleNotFoundError NameError NotADirectoryError NotImplementedError OSError OverflowError PermissionError ReferenceError RuntimeError RuntimeWarning StopAsyncIteration StopIteration SyntaxError SystemError SystemExit TimeoutError TypeError UnboundLocalError UnicodeDecodeError UnicodeEncodeError UnicodeError ValueError Warning ZeroDivisionError" then return .exceptName
  if inWords w "__name__ __class__ __dict__ __doc__ __file__ __module__ __slots__" then return .variable
  if inWords w "__import__ abs all any ascii bin bool breakpoint bytearray bytes callable chr classmethod compile complex delattr dict dir divmod enumerate eval exec filter float format frozenset getattr globals hasattr hash help hex id input int isinstance issubclass iter len list locals map max memoryview min next object oct open ord pow print property range repr reversed round set setattr slice sorted staticmethod str sum super tuple type vars zip" then return .builtin
  return .name

private def percentEnd (a : Source) (i : Nat) : Option Nat := Id.run do
  let mut j := i+1
  if ch a j == '(' then
    let some k := close a (j+1) ")" false true | return none
    j := k
  j := skip a j (fun c => c.isDigit || among c "#0-+ *.hlL")
  if among (ch a j) "diouxXeEfFgGcrsa%" then return some (j+1)
  return none

private def interpEnd (a : Source) (i : Nat) : Option Nat := Id.run do
  let j := skip a (i+1) (fun c => word c || among c ".[]!:<>#-+ ,=^")
  if ch a j == '}' then return some (j+1)
  return none

private def pyString (a : Source) (i : Nat) (s : PyState)
    (q : Char) (tri raw fmt : Bool) (rest : List PyMode) : Kind × Nat × PyState := Id.run do
  let c := ch a i
  let k : Kind := if q == '\'' then .pySgl else .pyDbl
  let finish := fun j => (k,j,{s with modes := rest})
  if c == q && (!tri || (ch a (i+1) == q && ch a (i+2) == q)) then
    return finish (i+(if tri then 3 else 1))
  if c == '\\' then
    let d := ch a (i+1)
    if among d "\\'\"\n" || (!raw && among d "abfnrtv") then return (.escape,i+2,s)
    if !raw && among d "xuU" then
      let len := if d == 'x' then 2 else if d == 'u' then 4 else 8
      if skip a (i+2) hexDigit >= i+2+len then return (.escape,i+2+len,s)
    if !raw && among d "01234567" then return (.escape,min (i+4) (skip a (i+1) (among · "01234567")),s)
    return (k,i+1,s)
  if fmt && (atStr a i "{{" || atStr a i "}}") then return (.escape,i+2,s)
  if c == '{' then
    if fmt then return (.interp,i+1,{s with modes := .expr 0 :: s.modes})
    if let some j := interpEnd a i then return (.interp,j,s)
  if c == '%' && !fmt then
    if let some j := percentEnd a i then return (.interp,j,s)
  return (k,skip a (i+1) (fun d => d != q && !among d "\\{}%"),s)

private def pyStep (a : Source) (i : Nat) (s : PyState) : Kind × Nat × PyState := Id.run do
  let c := ch a i
  let cleared := {s with expect := .ordinary, flags := ""}
  if let .quote q tri raw fmt :: rest := s.modes then return pyString a i s q tri raw fmt rest
  if let .specifier :: rest := s.modes then
    if c == '}' then return (.interp,i+1,{s with modes := rest})
    let k : Kind := match rest with | .quote '\'' .. :: _ => .pySgl | _ => .pyDbl
    return (k,skip a i (· != '}'),s)
  if let .expr depth :: rest := s.modes then
    if depth == 0 then
      if c == '}' then return (.interp,i+1,{s with modes := rest})
      let j := if c == '!' && among (ch a (i+1)) "ars" then i+2 else i
      if ch a j == ':' then return (.interp,j+1,{s with modes := .specifier :: rest})
      if j != i then return (.interp,j,s)
    if among c "([{)]}" then
      let d := if among c "([{" then depth+1 else depth-1
      return (.punc,i+1,{s with modes := .expr d :: rest})
  if space c then
    let j := skip a i space
    return (.text,j,if (part a i j).contains '\n' && (s.expect == .modules || s.expect == .fromPkg) then cleared else s)
  if c == '#' then return (.lineComment,eol a i,cleared)
  if atStr a i "\\\n" then return (.text,i+2,s)
  if among c "'\"" then
    let tri := ch a (i+1) == c && ch a (i+2) == c
    let k : Kind := if c == '\'' then .pySgl else .pyDbl
    let mode := PyMode.quote c tri (s.flags.contains 'r') (s.flags.contains 'f')
    return (k,i+(if tri then 3 else 1),{cleared with modes := mode :: s.modes})
  if (s.expect == .modules || s.expect == .fromPkg) && (ident c || c == '.') then
    let j := skip a i (fun d => word d || d == '.')
    let w := part a i j
    if s.expect == .fromPkg && w == "import" then return (.kns,j,cleared)
    if w == "as" then return (.kw,j,s)
    return (.nsName,j,s)
  if s.expect == .modules && c == ',' then return (.op,i+1,s)
  if ident c then
    let j := skip a i word
    let w := part a i j
    if s.expect == .funName then return (.fn,j,cleared)
    if s.expect == .className then return (.cls,j,cleared)
    if among (ch a j) "'\"" && inWords w.toLower "r u f fr rf b br rb" then
      return (.affix,j,{cleared with flags := w.toLower})
    if space (ch a j) then
      if w == "import" then return (.kns,j,{s with expect := .modules})
      if w == "from" then return (.kns,j,{s with expect := .fromPkg})
      if w == "def" then return (.kw,j,{s with expect := .funName})
      if w == "class" then return (.kw,j,{s with expect := .className})
    return (pyKind w (i > 0 && ch a (i-1) == '.'),j,cleared)
  if c.isDigit || (c == '.' && (ch a (i+1)).isDigit) then
    let (k,j) := number a i
    return (k,j,cleared)
  if c == '@' && ident (ch a (i+1)) then return (.deco,skip a (i+1) (fun d => word d || d == '.'),cleared)
  if atStr a i ":=" then return (.op,i+2,cleared)
  if among c "()[]{},:;" then return (.punc,i+1,cleared)
  if among c "+-*/%~^|&=.<>@!" then return (.op,i+1,cleared)
  return (.errorTok,i+1,cleared)

private def jsKind (w : String) (ts : Bool) : Kind := Id.run do
  if inWords w "function var let with" then return .decl
  if inWords w "false null true undefined Infinity NaN" then return .constant
  if inWords w "break case catch continue default delete do else finally for if in instanceof new of return switch this throw try typeof void while yield" then return .kw
  if ts && inWords w "await keyof" then return .kw
  if inWords w "abstract async boolean class const debugger enum export extends goto implements import interface package private protected public static super" then return .reserved
  if ts then
    if inWords w "as constructor declare from get global readonly require set type" then return .reserved
    if inWords w "any number string unknown never" then return .typeWord
  else
    if inWords w "await byte char double final float int long native short synchronized throws transient volatile" then return .reserved
    if inWords w "Promise Proxy" then return .builtin
  if inWords w "eval Array Boolean Date Error Function Math Number Object RegExp String document window parseFloat parseInt isNaN isFinite decodeURI encodeURI decodeURIComponent encodeURIComponent" then return .builtin
  return .other

private inductive JsFrame | templateStr | field (depth : Nat)
private structure JsState where
  stack : List JsFrame := []
  canRegex : Bool := true
  annot : Nat := 0

private def regexAux (a : Source) : Nat → Nat → Bool → Option Nat
  | 0, _, _ => none
  | n+1, i, group =>
    if i >= a.size || ch a i == '\n' then none else
    match ch a i with
    | '\\' => regexAux a n (i+2) group
    | '[' => regexAux a n (i+1) true
    | ']' => regexAux a n (i+1) false
    | '/' => if group then regexAux a n (i+1) group else some (skip a (i+1) (among · "gimsuy"))
    | _ => regexAux a n (i+1) group

private def jsStep (ts : Bool) (a : Source) (i : Nat) (s : JsState) : Kind × Nat × JsState := Id.run do
  let c := ch a i
  let allow := { s with canRegex := true, annot := 0 }
  let deny := { s with canRegex := false, annot := 0 }
  if let .templateStr::rest := s.stack then
    if c == '\x60' then return (.jsBq,i+1,{deny with stack := rest})
    if atStr a i "${" then return (.interp,i+2,{allow with stack := .field 0 :: s.stack})
    if c == '\\' then return (.jsBq,i+2,s)
    return (.jsBq,skip a (i+1) (fun d => !among d "\\$\x60"),s)
  if let .field d :: rest := s.stack then
    if c == '}' then
      if d == 0 then return (.interp,i+1,{deny with stack := rest})
      return (.punc,i+1,{deny with stack := .field (d-1)::rest})
    if c == '{' then return (.punc,i+1,{allow with stack := .field (d+1)::rest})
  if ts && s.annot == 1 then
    let j := skip a i horizontal
    if ch a j == ':' then return (.text,skip a (j+1) horizontal,{s with annot := 2})
  if ts && s.annot == 2 && word c then return (.typeWord,skip a i word,deny)
  if i == 0 && atStr a i "#!" then return (.jsShebang,afterLine a i,s)
  if atStr a i "//" then return (.jsComment,afterLine a i,s)
  if atStr a i "/*" then
    if let some j := close a (i+2) "*/" then return (.blockComment,j,s)
  if space c then return (.text,skip a i space,{s with annot := 0})
  if c == '\x60' then return (.jsBq,i+1,{deny with stack := .templateStr :: s.stack})
  if among c "'\"" then
    if let some j := close a (i+1) (String.singleton c) true then
      return (if c == '\'' then .single else .doubleQ,j,deny)
    return (.errorTok,i+1,deny)
  if ident c || c == '$' then
    let j := skip a (i+1) (fun d => word d || d == '$')
    let k := jsKind (part a i j) ts
    let isOther := kindIndex k == kindIndex .other
    return (k,j,{s with canRegex := !isOther && kindIndex k != kindIndex .constant && kindIndex k != kindIndex .builtin,
                        annot := if isOther && ts then 1 else 0})
  if c.isDigit then
    let (k,j) := number a i true
    return (k,j,deny)
  if atStr a i "=>" then return (.punc,i+2,deny)
  if among c ".,;()[]{}" then return (.punc,i+1,if among c ",;([{" then allow else deny)
  if c == '/' && s.canRegex then
    if let some j := regexAux a (a.size-i) (i+1) false then return (.regexp,j,deny)
  if among c "~^%&!|?=<>+-*:/" then return (.op,i+1,allow)
  return (.errorTok,i+1,deny)

private def jsColor (pal : Array String) (ts : Bool) (body : String) : String := Id.run do
  let a := body.toList.toArray
  let mut out := ""
  for s in scan (jsStep ts) {} a do
    let idK := kindIndex s.kind
    let addNL := s.hi == a.size && !body.endsWith "\n" &&
      (idK == kindIndex .text || idK == kindIndex .jsComment || idK == kindIndex .jsShebang)
    out := out ++ paint pal s.kind (part a s.lo s.hi ++ (if addNL then "\n" else ""))
  return out

private def jsonStep (a : Source) (i : Nat) (_ : Unit) : Kind × Nat × Unit := Id.run do
  let c := ch a i
  if space c then return (.text,skip a i space,())
  if c == '"' then
    if let some j := close a (i+1) "\"" true then
      return (if ch a (skip a j space) == ':' then .tag else .strVal,j,())
  if c.isDigit || (c == '-' && (ch a (i+1)).isDigit) then
    let (k,j) := number a (i+(if c == '-' then 1 else 0)) false false
    return (k,j,())
  if atStr a i "//" && eol a i < a.size then return (.jsComment,afterLine a i,())
  if atStr a i "/*" then
    if let some j := close a (i+2) "*/" then return (.blockComment,j,())
  if among c "[]{},:" then return (.punc,i+1,())
  if ident c then
    let j := skip a i word
    return (if inWords (part a i j) "true false null" then .constant else .errorTok,j,())
  return (.errorTok,i+1,())

-- Locate the last key separator and the first whitespace-separated comment
-- on the current line. Bare YAML scalars retain their interior spaces.
private def yamlEnds (a : Source) (i : Nat) : Nat × Option Nat := Id.run do
  let endL := eol a i
  let mut key : Option Nat := none
  let mut last := i
  for n in [i:endL] do
    let c := ch a n
    if c == '#' && n > i && horizontal (ch a (n-1)) then return (last,key)
    if c == ':' && (n+1 == a.size || space (ch a (n+1))) then key := some n
    if !horizontal c then last := n+1
  return (endL,key)

private def yamlStep (a : Source) (i : Nat) (blockEnd : Nat) : Kind × Nat × Nat := Id.run do
  if blockEnd > i then return (.strVal,blockEnd,0)
  let c := ch a i
  if space c then return (.white,skip a i space,0)
  if c == '#' then return (.lineComment,eol a i,0)
  if c == '-' && (ch a (i+1) == ' ' || atStr a i "---") then
    return (.punc,if atStr a i "---" then i+3 else i+2,0)
  if among c "[]{}:," then return (.punc,i+1,0)
  let (j,key) := yamlEnds a i
  if let some t := key then
    if c == '"' then
      if atStr a t ": " then return (.tag,t+2,0)
    else return (.tag,t,0)
  if among c "'\"" then
    if let some j := close a (i+1) (String.singleton c) (c == '"') then
      return (if c == '\'' then .yamlSgl else .yamlDbl,j,0)
  if (c == '|' || c == '>') && ch a (i+1) == '\n' && horizontal (ch a (i+2)) then
    let mut endL := eol a (i+2)
    for _ in [i:a.size] do
      if endL >= a.size || !horizontal (ch a (endL+1)) then break
      endL := eol a (endL+1)
    return (.punc,i+1,endL)
  if c == '&' || c == '*' then return (.shebang,skip a (i+1) (fun d => !space d),0)
  let t := skip a i word
  if inWords (part a i t).toLower "true false yes no null on off" then return (.constant,t,0)
  if c == '-' then return (.text,i+1,0)
  if c.isDigit then
    let (k,n) := number a i
    if n == a.size || space (ch a n) || among (ch a n) ",]}" then return (k,n,0)
  return (.literal,j,0)

private def goStep (a : Source) (i : Nat) (_ : Unit) : Kind × Nat × Unit := Id.run do
  let c := ch a i
  if space c then return (.white,skip a i space,())
  if atStr a i "//" then return (.lineComment,eol a i,())
  if atStr a i "/*" then
    if let some j := close a (i+2) "*/" then return (.blockComment,j,())
  if among c "'\"\x60" then
    if let some j := close a (i+1) (String.singleton c) (c != '\x60') then
      return (if c == '\'' then .rune else if c == '\x60' then .backtick else .doubleQ,j,())
  if ident c then
    let j := skip a i word
    let w := part a i j
    let k : Kind :=
      if inWords w "package import" then .kns
      else if inWords w "var func const struct type" then .decl
      else if inWords w "break case chan continue default defer else fallthrough for go goto if interface map range return select switch" then .kw
      else if inWords w "false true nil iota" then .constant
      else if inWords w "any bool byte complex64 complex128 error float32 float64 int int8 int16 int32 int64 rune string uint uint8 uint16 uint32 uint64 uintptr" then .typeWord
      else if ch a j == '(' then
        if inWords w "append cap close complex copy delete imag len make new panic print println real recover" then .builtin else .fn
      else .other
    return (k,j,())
  if c.isDigit || (c == '.' && (ch a (i+1)).isDigit) then
    let (k,j) := number a i
    return (k,j,())
  if ["==","!=",":=","<=",">=","+=","-=","*=","/=","%=","<<",">>","&^","<-"].any (atStr a i ·) then return (.op,i+2,())
  if among c "+-*/%&|^<>" then return (.op,i+1,())
  if among c "=!:.,;()[]{}" then return (.punc,i+1,())
  return (.errorTok,i+1,())

private def sqlStep (a : Source) (i : Nat) (_ : Unit) : Kind × Nat × Unit := Id.run do
  let c := ch a i
  if space c then return (.white,skip a i space,())
  if atStr a i "--" then return (.lineComment,afterLine a i,())
  if atStr a i "/*" then
    if let some j := close a (i+2) "*/" then return (.blockComment,j,())
  if among c "'\"" then
    if let some j := close a (i+1) (String.singleton c) true then return (if c == '\'' then .single else .nsName,j,())
  if ident c then
    let j := skip a i word
    let w := (part a i j).toLower
    let k := if inWords w "abort absolute access add after all alter analyze and any as asc at authorization before begin between both by cascade case cast check close collate column commit connect constraint constraints convert count create cross current current_date current_time current_timestamp cursor database day declare default delete desc describe distinct drop else end escape except execute exists explain extract false fetch first for foreign from full function grant group having if ignore in index inner insert intersect into is join key last left like limit lock match max min natural nchar not null of offset on only open or order outer precision primary procedure references rename replace restrict revoke right rollback row rows schema select session set show some sum system table temporary then timestamp to transaction trigger true truncate union unique update upper user using values view when where with work year" then Kind.kw
             else if inWords w "array bigint binary bit blob boolean char character date decimal float int integer interval numeric real serial smallint text varchar" then .builtin else .name
    return (k,j,())
  if c.isDigit then return (.intLit,skip a i Char.isDigit,())
  if among c "+-*/%=<>|&^~" then return (.op,i+1,())
  if among c ",.;:()[]" then return (.punc,i+1,())
  return (.errorTok,i+1,())

private inductive MarkState
  | chars | tagName (closing : Bool) | attrs (script value : Bool) | script (s : JsState)

private def markName (c : Char) := word c || among c ":.-"
private def markStep (xml : Bool) (a : Source) (i : Nat) (s : MarkState) : Kind × Nat × MarkState := Id.run do
  let c := ch a i
  let punct : Kind := if xml then .tag else .punc
  match s with
  | .script jst =>
    if atStr a i "</script" then return (punct,i+2,.tagName true)
    let (k,j,t) := jsStep false a i jst
    return (k,j,.script t)
  | .chars =>
    if atStr a i "<!--" then return (.blockComment,(close a (i+4) "-->").getD a.size,.chars)
    if atStr a i "<!" || atStr a i "<?" then return (.shebang,(close a (i+2) ">").getD a.size,.chars)
    if c == '<' && (ident (ch a (i+1)) || ch a (i+1) == '/') then
      let closing := ch a (i+1) == '/'
      return (punct,i+(if closing then 2 else 1),.tagName closing)
    if c == '&' then
      let j := skip a (i+1) (fun d => word d || d == '#')
      if ch a j == ';' then return (.entity,j+1,.chars)
    return (.text,skip a (i+1) (fun d => !among d "<&"),.chars)
  | .tagName closing =>
    let j := skip a i markName
    return (.tag,j,.attrs (!xml && !closing && (part a i j).toLower == "script") false)
  | .attrs script value =>
    if c == '>' then return (punct,i+1,if script then .script {} else .chars)
    if atStr a i "/>" then return (punct,i+2,.chars)
    if space c then return (.text,skip a i space,s)
    if value then
      if among c "'\"" then
        let j := (close a (i+1) (String.singleton c)).getD a.size
        return (.strVal,j,.attrs script false)
      return (.strVal,skip a i (fun d => !space d && d != '>'),.attrs script false)
    if c == '=' then return (if xml then .attr else .op,i+1,.attrs script true)
    let j := skip a i markName
    let t := skip a j space
    return (.attr,if ch a t == '=' then t else j,.attrs script false)

private def tomlStep (a : Source) (i : Nat) (_ : Unit) : Kind × Nat × Unit := Id.run do
  let c := ch a i
  if space c then return (.text,skip a i space,())
  if c == '#' then return (.lineComment,eol a i,())
  if among c "'\"" then
    let n := if ch a (i+1) == c && ch a (i+2) == c then 3 else 1
    let j := (close a (i+n) (part a i (i+n)) (c == '"')).getD a.size
    return (if c == '\'' then .single else .doubleQ,j,())
  if c.isDigit || (among c "+-" && (ch a (i+1)).isDigit) then
    let (k,j) := number a (i+(if c.isDigit then 0 else 1))
    return (k,j,())
  if markName c && c != '.' && c != ':' then
    let j := skip a i (fun d => word d || d == '-')
    if inWords (part a i j) "false true" then return (.constant,j,())
    return (.other,j,())
  return (.punc,i+1,())

private def iniStep (a : Source) (i : Nat) (value : Bool) : Kind × Nat × Bool := Id.run do
  let c := ch a i
  if space c then
    let j := skip a i space
    return (.text,j,value && !(part a i j).contains '\n')
  if value then return (.strVal,eol a i,false)
  if among c "#;" then return (.commentGeneric,eol a i,false)
  if c == '[' then
    if let some j := close a (i+1) "]" false true then return (.kw,j,false)
  if c == '=' then return (.op,i+1,true)
  let j := skip a (i+1) (fun d => d != '\n' && d != '=')
  return (.attr,i+(part a i j).trimAsciiEnd.toString.length,false)

private inductive CMode | normal (afterType : Bool := false) | str | header | endHeader
private def cStep (cpp : Bool) (a : Source) (i : Nat) (s : CMode) : Kind × Nat × CMode := Id.run do
  let c := ch a i
  let root := CMode.normal false
  match s with
  | .str =>
    if c == '"' then return (.doubleQ,i+1,root)
    if c == '\\' then
      let j := if ch a (i+1) == 'x' then skip a (i+2) hexDigit
               else if among (ch a (i+1)) "01234567" then min (i+4) (skip a (i+1) (among · "01234567"))
               else i+2
      return (.escape,j,.str)
    return (.doubleQ,skip a i (fun d => !among d "\"\\"),.str)
  | .header =>
    if horizontal c then return (.text,skip a i horizontal,.header)
    if c == '<' || c == '"' then
      let j := (close a (i+1) (if c == '<' then ">" else "\"") false true).getD (eol a i)
      return (.incFile,j,.endHeader)
    return (.shebang,afterLine a i,root)
  | .endHeader => return (.shebang,afterLine a i,root)
  | .normal afterType =>
    if space c then return (.text,skip a i space,s)
    if c == '#' then
      if atStr a i "#include" then return (.shebang,i+8,.header)
      return (.shebang,afterLine a i,root)
    if atStr a i "//" then return (.lineComment,afterLine a i,root)
    if atStr a i "/*" then return (.blockComment,(close a (i+2) "*/").getD a.size,root)
    if c == '"' then return (.doubleQ,i+1,.str)
    if c == '\'' then return (.rune,(close a (i+1) "'" true).getD (i+1),root)
    if ident c then
      let j := skip a i word
      let w := part a i j
      if inWords w "void bool _Bool char short int long signed unsigned float double size_t wchar_t int8_t int16_t int32_t int64_t uint8_t uint16_t uint32_t uint64_t" then return (.typeWord,j,.normal true)
      if inWords w "asm auto break case catch class const constexpr continue default delete do else enum explicit export extern for friend goto if inline namespace new operator private protected public register restrict return sizeof static struct switch template this throw try typedef typename union using virtual volatile while" then return (.kw,j,root)
      if inWords w "true false NULL nullptr" then return (.builtin,j,root)
      if ch a (skip a j horizontal) == '(' && (!cpp || afterType) then return (.fn,j,root)
      return (.name,j,root)
    if c.isDigit || (c == '.' && (ch a (i+1)).isDigit) then
      let (k,j) := number a i
      return (k,skip a j (among · "fFuUlL"),root)
    if among c "(){}[],.;" then return (.punc,i+1,root)
    return (.op,i+1,if c == '*' then s else root)

private inductive RubyMode | dbl | interp
private structure RubyState where
  stack : List RubyMode := []
  expect : Expect := .ordinary
private def rubyStep (a : Source) (i : Nat) (s : RubyState) : Kind × Nat × RubyState := Id.run do
  let c := ch a i
  let root := {s with expect := .ordinary}
  if let .dbl::rest := s.stack then
    if c == '"' then return (.doubleQ,i+1,{root with stack := rest})
    if c == '\\' then return (.escape,i+2,s)
    if atStr a i "#{" then return (.interp,i+2,{root with stack := .interp :: s.stack})
    return (.doubleQ,skip a (i+1) (fun d => !among d "#\\\""),s)
  if let .interp::rest := s.stack then
    if c == '}' then return (.interp,i+1,{root with stack := rest})
  if space c then return (.text,skip a i space,s)
  if c == '#' then return (.lineComment,eol a i,root)
  if c == '"' then return (.doubleQ,i+1,{root with stack := .dbl :: s.stack})
  if c == '\'' then return (.single,(close a (i+1) "'" true).getD (i+1),root)
  if c == '@' || c == '$' then return (.variable,skip a (i+1) (fun d => word d || d == '@'),root)
  if c == ':' && ident (ch a (i+1)) then return (.symbol,skip a (i+1) word,root)
  if c.isDigit then
    let (k,j) := number a i
    return (k,j,root)
  if ident c then
    let j := skip a i word
    let j := if among (ch a j) "!?" then j+1 else j
    let w := part a i j
    if s.expect == .className then return (.cls,j,root)
    if s.expect == .funName then return (.fn,j,root)
    if s.expect == .fromPkg then return (.nsName,j,root)
    if w == "class" || w == "def" || w == "module" then
      return (.kw,j,{s with expect := if w == "class" then .className else if w == "def" then .funName else .fromPkg})
    if inWords w "alias and begin break case do else elsif end ensure for if in next not or redo rescue retry return super then undef unless until when while yield" then return (.kw,j,root)
    if inWords w "puts print printf p name raise require require_relative include extend attr_accessor attr_reader attr_writer initialize loop lambda proc gets open exit abort sleep sprintf fail warn true false nil self" then return (.builtin,j,root)
    if c.isUpper then return (.constant,j,root)
    if ch a j == ':' then return (.symbol,j,root)
    return (.name,j,root)
  return (if among c "(){};:," then .punc else .op,i+1,root)

private def keepLines : List String → List String
  | [] => []
  | [x] => if x.isEmpty then [] else [x]
  | x::y::xs => (x ++ "\n") :: keepLines (y::xs)

private def consoleColor (pal : Array String) (body : String) : String := Id.run do
  let mut out := ""
  for line in keepLines (body.splitOn "\n") do
    let line := if line.endsWith "\n" then line else line ++ "\n"
    let first := line.toList.headD '\n'
    if among first "$#>%" then
      out := out ++ paint pal .prompt (String.singleton first) ++ shell pal ((line.drop 1).toString)
    else out := out ++ paint pal (if first == '\n' then .errorTok else .output) line
  return out


private def dockerArgStep (a : Source) (i : Nat) (_ : Unit) : Kind × Nat × Unit := Id.run do
  if horizontal (ch a i) then return (.white,skip a i horizontal,())
  let j := skip a i (fun d => !space d)
  return (if (part a i j).toLower == "as" then .kw else .strVal,j,())

private def dockerLine (pal : Array String) (line : String) := Id.run do
  let nl := if line.endsWith "\n" then "\n" else ""
  let val := (line.dropEnd nl.length).toString
  let a := val.toList.toArray
  let e := skip a 0 Char.isAlpha
  let op := (part a 0 e).toUpper
  let tailS := part a e a.size
  let spacer := skip a e horizontal
  let pre := part a e spacer
  let suffixS := part a spacer a.size
  let opText := paint pal .kw (part a 0 e)
  let endL := paint pal .errorTok nl
  if val.startsWith "#" then return paint pal .lineComment val ++ endL
  if inWords op "FROM WORKDIR USER STOPSIGNAL MAINTAINER" then
    return opText ++ colored pal dockerArgStep () tailS ++ endL
  if op == "EXPOSE" then
    let j := skip a spacer (fun d => !space d)
    return opText ++ paint pal .white pre ++ paint pal .strVal (part a spacer j) ++ shell pal (part a j a.size) ++ endL
  if inWords op "CMD ENTRYPOINT SHELL VOLUME" && suffixS.startsWith "[" then
    return opText ++ paint pal .text pre ++ colored pal jsonStep () suffixS ++ endL
  if (op == "ARG" || op == "ENV") && ch a (skip a spacer word) == '=' then
    return opText ++ shell pal (tailS ++ nl)
  if inWords op "ADD ARG CMD COPY ENTRYPOINT ENV EXPOSE HEALTHCHECK LABEL ONBUILD RUN VOLUME" then
    return opText ++ shell pal tailS ++ endL
  return shell pal val ++ endL

private def dockerColor (pal : Array String) (body : String) : String := Id.run do
  let mut out := ""
  let mut pending := ""
  for line in keepLines (body.splitOn "\n") do
    pending := pending ++ line
    if !line.endsWith "\\\n" then
      out := out ++ dockerLine pal pending
      pending := ""
  return out ++ (if pending.isEmpty then "" else dockerLine pal pending)

private def py2Step (a : Source) (i : Nat) (s : PyState) : Kind × Nat × PyState :=
  let (k,j,t) := pyStep a i s
  let w := part a i j
  let x := kindIndex k
  if x == kindIndex .constant then (.pseudo,j,t)
  else if x == kindIndex .builtin && (w == "print" || w == "exec") then (.kw,j,t)
  else if x == kindIndex .name && inWords w "apply basestring buffer cmp coerce execfile file intern long raw_input reduce reload unichr unicode xrange" then (.builtin,j,t)
  else if x == kindIndex .affix && w.toLower.contains 'f' then (.name,j,{t with flags := ""})
  else (k,j,t)

private def lexerName (s : String) : String := Id.run do
  let n := s.toLower
  if n == "" || inWords n "bash sh shell zsh ksh bashrc zshrc" ||
      [".sh",".bash",".zsh",".ksh",".bashrc",".bash_profile",".zshrc"].any (n.endsWith ·) then return "sh"
  if inWords n "shell-session console bash-session" || n.endsWith ".sh-session" then return "console"
  if inWords n "python2 py2" then return "py2"
  if inWords n "python py python3 py3 sage scons bazel starlark" ||
      [".py",".pyw",".pyi"].any (n.endsWith ·) then return "py"
  if inWords n "js javascript jsx" || [".js",".mjs",".cjs",".jsx"].any (n.endsWith ·) then return "js"
  if inWords n "ts typescript tsx" || n.endsWith ".ts" || n.endsWith ".tsx" then return "ts"
  if inWords n "json jsonc" || n.endsWith ".json" || n.endsWith ".jsonc" then return "json"
  if inWords n "yaml yml" || n.endsWith ".yml" || n.endsWith ".yaml" then return "yaml"
  if inWords n "go golang" || n.endsWith ".go" then return "go"
  if n == "sql" || n.endsWith ".sql" then return "sql"
  if inWords n "md markdown" || n.endsWith ".md" || n.endsWith ".markdown" then return "md"
  if inWords n "docker dockerfile" || n.endsWith ".dockerfile" then return "docker"
  if n == "c" || n.endsWith ".c" then return "c"
  if inWords n "c++ cpp cxx" || [".cc",".cpp",".h",".hpp"].any (n.endsWith ·) then return "cpp"
  if inWords n "ruby rb" || n.endsWith ".rb" then return "ruby"
  if n == "html" || n.endsWith ".htm" || n.endsWith ".html" then return "html"
  if n == "xml" || n.endsWith ".xml" then return "xml"
  if n == "toml" || n.endsWith ".toml" then return "toml"
  if inWords n "ini cfg dosini" || n.endsWith ".ini" then return "ini"
  if inWords n "text txt plain plaintext" || n.endsWith ".txt" then return "text"
  return "unknown"

private def basic (pal : Array String) (lang body : String) : String :=
  match lang with
  | "sh" => shell pal body
  | "console" => consoleColor pal body
  | "docker" => dockerColor pal body
  | "py2" => colored pal py2Step {} body
  | "py" => colored pal pyStep {} body
  | "js" | "ts" => jsColor pal (lang == "ts") body
  | "json" => colored pal jsonStep () body
  | "yaml" => colored pal yamlStep 0 body
  | "go" => colored pal goStep () body
  | "sql" => colored pal sqlStep () body
  | "c" | "cpp" => colored pal (cStep (lang == "cpp")) (.normal false) body
  | "ruby" => colored pal rubyStep {} body
  | "html" | "xml" => colored pal (markStep (lang == "xml")) .chars body
  | "toml" => colored pal tomlStep () body
  | "ini" => colored pal iniStep false body
  | _ =>
    let first := (body.splitOn "\n").headD ""
    if lang == "unknown" && first.startsWith "#!" &&
        ((first.replace "\t" " ").splitOn " ").any (fun t =>
          inWords ((t.splitOn "/").getLastD "") "sh bash ksh zsh") then shell pal body
    else paint pal .text body

private inductive MdMode | regular | linkText (j : Nat) | linkTarget (lo hi : Nat) | quote
private def mdStep (a : Source) (i : Nat) (mode : MdMode) : Kind × Nat × MdMode := Id.run do
  let c := ch a i
  match mode with
  | .quote => return (.em,a.size,.regular)
  | .linkText j =>
    let next := j+2
    if i < j then return (.link,j,.linkText j)
    let t := skip a next (· != ')')
    return (.text,next,.linkTarget next t)
  | .linkTarget _ hi => if i < hi then return (.attr,hi,.regular)
  | .regular => pure ()
  if i == 0 && c == '#' then return (if ch a 1 == '#' then .subheading else .heading,a.size,.regular)
  if c == '>' && i == skip a 0 horizontal then return (.kw,skip a (i+1) horizontal,.quote)
  if among c "-*" && space (ch a (i+1)) && i == skip a 0 horizontal then return (.kw,i+1,.regular)
  if c.isDigit && i == skip a 0 horizontal then
    let j := skip a i Char.isDigit
    if ch a j == '.' && space (ch a (j+1)) then return (.kw,j+1,.regular)
  if among c "*_" then
    let n := if ch a (i+1) == c then 2 else 1
    let pat := part a i (i+n)
    if !space (ch a (i+n)) then
      if let some j := close a (i+n) pat false true then return (if n == 2 then .strong else .em,j,.regular)
  if c == '\x60' then
    if let some j := close a (i+1) "\x60" false true then return (.backtick,j,.regular)
  if c == '[' then
    if let some j := close a (i+1) "](" false true then
      if let some _ := close a j ")" false true then return (.text,i+1,.linkText (j-2))
  return (.text,i+1,.regular)

private def mdColor (pal : Array String) (body : String) : String := Id.run do
  let mut out := ""
  let mut block : Option String := none
  let mut inner := ""
  for line in keepLines (body.splitOn "\n") do
    if let some lang := block then
      if line.startsWith "\x60\x60\x60" then
        out := out ++ basic pal lang inner ++ paint pal .strVal "\x60\x60\x60" ++ paint pal .text ((line.drop 3).toString)
        block := none
        inner := ""
      else inner := inner ++ line
    else if line.startsWith "\x60\x60\x60" then
      let s := (line.drop 3).toString.trimAscii.toString
      block := some (if s.isEmpty then "text" else lexerName s)
      out := out ++ paint pal .strVal line
    else out := out ++ colored pal mdStep .regular line
  if let some lang := block then out := out ++ basic pal lang inner
  return out

-- Render the body alone; line endings belong to the lexer/formatter. The caller decides whether coloring is enabled (flag or TTY).
def highlight (cfg : Config) (syntaxName body : String) : String :=
  let pal := palette cfg.style cfg.formatter
  let lang := lexerName syntaxName
  let body := (body.replace "\r\n" "\n").replace "\r" "\n"
  if lang == "md" then mdColor pal body else basic pal lang body

end Cheat.Color

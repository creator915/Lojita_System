import Delta.Types
import Delta.Swatches
namespace Delta.Syntax
open Delta.Types Delta.Swatches

private def language (c : Cfg) (path : String) : String :=
  let name := ((path.splitOn "/").getLast?.getD "").toLower
  let ext := (name.splitOn ".").getLast?.getD ""
  let find := fun (e : String) =>
    [ "txt text log plain plaintext", "rs rust", "py pyw pyi python pyx",
      "js jsx ts tsx mjs cjs javascript typescript vue svelte",
      "c h cpp hpp cc cxx hh hxx c++ m mm ino cu", "cs csharp csx",
      "java kt kts scala groovy gradle", "go golang", "swift", "php",
      "rb ruby erb gemspec rake rakefile gemfile", "lua", "pl perl pm",
      "hs lhs haskell elm purs", "ml mli ocaml fs fsx", "ex exs elixir", "r",
      "sh bash zsh fish shell shellscript bashrc zshrc profile makefile mk dockerfile",
      "json jsonc jsonl ipynb geojson", "yml yaml", "toml ini cfg conf properties env",
      "md markdown mdx rst", "html htm xml svg xhtml xsl plist", "css scss sass less",
      "sql sqlite mysql", "diff patch", "dart", "clj cljs lisp el scm", "zig", "lean" ]
    |>.find? (fun group => (words group).contains e)
    |>.bind (fun group => (words group).head?)
  if ["ts","tsx"].contains ext then "ts" else
  ((find ext).orElse fun _ => find (c.get "default-language" "txt").toLower).getD "txt"

private structure Rules where
  controls : String := ""
  declarations : String := ""
  types : String := ""
  support : String := ""
  constants : String := ""

private def rules : String → Rules
  | "rs" => ⟨"as async await break const continue crate dyn else enum extern for if impl in loop match mod move mut pub ref return static super trait unsafe use where while yield abstract become box do final macro override priv typeof unsized virtual try",
      "fn let struct type union",
      "bool char str i8 i16 i32 i64 i128 isize u8 u16 u32 u64 u128 usize f32 f64 Self",
      "Option Result String Vec Box ToString From Into Iterator Copy Clone Send Sync Drop Fn FnMut FnOnce Default Debug Display Eq Ord PartialOrd PartialEq",
      "true false Some None Ok Err"⟩
  | "py" => ⟨"and as assert async await break continue del elif else except finally for from global if import in is lambda nonlocal not or pass raise return try while with yield match case",
      "def class", "int str float set tuple bool dict bytes list type object complex frozenset bytearray",
      "abs all any ascii bin callable chr classmethod compile dir divmod enumerate eval exec filter format getattr globals hasattr hash help hex id input isinstance issubclass iter len locals map max min next open ord pow print property range raw_input repr reversed round setattr slice sorted staticmethod sum super vars xrange zip __import__",
      "True False None Ellipsis NotImplemented __debug__"⟩
  | "js" | "ts" => ⟨"as async await break case catch continue debugger default delete do else export extends finally for from if implements import in instanceof interface new of private protected public return static switch throw try typeof void while with yield get set keyof readonly abstract",
      "const var let function class type enum",
      "string boolean number object any unknown symbol bigint never",
      "Array Object Number String Date Promise Math Set Map Error JSON require parseInt parseFloat isNaN setTimeout console window document",
      "true false null undefined NaN Infinity"⟩
  | "c" | "cs" | "java" | "swift" | "dart" | "zig" | "php" =>
    ⟨"abstract as asm auto break case catch const constexpr continue default delete do else extends extern final finally for foreach friend goto if implements import in inline instanceof interface internal mutable namespace native new operator override package private protected public register return sealed sizeof static super switch synchronized template throw throws transient try typedef typename using virtual volatile while yield export async await ref out restrict unsigned signed noexcept nullptr_t include define ifdef ifndef endif pragma",
     "class struct enum union var let fn func function",
     "void bool boolean char byte double float int long short string String Object wchar_t size_t uint int8_t int16_t int32_t int64_t uint8_t uint16_t uint32_t uint64_t auto",
     "printf puts malloc realloc free exit echo require std cout cin endl vector System",
     "true false null NULL nullptr nil YES NO"⟩
  | "go" => ⟨"break case chan continue default defer else fallthrough for go goto if import interface map package range return select switch",
      "func var const type struct", "bool byte complex64 complex128 error float32 float64 int int8 int16 int32 int64 rune string uint uint8 uint16 uint32 uint64 uintptr",
      "append cap close complex copy delete imag len make new panic print println real recover", "true false iota nil"⟩
  | "lua" => ⟨"and break do else elseif end for if in not or repeat return then until while",
      "function local", "", "print pairs ipairs type require string table math", "true false nil"⟩
  | "rb" | "ex" | "pl" => ⟨"alias and begin break case do else elsif end ensure for if in next not or raise redo rescue retry return super then undef unless until when while yield require include attr_reader attr_writer attr_accessor use",
      "def defp class module defmodule sub my our", "", "puts print printf p", "true false nil __FILE__ __LINE__"⟩
  | "hs" | "ml" | "lean" | "clj" | "r" =>
    ⟨"as begin break case class deriving do else end for forall fun if import in instance match module mutual namespace of open private public qualified rec return then try where while with yield",
     "data def fn defn function let newtype type val variable structure inductive theorem",
     "Int String Char Nat Bool Float Double IO List Maybe", "print map filter putStrLn", "true false True False null Nothing NULL TRUE FALSE NA"⟩
  | "sh" => ⟨"case do done elif else esac fi for function if in select then time until while return break continue exit",
      "declare export local readonly", "",
      "alias bg cd echo eval exec fg jobs kill printf pwd read set shift source test unset wait", "true false"⟩
  | "sql" => ⟨"add all alter and as asc begin between by case create cross database default delete desc distinct drop else end exists foreign from full group having if in index inner insert into is join key left like limit not offset on or order outer primary references right select set table then union unique update values view when where with",
      "", "int integer varchar text float double bool boolean date timestamp", "count max min sum avg coalesce", "true false null"⟩
  | _ => { constants := "true false null yes no" }

private structure Lex where
  lang : String
  theme : Palette
  controls : List String
  decls : List String
  types : List String
  support : List String
  constants : List String

-- Scope variants that differ from the Rust-oriented base palette.
private def github (p : Palette) := p.fg.1 == 0x333333
private def monokai (p : Palette) := p.fg.1 == 0xf8f8f2 && p.op.1 == 0xf92672
private def variableInk (p : Palette) : Ink :=
  if github p then p.builtin else if monokai p then (0xffffff,231) else p.fg

private def langPalette (l : String) (p : Palette) : Palette :=
  if github p then
    if l == "js" then {p with param := (0x030303,16), call := p.builtin}
    else if l == "py" || l == "go" then {p with call := p.builtin}
    else if l == "c" then {p with interp := p.str}
    else p
  else if monokai p && l == "sh" then {p with fg := (0xffffff,231), param := (0xffffff,231)}
  else if monokai p && l == "js" then {p with lit := (0xae81ff,141)}
  else p

private def lexicon (lang : String) (p : Palette) : Lex :=
  let r := rules lang
  ⟨lang, p, words r.controls, words r.declarations, words r.types, words r.support, words r.constants⟩

private structure Context where
  prev : String := ""
  signature : Bool := false
  params : Bool := false
  tag : Bool := false
  classBases : Bool := false

private def functionWord (w : String) : Bool :=
  ["def", "fn", "function", "func", "defp", "sub", "defn"].contains w

private def configLang (l : String) : Bool :=
  l == "yml" || l == "toml" || l == "json"

private def isSpace (c : Char) : Bool := c == ' ' || c == '\t' || c == '\r' || c == '\n'

private def identInk (x : Lex) (s : Context) (word : String) (tail : List Char) : Ink :=
  let p := x.theme
  let l := x.lang
  let w := if l == "sql" || l == "yml" then word.toLower else word
  let prev := s.prev
  let next := (tail.dropWhile isSpace).headD ' '
  if (l == "py" || l == "rb") && x.decls.contains w then p.pydecl
  else if l == "py" && prev == "class" then (if github p then p.fg else p.ty)
  else if l == "py" && s.classBases then (if github p then nilInk else p.fn)
  else if l == "py" && x.types.contains w then (if github p then p.builtin else p.fn)
  else if l == "java" && prev == "class" then p.ty
  else if l == "java" && (w == "String" || w == "System") then p.fn
  else if (l == "js" || l == "ts") && w == "console" then (if github p then p.builtin else p.fn)
  else if (l == "js" || l == "ts") && ["log","warn","error","info"].contains w && prev == "." then p.builtin
  else if (l == "js" || l == "ts") && ["let","const","var"].contains prev && next == '=' && (String.ofList tail).contains "=>" then p.fn
  else if (l == "ts" || l == "go") && x.types.contains w then (if p.fg.2 == 236 then p.builtin else p.fn)
  else if l == "rs" && w == "let" then p.binding
  else if l == "rs" && ["Some","Ok","Err"].contains w then (if github p then p.builtin else p.fn)
  else if l == "rs" && x.support.contains w then (if next == ':' || next == '<' then (if github p then p.builtin else p.fn) else p.fg)
  else if l == "rs" && w.startsWith "Error" then p.fg
  else if l == "c" && ["std","cout","endl","cin"].contains w then p.fg
  else if l == "html" then
    if !s.tag then p.fg else if prev == "<" || prev == "/" then p.kw else p.fn
  else if configLang l then
    if prev == "[" && l == "toml" then p.fn
    else if next == ':' || next == '=' then if l == "yml" && github p then (0x63a35c,71) else p.kw
    else if x.constants.contains w then p.constant else if l == "yml" then p.str else p.fg
  else if functionWord prev then if l == "rb" then (0xffb400,214) else p.fn
  else if l == "rs" && github p && ["struct","enum","trait"].contains prev then p.fg
  else if ["class","struct","enum","union","trait","type","interface","module","namespace","mod"].contains prev then p.fn
  else if prev == "." || prev == "->" then if next == '(' then p.call else p.fg
  else if x.decls.contains w then p.decl
  else if x.controls.contains w then p.kw
  else if x.constants.contains w then p.constant
  else if w == "self" || w == "this" || w == "cls" && l == "py" then p.param
  else if s.params && (prev == "(" || prev == "," || prev == "*" || prev == "mut") &&
      ["rs","py","js","ts","go","rb","lua"].contains l then p.param
  else if l == "rs" && next == '!' && tail.head? == some '!' then p.call
  else if l == "py" && prev == "@" then p.fn
  else if s.params && (l == "c" || l == "java") && !x.types.contains w then p.param
  else if l == "sh" && prev == "=" then p.str
  else if x.types.contains w then p.ty
  else if x.support.contains w then p.builtin
  else if l == "rs" && next == '(' then p.member
  else if l == "rs" && next == ':' && tail.tail.head? != some ':' && prev == "{" then variableInk p
  else if l == "py" && w == w.toUpper && w.toList.any Char.isAlpha then variableInk p
  else if next == '(' then
    if x.types.contains prev || prev == "void" then p.fn else p.call
  else if l == "js" && next == ':' && github p then p.str
  else if l == "js" || (l == "go" && (github p || (prev != "var" && next != ':'))) then variableInk p
  else if l == "sh" && next == '=' then variableInk p
  else if l == "css" then if next == ':' || prev == ":" then p.builtin else p.kw
  else if (w.toList.headD ' ').isUpper && ["java","hs","cs","go","c"].contains l then p.ty
  else if l == "sh" && prev == "$" then p.param
  else p.fg

private abbrev Chars := List Char

-- The lexer always consumes the head; only the suffix needs to be scanned.
private def span (accept : Char → Bool) (rev : Chars) : Chars → String × Chars
  | [] => (String.ofList rev.reverse, [])
  | c :: cs =>
    if accept c then span accept (c :: rev) cs
    else (String.ofList rev.reverse, c :: cs)

private def through (stop : Chars) (esc : Bool) (rev : Chars) : Chars → String × Chars
  | [] => (String.ofList rev.reverse, [])
  | c :: cs =>
    if stop.isPrefixOf (c :: cs) then
      (String.ofList (rev.reverse ++ stop), (c :: cs).drop stop.length)
    else if esc && c == '\\' then
      match cs with
      | [] => (String.ofList (c :: rev).reverse, [])
      | a :: rest => through stop esc (a :: c :: rev) rest
    else through stop esc (c :: rev) cs

private def slashLang (l : String) : Bool :=
  ["rs","c","cs","js","go","swift","java","php","json","dart","zig"].contains l

private def lineComment (l : String) (c : Char) (cs : Chars) : Bool :=
  let d := cs.headD ' '
  if c == '#' then
    ["py","rb","sh","pl","php","ex","toml","yml","r"].contains l
  else if c == '/' && d == '/' then slashLang l
  else if c == '-' && d == '-' then ["sql","lua","hs","lean"].contains l
  else c == ';' && (l == "clj" || l == "toml")

private def blockComment (l : String) (c : Char) (cs : Chars) : Option (String × Chars) :=
  let d := cs.headD ' '
  if c == '/' && d == '*' && (slashLang l || l == "css" || l == "sql") then
    some (through ['*','/'] false [d,c] cs.tail)
  else if c == '(' && d == '*' && l == "ml" then
    some (through ['*',')'] false [d,c] cs.tail)
  else if c == '{' && d == '-' && l == "hs" then
    some (through ['-','}'] false [d,c] cs.tail)
  else if c == '/' && d == '-' && l == "lean" then
    some (through ['-','/'] false [d,c] cs.tail)
  else if c == '<' && ['!','-','-'].isPrefixOf cs && l == "html" then
    some (through ['-','-','>'] false ['-','-','!',c] (cs.drop 3))
  else none

private def wordChar (l : String) (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c.toNat > 127 ||
    (c == '$' && (l == "js" || l == "php")) ||
    (c == '-' && ["html","css","yml","toml","clj"].contains l)

private def number (c : Char) (cs : Chars) : String × Chars :=
  let d := cs.headD ' '
  if c == '0' && ['x','X','b','B','o','O'].contains d then
    span (fun a => a.isAlphanum || a == '_') [c] cs
  else
    let digit := fun (a : Char) => a.isDigit || a == '_'
    let (n, rest) := span digit [c] cs
    let (m, rem) := match rest with
      | '.' :: a :: more => if a.isDigit then span digit [a,'.'] more else ("",rest)
      | _ => ("",rest)
    let (e, last) := match rem with
      | a :: b :: more =>
        if (a == 'e' || a == 'E') && (b.isDigit || b == '+' || b == '-') then
          span digit [b,a] more
        else ("",rem)
      | _ => ("",rem)
    (n ++ m ++ e, last)

private def isQuote (l : String) (s : Context) (c : Char) (cs : Chars) : Bool :=
  if c == '"' then true
  else if c == '\'' then
    if l == "rs" || l == "ml" then
      cs.head? == some '\\' || cs.tail.head? == some '\''
    else true
  else if c == '<' then l == "c" && s.prev == "include"
  else c == '\x60' && ["js","go","sh","rb","php"].contains l

private def quoted (l : String) (c : Char) (cs : Chars) : String × Chars :=
  if (l == "py" || l == "toml") && [c,c].isPrefixOf cs then
    through [c,c,c] true [c,c,c] (cs.drop 2)
  else through [if c == '<' then '>' else c] (c != '\x60' || l != "go") [c] cs

private def symbolInk (x : Lex) (s : Context) (c : Char) (cs : Chars) : Ink :=
  let p := x.theme
  let l := x.lang
  if l == "rs" && "(){}[]".contains c then p.paren
  else if l == "rs" && ";,".contains c then p.delim
  else if l == "rs" && c == ':' then
    if cs.head? == some ':' || s.prev == ":" then
      if p.colon.1 == 0xeceff4 then p.decl else if p.decl.2 == 117 then p.op else p.fg
    else p.colon
  else if (l == "py" || l == "rs") && ((c == '-' && cs.head? == some '>') || (c == '>' && s.prev == "-")) then p.fg
  else if l == "rs" && (c == '<' || c == '>') && s.prev.length > 1 then p.fg
  else if l == "js" && c == '.' then (if github p then p.op else variableInk p)
  else if l == "js" && c == ':' then variableInk p
  else if l == "js" && monokai p && ("()".contains c || (c == ',' && s.params && cs.head? != some ' ')) then variableInk p
  else if l == "ts" && c == ':' then p.op
  else if l == "go" && c == ':' && cs.head? == some '=' then p.op
  else if l == "java" && (c == '[' || c == ']') then p.op
  else if (l == "js" || l == "ts") && ((c == '=' && cs.head? == some '>') || (c == '>' && s.prev == "=")) then p.decl
  else if l == "html" then
    if c == '<' || c == '>' then p.fg else if c == '=' then p.fn else p.fg
  else if configLang l then p.fg
  else if c == '!' && l == "rs" && s.prev != "" && ['(','[','{'].contains (cs.headD ' ') then p.bang
  else if c == '#' && (l == "c" || l == "rs") then p.kw
  else if c == '\x24' && l == "sh" then p.fg
  else if l == "sh" && (c == '[' || c == ']') then p.builtin
  else if l == "sh" && c == ';' then p.kw
  else if c == '@' && l == "py" then p.fn
  else if "+-*/%=<>!&|^~?".toList.contains c then p.op
  else p.fg

private structure Piece where
  text : String
  color : Ink
  rest : Chars
  ctx : Context

private def identifier (x : Lex) (s : Context) (c : Char) (cs : Chars) : Piece :=
  let (w, rest) := span (wordChar x.lang) [c] cs
  let d := rest.headD ' '
  if x.lang == "rs" && (w == "r" || w == "br") &&
      (rest.dropWhile (· == '#')).head? == some '"' then
    let (hashes, rem) := span (· == '#') [] rest
    let start := w ++ hashes ++ "\""
    let (body, r) := through ('"' :: hashes.toList) false [] rem.tail
    ⟨start ++ body, x.theme.str, r, { s with prev := w }⟩
  else
    let color :=
      if x.lang == "py" && (d == '"' || d == '\'') &&
          ["r","f","b","u","fr","rf","rb","br"].contains w.toLower then (if github x.theme then x.theme.kw else x.theme.builtin)
      else if x.lang == "rs" && d == '"' && w == "b" then x.theme.str
      else identInk x s w rest
    ⟨w, color, rest, { s with prev := w, classBases := s.classBases || (x.lang == "py" && s.prev == "class"), signature := functionWord s.prev || ((x.lang == "c" || x.lang == "java") && x.types.contains s.prev) }⟩

private def punctuation (x : Lex) (s : Context) (c : Char) (cs : Chars) : Piece :=
  let tag := if c == '<' then true else if c == '>' then false else s.tag
  let params := if c == '(' then s.signature || ((x.lang == "js" || x.lang == "ts") && (String.ofList cs).contains "=>") else if c == ')' then false else s.params
  let w := String.singleton c
  ⟨w, symbolInk x s c cs, cs, ⟨w,false,params,tag,s.classBases && c != ')' && c != ':'⟩⟩

private def step (x : Lex) (s : Context) (c : Char) (cs : Chars) : Piece :=
  let l := x.lang
  let p := x.theme
  if isSpace c then
    let (w, r) := span isSpace [c] cs
    let co := if (l == "js" && !github p && s.prev == "function") || (l == "html" && s.tag) then p.fn else if l == "c" && s.prev == "include" && !github p then p.lit else p.fg
    ⟨w, co, r, s⟩
  else if lineComment l c cs then ⟨String.ofList (c :: cs), if l == "sh" && !github p && cs.head? == some '!' then (0x7c7865,243) else p.comment, [], s⟩
  else if let some (w, r) := blockComment l c cs then ⟨w, p.comment, r, s⟩
  else if l == "html" && !s.tag && c != '<' then
    let (w,r) := span (· != '<') [c] cs
    ⟨w, p.fg, r, s⟩
  else if isQuote l s c cs then
    let (w,r) := quoted l c cs
    let key := configLang l && [':','='].contains ((r.dropWhile isSpace).headD ' ')
    ⟨w, if key then p.key else p.str, r, { s with prev := w }⟩
  else if c.isDigit || (configLang l && c == '-' && (cs.headD ' ').isDigit) then
    let (w, r) := number c cs
    ⟨w, p.lit, r, { s with prev := w }⟩
  else if wordChar l c then identifier x s c cs
  else punctuation x s c cs

-- One step consumes at least one character. A reverse buffer avoids repeated
-- concatenation of long runs such as punctuation interspersed with spaces.
private def flush (rgb : Bool) (color : Ink) (buf : List String) (acc : Tokens) : Tokens :=
  if buf.isEmpty then acc else (String.join buf.reverse, sgr rgb color) :: acc

private def scan (x : Lex) (rgb : Bool) (s : Context) (color : Ink)
    (buf : List String) (acc : Tokens) : Nat → Chars → Tokens
  | _, [] => (flush rgb color buf acc).reverse
  | 0, rest => (flush rgb color (String.ofList rest :: buf) acc).reverse
  | fuel+1, c :: cs =>
    let a := step x s c cs
    if color == a.color then
      scan x rgb a.ctx color (a.text :: buf) acc fuel a.rest
    else
      scan x rgb a.ctx a.color [a.text] (flush rgb color buf acc) fuel a.rest

private def prose (lang line : String) (p : Palette) : Ink :=
  if lang == "md" then
    if line.startsWith "#" then p.param
    else if line.startsWith ">" then p.comment
    else if line.startsWith "\x60\x60\x60" then p.str
    else p.fg
  else if lang == "diff" then
    if line.startsWith "+" then p.fn
    else if line.startsWith "-" then p.kw
    else if line.startsWith "@@" then p.decl
    else p.fg
  else p.fg

-- Strings may contain escape sequences, interpolation or format fields.
private def quotedSpans (p : Palette) (rgb : Bool) (l text fg : String) : Tokens := Id.run do
  let cs := text.toList
  if l == "rs" && p.comment.2 == 151 && text.startsWith "//" then
    return [("//",fg),(drop text 2,sgr rgb (0x7f9f7f,108))]
  if l == "js" && text.startsWith "\x60" && fg == sgr rgb p.str then
    let mut inField := false
    let mut parts := #[]
    for ch in cs, i in [:cs.length] do
      let mark := ch == '\x60' || (ch == '$' && cs[i+1]? == some '{') || (inField && (ch == '}' || ch == '{'))
      let ink := if mark then p.kw else if inField then variableInk p else p.str
      if mark then inField := ch != '}' && ch != '\x60'
      parts := parts.push (String.singleton ch,sgr rgb ink)
    return parts.toList
  if !(fg == sgr rgb p.str && (cs.head? == some '"' || cs.head? == some '\'')) then return [(text,fg)]
  let q := if l == "sh" then (if github p then p.str else variableInk p) else if l == "html" then p.fg else if l == "rb" then p.kw else p.quote
  let mut state := 0
  let mut output := []
  for ch in cs, i in [:cs.length] do
    let mut ink := p.str
    if state == 1 then
      ink := p.interp
      state := 0
    else if ch == '\\' then
      state := 1
      ink := p.interp
    else if (l == "rs" || l == "py") && (ch == '{' || state == 2) then
      state := if ch == '}' then 0 else 2
      ink := if l == "py" then p.fg else p.interp
    else if i == 0 || i+1 == cs.length then ink := q
    output := (String.singleton ch,sgr rgb ink) :: output
  return output.reverse

/-- Highlight one line, preserving the exact spelling of each source span.
    The SGR fragments contain only foreground parameters, not escape wrappers. -/
def highlight (c : Cfg) (path line : String) : Tokens :=
  if line.isEmpty then []
  else if c.theme.toLower == "none" then [(line, "")]
  else
    let p := palette c.theme
    let l := language c path
    let p := langPalette l p
    let mdMono := l == "md" && monokai p
    let p := if mdMono then {p with fg := (0xffffff,231)} else p
    if l == "md" && github p then [(line,sgr c.rgb p.fg)]
    else if l == "md" && (line.startsWith "- " || line.startsWith "* ") then [(take line 1, sgr c.rgb (0x777777,243)),(drop line 1,sgr c.rgb p.fg)]
    else if l == "md" && (line.contains "**" || line.contains '\x60') then
      let delim := if line.contains "**" then "**" else "\x60"
      let ink := if mdMono && delim == "\x60" then (0xec3533,203) else p.kw
      let parts := line.splitOn delim
      let n := parts.length
      (parts.zipIdx.map (fun (x,i) =>
        if i%2 == 0 then (x,sgr c.rgb p.fg)
        else (delim ++ x ++ (if i+1 < n then delim else ""),sgr c.rgb ink))).filter (fun x => !x.1.isEmpty)
    else if l == "txt" || l == "md" || l == "diff" then [(line, sgr c.rgb (prose l line p))]
    else
      let ts := scan (lexicon l p) c.rgb {} p.fg [] [] line.length line.toList
      ts.flatMap (fun (txt,fg) => quotedSpans p c.rgb l txt fg)

end Delta.Syntax

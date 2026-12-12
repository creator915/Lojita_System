import Quill.Types
namespace Quill.Highlight
open Quill.Types

private def member (w set : String) : Bool := (set.splitOn " ").contains w

private def language (s : String) : Option String :=
  let w := s.toLower
  match w with
  | "py" | "python3" | "py3" => some "python"
  | "js" | "node" | "nodejs" => some "javascript"
  | "ts" => some "typescript"
  | "sh" | "shell" | "zsh" => some "bash"
  | "c++" | "cc" | "cxx" | "hpp" => some "cpp"
  | "cs" | "c#" => some "cs"
  | "hs" => some "haskell"
  | "rb" => some "ruby"
  | "rs" => some "rust"
  | "yml" => some "yaml"
  | "tex" => some "latex"
  | "md" => some "markdown"
  | _ =>
    if member w "python javascript typescript c cpp haskell bash java json sql r ruby rust go scala lua html xml css yaml php perl julia swift kotlin ocaml latex markdown diff dockerfile ini toml makefile matlab powershell scheme lisp clojure fortran groovy dart elixir erlang objectivec d pascal awk sed protobuf verilog vhdl nix" then some w
    else none

private def esc (s : String) : String := (escapeHtml s).replace "'" "&#39;"

private def tok (cls s : String) : String :=
  if cls == "" || s == "" then esc s
  else "<span class=\"" ++ cls ++ "\">" ++ esc s ++ "</span>"

private def pyBuiltins := words
  "abs all any ascii bin bool breakpoint bytearray bytes callable chr classmethod compile complex delattr dict dir divmod enumerate eval exec filter float format frozenset getattr globals hasattr hash help hex id input int isinstance issubclass iter len list locals map max memoryview min next object oct open ord pow print property range repr reversed round set setattr slice sorted staticmethod str sum super tuple type vars zip __import__"

private def pyWord (w prev : String) : String :=
  if member w "for if elif else while return break continue try raise except finally yield pass with assert match case" then "cf"
  else if member w "import from" then "im"
  else if member w "in is and not or class def as lambda global nonlocal del async await" then "kw"
  else if member w "True False None self cls __name__ __file__ NotImplemented Ellipsis" then "va"
  else if prev == "." then ""
  else if pyBuiltins.contains w then "bu"
  else if w.endsWith "Error" || member w "Exception Warning StopIteration SystemExit KeyboardInterrupt" then "pp"
  else ""

private def hsWord (w : String) : String :=
  if member w "let in where module data type class instance deriving newtype qualified hiding infix infixl infixr as default foreign forall" then "kw"
  else if w == "import" then "im"
  else if member w "do if then else case of" then "kw"
  else if (w.toList.headD ' ').isUpper then "dt"
  else if member w "print putStrLn putStr putChar getLine getChar getContents interact show read return pure fmap map mapM mapM_ filter foldr foldl foldl1 foldr1 length head tail last init concat concatMap reverse sum product maximum minimum even odd mod div abs signum sqrt zip zipWith fst snd id const not null take drop otherwise error undefined fromIntegral lines words unlines unwords lookup any all elem notElem repeat replicate until iterate and or maybe either sequence sequence_ curry uncurry flip succ pred compare min max" then "fu"
  else ""

private def wordClass (l w prev : String) (call key : Bool) : String := Id.run do
  if l == "python" then return pyWord w prev
  if l == "haskell" then return hsWord w
  if l == "json" then return "kw"
  if l == "yaml" then return if key then "fu" else if member w "true false null yes no" then "ch" else "at"
  if l == "bash" then
    if member w "if then else fi elif for do done case esac while until in function select" then return "cf"
    if member prev "then else do if while until ; | && ||" || prev == "" then
      if key then return "va"
      if member w "echo cd pwd read printf exit export source set unset alias test true false eval exec shift return break continue local declare type wait trap pushd popd history jobs kill" then return "bu"
      if member w "ls cat rm mkdir grep sed awk find cp mv touch chmod chown rmdir head tail sort cut date wc tr tar curl wget tee env sleep whoami dirname basename uname ssh" then return "fu"
      return "ex"
    return ""
  if l == "sql" then
    let x := w.toLower
    if member x "select from as not and or in like is where null group by order having desc asc join inner outer full cross left right on limit offset create table view primary key distinct insert into values set update delete drop alter add union all exists between case when then end else" then return "kw"
    if member x "int integer varchar text char number float boolean" then return "dt"
    return if call then "fu" else ""
  if l == "r" then
    if member w "TRUE FALSE NA NULL NaN Inf T F" then return "cn"
    if member w "if else repeat while function for in next break return" then return "cf"
    return if call then "fu" else ""
  if member w "if else while for do switch case default break continue return goto try catch finally throw yield" then return "cf"
  if member l "javascript typescript" then
    if member w "function const var let true false null undefined this class extends typeof instanceof new delete void in of async await super static get set debugger" then return "kw"
    if member w "import export from" then return "im"
    if member w "Array Boolean Date Error JSON Math Number Object Promise RegExp String Symbol BigInt Map Set console window document process parseInt parseFloat alert require" then return "bu"
    return if call then "fu" else if prev == "." then "at" else ""
  if l == "rust" then
    if member w "mut fn pub struct impl enum match use mod as let const static trait unsafe in ref move where self type crate async await dyn" then return "kw"
    if member w "u8 u16 u32 u64 usize i8 i16 i32 i64 isize f32 f64 str bool char String Self Option Vec Result" then return "dt"
    if prev == "fn" || call then return "fu"
  if l == "go" && member w "func defer package import go select range map chan var type" then return "kw"
  if member l "ruby lua julia" && member w "def function begin end local then do elseif elsif if unless in module require" then return "kw"
  if member w "int double float bool char void short long unsigned signed auto size_t int32_t uint32_t string boolean byte var" then return "dt"
  if member w "new delete typedef union struct enum class public private protected template virtual this using namespace typeof sizeof explicit operator static inline register const volatile extern restrict final abstract interface extends implements throws synchronized" then return "kw"
  if member w "import package include" then return "im"
  if member w "true false NULL null nullptr nil" then return "cn"
  if l == "java" && member w "String Integer System Math List Object Exception" then return "bu"
  return ""

private def opClass (l w : String) : String :=
  if l == "python" then
    if member w "( ) { } [ ] . , : ;" then "" else "op"
  else if member l "javascript typescript" then
    if member w "( ) { } [ ]" then "" else "op"
  else if l == "haskell" then
    if member w ":: = -> => <- | \\" then "ot"
    else if member w "( ) [ ] { } , ;" then "" else "fu"
  else if l == "bash" then
    if member w "| && || ; > < >> &" then "op" else ""
  else if l == "json" then "fu"
  else if l == "yaml" then if w == ":" then "fu" else "kw"
  else if member l "r rust sql go ruby" then
    if member w "( ) { } [ ] , ; ." then "" else "op"
  else ""

private def operators := words
  "=== !== >>> **= //= <<= >>= ... == != <= >= => -> += -= *= /= %= && || ++ -- :: << >> &= |= ^= ** ?? ?. := <- |> <>"

private def identChar (c : Char) : Bool := c.isAlphanum || c == '_' || c.toNat >= 128

private def number (cs : List Char) : String × String := Id.run do
  let s := (String.ofList (cs.take 2)).toLower
  if member s "0x 0o 0b" then return ("bn", String.ofList (cs.takeWhile identChar))
  let ds := cs.takeWhile (fun x => x.isDigit || x == '_')
  let mut v := String.ofList ds
  let mut rest := cs.drop ds.length
  let mut cls := "dv"
  if rest.head? == some '.' && rest[1]? != some '.' then
    let frac := rest.tail.takeWhile Char.isDigit
    v := v ++ "." ++ String.ofList frac
    rest := rest.tail.drop frac.length
    cls := "fl"
  if (rest.headD ' ').toLower == 'e' then
    let sign := rest[1]? == some '-' || rest[1]? == some '+'
    let n := if sign then 2 else 1
    let exp := (rest.drop n).takeWhile Char.isDigit
    if !exp.isEmpty then
      v := v ++ String.ofList (rest.take (n + exp.length))
      cls := "fl"
  return (cls,v)

private def splitString (l cls s : String) : String := Id.run do
  if !s.contains '\\' && !(l == "bash" && s.contains '$') then return tok cls s
  let mut acc := ""
  let mut buf := ""
  let mut xs := s.toList
  for _ in s.toList do
    let c :: cs := xs | break
    if c == '\\' && !cs.isEmpty then
      acc := acc ++ tok cls buf ++ tok "sc" (String.ofList (xs.take 2))
      buf := ""
      xs := cs.tail
    else if l == "bash" && c == '$' then
      let name := cs.takeWhile identChar
      acc := acc ++ tok cls buf ++ tok "va" ("$" ++ String.ofList name)
      buf := ""
      xs := cs.drop name.length
    else
      buf := buf.push c
      xs := cs
  return acc ++ tok cls buf

-- A delimited token may continue over a newline. Store the closer and class.
private abbrev Mode := String × String

private def delim (l : String) (mode : Mode) (opener : String) (cs : List Char) :
    String × List Char × Mode := Id.run do
  let (stop,cls) := mode
  let mut xs := cs
  let mut value := opener
  let mut closed := false
  let closeChars := stop.toList
  for _ in cs do
    let c :: tail := xs | break
    if xs.take stop.length == closeChars then
      xs := xs.drop stop.length
      value := value ++ stop
      closed := true
      break
    if cls != "co" && c == '\\' && !tail.isEmpty then
      value := (value.push c).push (tail.headD c)
      xs := tail.tail
    else
      value := value.push c
      xs := tail
  let key := l == "json" && (xs.dropWhile Char.isWhitespace).head? == some ':'
  let out := if cls == "co" then tok cls value else splitString l (if key then "dt" else cls) value
  return (out,xs,if closed || (stop.length == 1 && stop != "`") then ("","") else mode)

private def line (l s : String) (initial : Mode) : String × Mode := Id.run do
  let mut xs := s.toList
  let mut acc := ""
  let mut prev := ""
  let mut mode := initial
  let markup := member l "html xml"
  let mut inTag := false
  let hash := member l "python r ruby julia bash perl yaml toml php dockerfile makefile"
  let dash := member l "haskell lua sql"
  let cLike := member l "cpp c cs java scala go rust javascript typescript swift kotlin php dart d"
  if mode.1 == "" && l == "diff" then
    let cls := if s.startsWith "+" then "va" else if s.startsWith "-" then "st"
      else if s.startsWith "@@" then "dt" else ""
    return (tok cls s,mode)
  for _ in s.toList do
    let c :: cs := xs | break
    let two := String.ofList (xs.take 2)
    if mode.1 != "" then
      let (out,rest,m) := delim l mode "" xs
      acc := acc ++ out
      xs := rest
      mode := m
    else if c.isWhitespace then
      acc := acc.push c
      xs := cs
    else if markup && String.ofList (xs.take 4) == "<!--" then
      let (out,rest,m) := delim l ("-->","co") "<!--" (xs.drop 4)
      acc := acc ++ out
      xs := rest
      mode := m
    else if markup && c == '<' then
      let head := if two == "</" then 2 else 1
      let tagName := (xs.drop head).takeWhile fun x => identChar x || "-:!".contains x
      let tail := xs.drop (head + tagName.length)
      let endLen := if tail.head? == some '>' then 1 else
        if String.ofList (tail.take 2) == "/>" then 2 else 0
      let n := head + tagName.length + endLen
      acc := acc ++ tok "kw" (String.ofList (xs.take n))
      xs := xs.drop n
      inTag := endLen == 0
    else if markup && !inTag then
      let body := xs.takeWhile (· != '<')
      acc := acc ++ esc (String.ofList body)
      xs := xs.drop body.length
    else if markup && (c == '>' || two == "/>") then
      acc := acc ++ tok "kw" (if c == '>' then ">" else "/>")
      xs := if c == '>' then cs else cs.tail
      inTag := false
    else if markup && (identChar c || c == '=') then
      let part := xs.takeWhile fun x => identChar x || "-:=".contains x
      acc := acc ++ tok "ot" (String.ofList part)
      xs := xs.drop part.length
    else if (hash && c == '#') || (dash && two == "--") || (cLike && two == "//") then
      acc := acc ++ tok "co" (String.ofList xs)
      break
    else if (cLike && two == "/*") || (l == "haskell" && two == "{-") then
      let (out,rest,m) := delim l (if two == "/*" then "*/" else "-}", "co") two cs.tail
      acc := acc ++ out
      xs := rest
      mode := m
    else if c == '#' && member l "c cpp" then
      let tail := String.ofList xs
      if tail.startsWith "#include" then
        let lead := xs.takeWhile fun x => x != '<' && x != '"'
        acc := acc ++ tok "pp" (String.ofList lead) ++ tok "im" (String.ofList (xs.drop lead.length))
      else acc := acc ++ tok "pp" tail
      break
    else if c == '"' || c == '\'' || (c == '`' && member l "javascript typescript go bash") then
      let triple := l == "python" && cs.head? == some c && cs[1]? == some c
      let stop := if triple then rep 3 c else String.singleton c
      let cls := if c == '\'' && member l "c cpp java cs rust haskell go" then "ch"
        else if triple then "do" else if c == '`' then "vs" else "st"
      let (out,rest,m) := delim l (stop,cls) stop (xs.drop stop.length)
      acc := acc ++ out
      xs := rest
      mode := m
      prev := stop
    else if c.isDigit && l != "bash" then
      let (cls,w) := number xs
      acc := acc ++ tok cls w
      xs := xs.drop w.length
      prev := w
    else if l == "bash" && c == '$' then
      let vs := cs.takeWhile identChar
      acc := acc ++ tok "va" ("$" ++ String.ofList vs)
      xs := cs.drop vs.length
      prev := "$"
    else if identChar c then
      let letters := xs.takeWhile fun x => identChar x || (l == "haskell" && x == '\'') ||
        (l == "r" && x == '.') || (l == "yaml" && x == '-')
      let w := String.ofList letters
      let after := xs.drop letters.length
      let next := (after.dropWhile Char.isWhitespace).headD ' '
      if l == "haskell" && prev == "" &&
          (String.ofList ((after.dropWhile Char.isWhitespace).take 2)) == "::" then
        let spaces := after.takeWhile Char.isWhitespace
        acc := acc ++ tok "ot" (w ++ String.ofList spaces ++ "::")
        xs := after.drop (spaces.length + 2)
      else if l == "rust" && after.head? == some '!' then
        acc := acc ++ tok "pp" (w ++ "!")
        xs := after.tail
      else
        let cls := wordClass l w prev (next == '(') (next == ':' || next == '=')
        acc := acc ++ tok cls w
        xs := after
      prev := w
    else
      let three := String.ofList (xs.take 3)
      let sym := if operators.contains three then three
        else if operators.contains two || (l == "python" && two == "//") then two
        else String.singleton c
      acc := acc ++ tok (opClass l sym) sym
      xs := xs.drop sym.length
      prev := sym
  return (acc,mode)

private def attrName (k : String) : String :=
  if k.startsWith "data-" || k.startsWith "aria-" ||
      member k "title style lang role dir hidden tabindex accesskey contenteditable draggable spellcheck translate" then k
  else "data-" ++ k

private def header (a : J) (ident l : String) (numbered : Bool) (start : Nat) : String := Id.run do
  let mut out := "<div class=\"sourceCode\" id=\"" ++ ident ++ "\""
  for (k,v) in a.kvs do
    let name := attrName k
    if name.toList.all (fun x => identChar x || "-.:".contains x) then
      out := out ++ " " ++ name ++ "=\"" ++ esc v ++ "\""
  out := out ++ "><pre"
  let classes := if numbered then "numberSource" :: a.classes else a.classes
  let style := if start == 1 then "" else
    " style=\"counter-reset: source-line " ++ toString (Int.ofNat start - 1) ++ ";\""
  let next := "class=\"sourceCode " ++ esc (String.intercalate " " classes) ++
    "\"><code class=\"sourceCode " ++ l ++ "\"" ++ style ++ ">"
  return out ++ " " ++ next

/-- Render a recognized syntax as a sourceCode block; the caller owns fallback
    rendering, block numbering and stylesheet selection. -/
def render (o : Opt) (idx : Nat) (a : J) (code : String) : Option String := do
  let l ← a.classes.findSome? language
  let numbered := a.classes.any fun x => member x "numberLines number-lines number"
  let start := ((a.kvs.lookup "startFrom").bind String.toNat?).getD 1
  let ident := esc (o.get "id-prefix" ++ (if a.ident == "" then "cb" ++ toString idx else a.ident))
  let hdr := header a ident l numbered start
  let mut out := ""
  let mut n := start
  let mut mode : Mode := ("","")
  let extra := if numbered then "" else " aria-hidden=\"true\" tabindex=\"-1\""
  let rows := code.splitOn "\n"
  for row in (if code == "" || code.endsWith "\n" then rows.dropLast else rows) do
    let name := ident ++ "-" ++ toString n
    let (body,m) := line l row mode
    if n != start then out := out.push '\n'
    out := out ++ "<span id=\"" ++ name ++ "\"><a href=\"#" ++ name ++ "\"" ++ extra ++
      "></a>" ++ body ++ "</span>"
    mode := m
    n := n + 1
  out := out ++ "</code></pre></div>"
  if o.wrap == "auto" && (splitOnce "<code" hdr).1.length + 12 > o.columns then
    return hdr.replace "><pre class=" "><pre\nclass=" ++ out
  return hdr ++ out

-- Share the lexical pass with the TeX backend.
private def latexToken (cls value : String) : String := Id.run do
  if value == "" then return ""
  let names := words "Normal Keyword DataType DecVal BaseN Float Constant Char SpecialChar String VerbatimString SpecialString Import Comment Documentation Annotation CommentVar Other Function Variable ControlFlow Operator BuiltIn Extension Preprocessor Attribute RegionMarker Information Warning Alert Error"
  let codes := words "no kw dt dv bn fl cn ch sc st vs ss im co do an cv ot fu va cf op bu ex pp at re in wa al er"
  let name := names[codes.idxOf cls]?.getD "Normal"
  let v := ((((value.replace "&quot;" "\"").replace "&#39;" "'").replace "&lt;" "<").replace "&gt;" ">").replace "&amp;" "&"
  if name == "Normal" && trim v == "" then return v
  let mut s := ""
  for c in v.toList do
    s := s ++ match c with
      | '#' | '%' | '$' | '&' | '{' | '}' | '_' => "\\" ++ String.singleton c
      | '\\' => "\\textbackslash{}"
      | '-' => "{-}"
      | '\'' => "\\textquotesingle{}"
      | '^' => "\\^{}"
      | '~' => "\\textasciitilde{}"
      | _ => String.singleton c
  return "\\" ++ name ++ "Tok{" ++ s ++ "}"

def latex (a : J) (code : String) : Option String := do
  let l ← a.classes.findSome? language
  let mut mode : Mode := ("","")
  let mut out := "\\begin{Shaded}\n\\begin{Highlighting}[]\n"
  for row in code.splitOn "\n" do
    let (s,m) := line l row mode
    mode := m
    let xs := s.splitOn "<span class=\""
    out := out ++ latexToken "" (xs.headD "")
    for t in xs.drop 1 do
      let (key,x) := splitOnce "\">" t
      let (v,tail) := splitOnce "</span>" x
      out := out ++ latexToken key v ++ latexToken "" tail
    out := out ++ "\n"
  return out ++ "\\end{Highlighting}\n\\end{Shaded}"

end Quill.Highlight

import Ty.Types
import Ty.Lex
import Ty.Serialize
import Ty.Formats
import Ty.Eval
import Ty.Meta
import Ty.Builtins
namespace Ty.Document
open Ty.Types
open Ty.Lex
open Ty.Serialize

def inputName (c : Config) :=
  if c.cmd == "eval" then c.get "in" else c.pos.headD ""

def norm (path : String) := if path == "/work" then "" else Ty.Formats.normalize (path.dropPrefix "/work/").toString
def displayPath (path : String) := if path == "-" then "<stdin>" else norm path
def dirOf (path : String) := String.intercalate "/" ((norm path).splitOn "/").dropLast

def resolve (c : Config) (path p : String) :=
  let root := c.get "root" (dirOf (inputName c))
  norm ((if p.startsWith "/" then root else dirOf path) ++ "/" ++ p)

def outside (c : Config) (path ref : String) : Bool := Id.run do
  let root := norm (c.get "root" (dirOf (inputName c)))
  let relative := fun (s : String) => ((s.splitOn "/").filter (!·.isEmpty)).length
  let mut depth := if ref.startsWith "/" then 0 else relative (dirOf path) - relative root
  for part in ref.splitOn "/" do
    if part == ".." then
      if depth == 0 then return true
      depth := depth - 1
    else if part != "." && part != "" then depth := depth+1
  return false

def fileRefs (s : String) : Pairs := Id.run do
  let strings := s.splitOn "\""
  let mut refs := []
  for (pre,p) in strings.zip strings.tail, i in [:strings.length] do
    if i%2 != 0 || p.isEmpty || p.startsWith "@" || p.contains '\n' then continue
    let mark := pre.trimAsciiEnd.toString
    for id in ["include","import","read(","image(","csv(","json(","yaml(","toml(","xml(","bibliography(","cbor("] do
      if mark.endsWith id then refs := (id,p)::refs
  return refs.reverse

def dependencies (c : Config) (path s : String) : List String :=
  if !(path.endsWith ".typ" || path == inputName c) then []
  else ((fileRefs s).filterMap fun (_,p) =>
    let q := resolve c path p
    if outside c path p || q == "-" || q.isEmpty then none else some q).eraseDups

def short (c : Config) := c.get "diagnostic-format" == "short"
def color (c : Config) := c.get "color" == "always"

def title (c : Config) (msg : String) (warning : Bool := false) : String :=
  let name := if warning then "warning" else "error"
  if color c then "\x1b[0m\x1b[1m\x1b[38;5;" ++ (if warning then "11" else "9") ++ "m" ++ name ++ "\x1b[0m\x1b[1m: " ++ msg ++ "\x1b[0m"
  else name ++ ": " ++ msg

def basic (c : Config) (msg : String) (warning : Bool := false) :=
  let lines := msg.splitOn "\n"
  title c (lines.headD "") warning ++ "\n" ++
  (if short c then "" else String.join (lines.tail.map (· ++ "\n")) ++ "\n")

def locateErr (c : Config) (path row : String) (line col len : Nat)
    (msg : String) (warning := false) : String := Id.run do
  let l := toString line
  let loc := displayPath path ++ ":" ++ l ++ ":" ++ toString col
  let msgLines := msg.splitOn "\n"
  let head := title c (msgLines.headD "") warning
  if short c then return loc ++ ": " ++ head ++ "\n"
  let paint := fun (code text : String) =>
    if color c && !text.isEmpty then "\x1b[0m\x1b[" ++ code ++ "m" ++ text ++ "\x1b[0m" else text
  let blue := paint "34"
  let red := paint (if warning then "33" else "31")
  let pad := repeatStr (1+l.length) " "
  let bar := pad ++ blue "│"
  let display := (row.take col).toString ++ red ((row.drop col).take len).toString ++ (row.drop (col+len)).toString
  let hints := if msgLines.tail.isEmpty then "" else bar ++ "\n" ++
    String.join (msgLines.tail.map fun h => " " ++ h ++ "\n")
  return head ++ "\n" ++ pad ++ blue "┌─" ++ " " ++ loc ++ "\n" ++ bar ++ "\n" ++
    blue l ++ " " ++ blue "│" ++ " " ++ display ++ "\n" ++ bar ++ repeatStr (col+1) " " ++
    red (repeatStr (max 1 len) "^") ++ "\n" ++ hints ++ "\n"

def offset (s t : String) := ((s.splitOn t).headD "").length
def errorAt (c : Config) (path row : String) (line start : Nat) (code msg : String) : String := Id.run do
  let atSpan := fun (index len : Nat) => locateErr c path row line index len msg
  let sub := fun (snippet : String) => atSpan (start+offset code snippet) snippet.length
  if msg.startsWith "unknown variable: " then
    let k := (((msg.splitOn "\n").headD "").drop 18).toString
    return sub k
  if msg == "unclosed delimiter" then
    let mut stack := []
    for x in code.toList, i in [:code.length] do
      if "([{".toList.contains x then stack := i :: stack
      else if ")]}".toList.contains x then stack := stack.tail
    return atSpan (start+stack.headD 0) 1
  if msg == "expected expression" then return atSpan (start+code.trimAsciiEnd.toString.length) 1
  if msg.startsWith "expected function" then return sub ((code.splitOn "(").headD "")
  if msg.startsWith "dictionary does not contain key" && !code.contains ".at(" then
    let k := (msg.splitOn "\"")[1]?.getD ""
    return sub k
  if msg.contains " has no method " then return sub ((msg.splitOn "`")[1]?.getD "")
  if msg.startsWith "cannot " then
    let snip := if code.startsWith "let " then (String.intercalate "=" (code.splitOn "=").tail).trimAscii.toString else code
    return sub (if isGrp snip && snip.endsWith ")" then inner snip else snip)
  return atSpan start code.length

def readCode (s : String) : String := Id.run do
  let name := String.ofList (s.toList.takeWhile idMore)
  if ["let","set","for","if","show","import","include","while","context"].contains name then
    return ((s.splitOn ";").headD "").trimAsciiEnd.toString
  let mut code := name
  let mut rest := s.toList.drop name.length
  for _ in [:s.length] do
    let c::tail := rest | break
    if c == '.' && ident (tail.headD ' ') then
      let f := tail.takeWhile idMore
      code := code ++ "." ++ String.ofList f
      rest := tail.drop f.length
    else if "({[\"".toList.contains c then
      match readGroup tail c with
      | .ok (g,r) =>
        code := code ++ g
        rest := r
      | .error _ => return s
    else break
  return code

structure Doc where
  source : String := ""
  env : Fields := []
  warnings : String := ""
  error : String := ""
  deriving Inhabited

def checkCode (ctx : Context) (env : Fields) (code : String) : Except String Fields := do
  if code.isEmpty then throw "expected expression"
  if code.startsWith "show" || code.startsWith "include" || code.startsWith "import" then return env
  if code.startsWith "set " then
    let name := String.ofList (((code.drop 4).toString.trimAsciiStart.toString).toList.takeWhile idMore)
    if !name.isEmpty && !(name.contains '.') && !code.contains "." then
      let _ ← Builtins.variableVal ctx name
      pure ()
    return env
  if code.startsWith "let " then
    let ts ← lex code
    return ← Ty.Eval.bindLet (Ty.Eval.evaluate ctx 240) env ts.tail
  if ["if ","for ","while ","context "].any (code.startsWith ·) then return env
  let _ ← Ty.Eval.run ctx env code
  return env

def settingError (row : String) : Option (String × String) := Id.run do
  let page := row.contains "#set page("
  let text := row.contains "#set text("
  if !page && !text then return none
  for k in (if page then ["width","height"] else ["size"]) do
    let some raw := (row.splitOn (k ++ ":"))[1]? | continue
    let top := ((raw.splitOn ")").headD "").splitOn ","
    let atom := (top.headD "").trimAscii.toString
    if atom.isEmpty then continue
    let expected := if page then "length or auto" else "length"
    if atom.startsWith "\"" && atom.endsWith "\"" then
      return some (atom,"expected " ++ expected ++ ", found string")
    if atom.toInt?.isSome then
      return some (atom,"expected " ++ expected ++ ", found integer\n = hint: a length needs a unit - did you mean " ++ atom ++ "pt?")
    if ["true","false","none"].contains atom then
      return some (atom,"expected " ++ expected ++ ", found " ++ (if atom == "none" then "none" else "boolean"))
  if page && row.contains "#set page(\"" then
    let atom := quote ((row.splitOn "\"")[1]?.getD "")
    return some (atom,"unexpected argument")
  return none

def handleLine (ctx : Context) (path row : String) (line : Nat) (doc : Doc) : Doc := Id.run do
  let c := ctx.cfg
  let mut d := doc
  if row.trimAsciiStart.toString.startsWith "//" || row.startsWith "\x60" then return d
  let fail := fun (start len : Nat) (msg : String) => locateErr c path row line start len msg
  if let some (token,msg) := settingError row then
    return {d with error := fail (offset row token) token.length msg}
  if row.contains "#import \"@" || row.contains "#include \"@" then
    let spec := (row.splitOn "\"")[1]?.getD ""
    return {d with error := fail (offset row (quote spec)) (spec.length+2) (Ty.Meta.initError spec)}
  if row.contains "@" && !row.contains "#" && !row.contains "`" && !doc.source.contains "bibliography(" then
    let before := (row.splitOn "@").headD ""
    let ref := String.ofList (((row.drop (before.length+1)).toString.toList).takeWhile fun x => idMore x || x == ':')
    if (before.isEmpty || before.toList.getLast?.any Char.isWhitespace) && !ref.isEmpty && !doc.source.contains ("<"++ref++">") then
      return {d with error := fail before.length (ref.length+1) ("label `<" ++ ref ++ ">` does not exist in the document")}
  for (id,p) in fileRefs row do
    if outside c path p then
      let q := quote p
      let msg := "path `" ++ q ++ "` would escape the project root\n = hint: cannot access files outside of the project sandbox\n = hint: you can adjust the project root with the `--root` argument"
      return {d with error := fail (offset row q) q.length msg}
    let key := resolve c path p
    if (ctx.files.lookup key).isNone then
      let q := quote p
      let e := fail (offset row q) q.length ("file not found (searched at /work/" ++ key ++ ")")
      return {d with error := e}
    if id == "import" then
      let moduleText := (ctx.files.lookup key).getD ""
      for l in moduleText.splitOn "\n" do
        if l.startsWith "#let " then
          if let .ok frame := checkCode ctx d.env (l.drop 1).toString then d := {d with env := frame}
  if row.contains "font:" && row.contains "\"" then
    let font := (((row.splitOn "font:")[1]?.getD "").splitOn "\"")[1]?.getD ""
    if !font.isEmpty && !(Ty.Meta.fontFamilies.any fun p => p.1.toLower == font.toLower) then
      let w := locateErr c path row line (offset row (quote font)) (font.length+2) ("unknown font family: " ++ font.toLower) true
      d := {d with warnings := d.warnings ++ w}
  if !row.contains '#' && !row.contains "\x60" then
    for ch in ["$","*"] do
      if (row.splitOn ch).length % 2 == 0 && !row.contains ("\\"++ch) then
        return {d with error := fail (offset row ch) 1 "unclosed delimiter"}
  let mut rest := row
  for _ in [:row.length] do
    if !rest.contains '#' then break
    let before := (rest.splitOn "#").headD ""
    if before.contains "//" || before.contains "\x60" then break
    rest := (rest.drop (before.length+1)).toString
    if before.endsWith "\\" then continue
    let col := row.length - rest.length
    let code := readCode rest
    rest := (rest.drop code.length).toString
    if code.startsWith "let =" || code.startsWith "let  =" || code == "let" then
      return {d with error := fail (col+3) 1 "expected pattern"}
    match checkCode ctx d.env code with
    | .ok frame => d := {d with env := frame}
    | .error msg =>
      if msg == "unclosed delimiter" && doc.source.contains (row ++ "\n") &&
          ((doc.source.splitOn (row ++ "\n"))[1]?.getD "").toList.any (fun ch => ")]}".contains ch) then continue
      if (msg.startsWith "unknown variable" && (code.startsWith "figure(" || code.startsWith "table(" || code.startsWith "align(")) ||
          msg == "invalid arguments" || msg.startsWith "expected semicolon" then continue
      return {d with error := errorAt c path row line col code msg}
  return d

def prepare (ctx : Context) (path source : String) : Doc := Id.run do
  let mut doc : Doc := {source}
  for row in (source.replace "\r\n" "\n").splitOn "\n", i in [:source.length+1] do
    doc := handleLine ctx path row (i+1) doc
    if !doc.error.isEmpty then return doc
  let mut expanded := source
  for _ in [:8] do
    let mut changed := false
    for (id,p) in fileRefs expanded do
      if id != "include" then continue
      if let some s := ctx.files.lookup (resolve ctx.cfg path p) then
        if s.contains ("#include " ++ quote p) || expanded.length > 2000000 then break
        expanded := expanded.replace ("#include " ++ quote p) s
        changed := true
    if !changed then break
  return {doc with source := expanded}


end Ty.Document

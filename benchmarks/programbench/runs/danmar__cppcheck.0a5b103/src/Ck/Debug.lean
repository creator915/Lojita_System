import Ck.Base
import Ck.Lint
import Ck.Pre
import Ck.Format
import Ck.Catalog
namespace Ck.Debug
open Ck.Base Ck.Lint Ck.Format

def display (o : Opts) (p : String) (cfg : Config) (valid : Bool) : String := Id.run do
  let normal := o.has "debug" || o.has "debug-normal"
  let flow := normal || o.has "debug-valueflow"
  let tokens := normal || o.has "debug-simplified"
  let ast := o.has "debug-ast"
  if !(tokens || flow || ast) || cfg.tokens.isEmpty then return ""
  let a := cfg.tokens.toArray
  let mut text := ""
  let mut values := ""
  let mut tree := ""
  let mut line := 0
  let mut vline := 0
  let mut names : List (String × Nat) := []
  let mut consts := []
  for t in cfg.tokens, i in [:a.size] do
    let w := t.s
    let n := word a (i+1)
    let last := prev a i
    let newVar := valid && ident w && primitive last && !primitive w && n != "("
    if newVar then names := (w,names.length+1) :: names
    let varName := match names.lookup w with
      | some id => w ++ "@var" ++ toString id
      | none => w
    let label := if newVar && n == "=" then varName ++ " ; " ++ varName
      else if ["+","-","/","*","%"].contains w && ident last && (names.lookup last).isSome then
        w ++ "@exprUNIQUE"
      else varName
    if line != t.line then
      text := text ++ "\n" ++ toString t.line ++ ":"
      line := t.line
    text := text ++ " " ++ label
    if !valid then continue
    if (w == "return" || w == "=") && !n.isEmpty && n != ";" then
      tree := tree ++ "[" ++ p ++ ":" ++ toString t.line ++ "]\n" ++ w ++ " 'signed int'\n" ++
        (if w == "=" then "|-" ++ last ++ " 'signed int'\n" else "") ++
        "`-" ++ n ++ " 'signed int'\n\n"
    if w == "=" then
      consts := consts.filter fun (name,_) => name != last
      if n.toInt?.isSome then consts := (last,n) :: consts
    let val := if w.toInt?.isSome then some w
      else if w == "=" && n.toInt?.isSome then some n
      else if n == "=" then none else consts.lookup w
    if let some v := val then
      if vline != t.line then
        if values.isEmpty then values := "File " ++ p ++ "\n"
        values := values ++ "Line " ++ toString t.line ++ "\n"
        vline := t.line
      values := values ++ "  " ++ w ++ " always " ++ v ++ "\n"
  return (if tokens then "\n\n##file " ++ p ++ text ++ "\n\n" else "") ++
    (if ast then "\n\n##AST\n" ++ tree else "") ++
    (if flow then "\n\n##Value flow\n" ++ values else "")

def platform (o : Opts) : String :=
  let name := o.val "platform" "native"
  let win := name.startsWith "win"
  let small := name.contains "32"
  let bits := if small then "32" else "64"
  "  <platform name=\"" ++ esc name ++ "\" char_bit=\"8\" short_bit=\"16\" int_bit=\"32\" long_bit=\"" ++
    (if win then "32" else bits) ++ "\" long_long_bit=\"64\" float_bit=\"32\" double_bit=\"64\" long_double_bit=\"" ++
    (if win then "64" else "128") ++ "\" pointer_bit=\"" ++ bits ++ "\" wchar_t_bit=\"" ++
    (if win then "16" else "32") ++ "\" size_t_bit=\"" ++ bits ++ "\"/>\n"

def coord (t : Tok) : String :=
  " linenr=\"" ++ toString t.line ++ "\" column=\"" ++ toString t.col ++ "\" str=\"" ++ esc t.s ++ "\""

def prop (k v : String) := Catalog.xmlAttr k (esc v)
def tokId (i : Nat) := "t" ++ toString (i+1)

-- Stable, local identifiers instead of process addresses.
def dumpConfig (o : Opts) (path : String) (cfg : Config) : String := Id.run do
  if cfg.tokens.isEmpty then return ""
  let a := cfg.tokens.toArray
  let x := indexTokens path a
  let fs := functions a x
  let std := o.val "std"
  let c := if std.contains "++" || std == "" then "c2y" else std
  let cpp := if std.contains "++" then std else "c++26"
  let mut s := "<dump cfg=\"" ++ esc cfg.label ++ "\">\n  <standards>\n    <c version=\"" ++ c ++
    "\"/>\n    <cpp version=\"" ++ cpp ++ "\"/>\n  </standards>\n  <directivelist>\n  </directivelist>\n  <tokenlist>\n"
  let mut values := ""
  for t in cfg.tokens, i in [:a.size] do
    let funScope := fs.find? fun f => f.body ≤ i && i ≤ f.stop
    let scope := funScope.map (fun f => "s" ++ toString f.body) |>.getD "global"
    let mut atts := prop "id" (tokId i) ++ prop "file" t.file ++ coord t ++ prop "scope" scope
    if mate x i < a.size then atts := atts ++ prop "link" (tokId (mate x i))
    if ident t.s then atts := atts ++ prop "type" "name"
    if fs.any (·.name == i) then atts := atts ++ prop "function" ("f" ++ toString i)
    if t.s.toInt?.isSome then
      let v := "v" ++ toString i
      atts := atts ++ " type=\"number\" isInt=\"true\"" ++ prop "values" v
      values := values ++ "    <values id=\"" ++ v ++ "\">\n      <value intvalue=\"" ++ t.s ++
        "\" bound=\"Point\" known=\"true\" path=\"0\"/>\n    </values>\n"
    if t.s == "return" && i+1 < a.size then atts := atts ++ prop "astOperand1" (tokId (i+1))
    if prev a i == "return" then atts := atts ++ prop "astParent" (tokId (i-1))
    s := s ++ "    <token" ++ atts ++ "/>\n"
  s := s ++ "  </tokenlist>\n  <scopes>\n    <scope id=\"global\" type=\"Global\">\n      <functionList>\n"
  let mut rest := ""
  let mut vars := ""
  for f in fs do
    let id := "f" ++ toString f.name
    s := s ++ "        <function" ++ prop "id" id ++ prop "token" (tokId f.name) ++
      prop "tokenDef" (tokId f.name) ++ prop "name" (word a f.name) ++ " type=\"Function\" access=\"Public\"/>\n"
    rest := rest ++ "    <scope" ++ prop "id" ("s" ++ toString f.body) ++ " type=\"Function\"" ++
      prop "className" (word a f.name) ++ prop "bodyStart" (tokId f.body) ++ prop "bodyEnd" (tokId f.stop) ++
      " nestedIn=\"global\"" ++ prop "function" id ++ "/>\n"
    for loc in collectLocals a x f do
      vars := vars ++ "    <var" ++ prop "id" ("var" ++ toString loc.pos) ++
        prop "nameToken" (tokId loc.pos) ++ " access=\"Local\"/>\n"
  return s ++ "      </functionList>\n    </scope>\n" ++ rest ++ "  </scopes>\n  <variables>\n" ++ vars ++
    "  </variables>\n  <valueflow>\n" ++ values ++ "  </valueflow>\n</dump>\n"

def dump (o : Opts) (path src : String) (configs : List Config) : String :=
  let lang := o.val "language" (if path.endsWith ".c" then "c" else "cpp")
  let raw := (Pre.lex path src).flatten
  "<?xml version=\"1.0\"?>\n<dumps language=\"" ++ lang ++ "\">\n" ++ platform o ++
    "  <rawtokens>\n    <file index=\"0\" name=\"" ++ esc path ++ "\"/>\n" ++
    String.join (raw.map fun t => "    <tok fileIndex=\"0\"" ++ coord t ++ "/>\n") ++
    "  </rawtokens>\n  <suppressions>\n" ++
    String.join ((o.values "suppress").map fun s => "    <suppression errorId=\"" ++ esc s ++ "\"/>\n") ++
    "  </suppressions>\n" ++ String.join (configs.map (dumpConfig o path)) ++ "</dumps>\n"

end Ck.Debug

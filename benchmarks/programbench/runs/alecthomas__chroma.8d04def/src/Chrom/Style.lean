import Chrom.Types
import Chrom.Markup
namespace Chrom.Style
open Chrom.Types Chrom.Markup

def tokensMeta : List (String × String) := ("Background:bg PreWrapper:chroma Other:x Error:err CodeLine:cl LineLink:lnlinks LineTableTD:lntd LineTable:lntable LineHighlight:hl LineNumbersTable:lnt LineNumbers:ln Line:line Keyword:k KeywordConstant:kc KeywordDeclaration:kd KeywordNamespace:kn KeywordPseudo:kp KeywordReserved:kr KeywordType:kt Name:n NameAttribute:na NameClass:nc NameConstant:no NameDecorator:nd NameEntity:ni NameException:ne NameLabel:nl NameNamespace:nn NameOther:nx NameProperty:py NameTag:nt NameBuiltin:nb NameBuiltinPseudo:bp NameVariable:nv NameVariableClass:vc NameVariableGlobal:vg NameVariableInstance:vi NameVariableMagic:vm NameFunction:nf NameFunctionMagic:fm Literal:l LiteralDate:ld LiteralString:s LiteralStringAffix:sa LiteralStringBacktick:sb LiteralStringChar:sc LiteralStringDelimiter:dl LiteralStringDoc:sd LiteralStringDouble:s2 LiteralStringEscape:se LiteralStringHeredoc:sh LiteralStringInterpol:si LiteralStringOther:sx LiteralStringRegex:sr LiteralStringSingle:s1 LiteralStringSymbol:ss LiteralNumber:m LiteralNumberBin:mb LiteralNumberFloat:mf LiteralNumberHex:mh LiteralNumberInteger:mi LiteralNumberIntegerLong:il LiteralNumberOct:mo Operator:o OperatorWord:ow OperatorReserved:or Punctuation:p Comment:c CommentHashbang:ch CommentMultiline:cm CommentSingle:c1 CommentSpecial:cs CommentPreproc:cp CommentPreprocFile:cpf Generic:g GenericDeleted:gd GenericEmph:ge GenericError:gr GenericHeading:gh GenericInserted:gi GenericOutput:go GenericPrompt:gp GenericStrong:gs GenericSubheading:gu GenericTraceback:gt GenericUnderline:gl TextWhitespace:w".splitOn " ").filterMap fun d =>
  match d.splitOn ":" with | [a,b] => some (a,b) | _ => none

def canonical (s : String) : Option String :=
  ((tokensMeta ++ [("Text",""),("None",""),("Ignore",""),("TextSymbol",""),("TextPunctuation",""),
    ("NameKeyword",""),("NameOperator",""),("LiteralStringName",""),("LiteralStringAtom",""),
    ("LiteralStringBoolean",""),("LiteralNumberByte","")]).find? (fun x => x.1.toLower == s.toLower)).map Prod.fst

structure Paint where
  fg : String := ""
  bg : String := ""
  bold : String := ""
  italic : String := ""
  underline : String := ""
  isolated : Bool := false
  deriving Inhabited, Repr

def prefer (x y : String) := if x.isEmpty then y else x
def inheritPaint (p d : Paint) : Paint := if p.isolated then p else
  ⟨prefer p.fg d.fg, prefer p.bg d.bg, prefer p.bold d.bold, prefer p.italic d.italic,
   prefer p.underline d.underline,false⟩

def diff (p d : Paint) : Paint :=
  let minus := fun x y : String => if x == y then "" else x
  ⟨minus p.fg d.fg,minus p.bg d.bg,minus p.bold d.bold,minus p.italic d.italic,minus p.underline d.underline,p.isolated⟩

def declarations (p : Paint) : String := String.intercalate "; " <| [
    if p.fg.isEmpty then "" else "color: " ++ p.fg,
    if p.bg.isEmpty then "" else "background-color: " ++ p.bg,
    if p.bold == "y" then "font-weight: bold" else "",
    if p.italic == "y" then "font-style: italic" else "",
    if p.underline == "y" then "text-decoration: underline" else ""
  ].filter (!·.isEmpty)

def ansi : List (String × String) := [
  ("black","000000"),("red","ff0000"),("green","00ff00"),("yellow","ffff00"),("blue","0000ff"),
  ("fuchsia","ff00ff"),("turquoise","00ffff"),("white","ffffff"),("darkgray","555555"),("lightgray","e5e5e5"),
  ("darkred","7f0000"),("darkgreen","007f00"),("brown","7f7fe0"),("darkblue","00007f"),
  ("purple","7f007f"),("teal","007f7f")]

def parseColor (s : String) : Option String := Id.run do
  let w := (s.drop 1).toString
  if let some c := ansi.lookup (if w.startsWith "ansi" then (w.drop 4).toString else w) then return some ("#" ++ c)
  let digits := (s.drop 1).toString.toLower.toList
  if digits.isEmpty || !digits.all (fun c => (hexVal c).isSome) then return none
  let ds := if digits.length == 3 then digits.flatMap (fun c => [c,c]) else digits
  let n := (hexNat ds).getD 0
  if n >= 4294967295 then return none
  let neg := n >= 2147483648
  let v := if neg then 4294967296-n else n
  let digits' := (List.range 8).reverse.map (fun i => (v/16^i%16).digitChar)
  let trimmed := digits'.dropWhile (· == '0')
  return some ((if neg then "#-" else "#") ++ String.ofList (List.replicate (6-trimmed.length-(if neg then 1 else 0)) '0' ++ trimmed))

def readPaint (s : String) : Except String Paint := do
  let mut p : Paint := {}
  for k in (s.toList.map (fun c => if c.isWhitespace then ' ' else c) |> String.ofList).splitOn " " do
    match k with
    | "bold" => p := {p with bold := "y"}
    | "italic" => p := {p with italic := "y"}
    | "underline" => p := {p with underline := "y"}
    | "nobold" => p := {p with bold := "n"}
    | "noitalic" => p := {p with italic := "n"}
    | "nounderline" => p := {p with underline := "n"}
    | "inherit" => p := {p with isolated := false}
    | "noinherit" => p := {p with isolated := true}
    | "" | "bg:" | "border:" => pure ()
    | _ =>
      let (mode,x) := if k.startsWith "bg:#" then ("background ",(k.drop 3).toString)
        else if k.startsWith "border:#" then ("border ",(k.drop 7).toString) else ("",k)
      unless x.startsWith "#" do throw ("unknown style element \"" ++ k ++ "\"")
      let some v := parseColor x | throw ("invalid " ++ mode ++ "colour \"" ++ k ++ "\"")
      if mode == "" then p := {p with fg := v}
      if mode == "background " then p := {p with bg := v}
  return p

abbrev Entries := List (String × Paint)
def load (s : String) : Except String Entries := do
  let mut root := ""
  let mut entries : Entries := []
  for e in tokenize s do
    if e.ty == "bad" then throw e.name
    if e.ty == "start" then
      if root.isEmpty then
        root := e.name
        if let some (k,_) := e.attr.find? (fun (k,_) => k != "name") then throw ("unexpected attribute " ++ k)
        if (e.attr.lookup "name").getD "" == "" then throw "missing style name attribute"
      else
        unless e.name == "entry" do throw ("unexpected element " ++ e.name)
        if let some (k,_) := e.attr.find? (fun (k,_) => k != "style" && k != "type") then throw ("unexpected attribute " ++ k)
        let token := (e.attr.lookup "type").getD "Text"
        let some kind := canonical token | throw (token ++ " does not belong to TokenType values")
        let paint ← readPaint ((e.attr.lookup "style").getD "")
        entries := (kind,paint)::entries
    if e.ty == "end" && e.name == root then return entries
  throw "EOF"

def shade (color dflt : String) (f : Nat) : String :=
  let n := (hexNat (((prefer color dflt).drop 1).toString.toList)).getD 0
  let r := n/65536 % 256
  let g := n/256 % 256
  let b := n%256
  let dark := r+g+b < 3*128
  let tint := fun x => if dark then (x*(100-f)+255*f)/100 else x*(100-f)/100
  let rgb := [tint r, tint g, tint b]
  "#" ++ String.ofList (rgb.flatMap (fun x => [(x/16).digitChar, (x%16).digitChar]))

def cssLine (cls kind decl : String) := "/* " ++ kind ++ " */ " ++ cls ++ " { " ++ decl ++ " }\n"

def toCSS (entries : Entries) : String := Id.run do
  let get := fun k => (entries.lookup k).getD {}
  let bgRaw := get "Background"
  let txt := get "Text"
  let base := inheritPaint bgRaw txt
  let layers := ["LiteralNumberInteger","LiteralString","LiteralNumber","NameBuiltin","NameVariable","NameFunction","CommentPreproc","Keyword","Name","Literal","Operator","Comment","Generic","Text"]
  let lineProps := "white-space: pre; -webkit-user-select: none; user-select: none; margin-right: 0.4em; padding: 0 0.4em 0 0.4em;"
  let mut out := ""
  for (k,c) in tokensMeta do
    let defaultPaint : Paint := if k == "LineNumbers" || k == "LineNumbersTable" then
        {fg := shade bgRaw.fg "#ffffff" 50}
      else if k == "LineHighlight" then {bg := shade bgRaw.bg "#ffffff" 10} else {}
    let leaf := (entries.lookup k).getD defaultPaint
    let p := layers.foldl (fun acc g => if g != k && k.startsWith g then inheritPaint acc (get g) else acc) leaf
    let p := inheritPaint p (inheritPaint txt base)
    let d := declarations (diff p base)
    let more := match k with
      | "Background" => declarations base ++ ";"
      | "PreWrapper" => d ++ declarations base ++ "; -webkit-text-size-adjust: none;"
      | "LineNumbers" | "LineNumbersTable" => lineProps ++ d
      | "Line" => "display: flex;" ++ d
      | "LineLink" => "outline: none; text-decoration: none; color: inherit" ++ d
      | "LineTableTD" => "vertical-align: top; padding: 0; margin: 0; border: 0;" ++ d
      | "LineTable" => "border-spacing: 0; padding: 0; margin: 0; border: 0;" ++ d
      | _ => d
    if !more.isEmpty then
      out := out ++ cssLine (if k == "Background" || k == "PreWrapper" then "." ++ c else ".chroma ." ++ c) k more
  return out

def customCSS (s : String) := (load s).map toCSS

def validateRange (s : String) : Except String Unit := do
  if s.isEmpty then return
  for piece in s.splitOn "," do
    let ns := piece.splitOn ":"
    unless ns.length ≤ 2 do throw ("range should be N[:M], not \"" ++ piece ++ "\"")
    for (n,i) in ns.zipIdx do
      let raw := if n.startsWith "+" then (n.drop 1).toString else n
      let err := " value of range should be integer not \"" ++ n ++ "\": strconv.ParseInt: parsing \"" ++ n ++ "\": "
      let some v := raw.toInt? | throw ((if i == 0 then "min" else "max") ++ err ++ "invalid syntax")
      if v > 9223372036854775807 || v < -9223372036854775808 then
        throw ((if i == 0 then "min" else "max") ++ err ++ "value out of range")

def configure (o : Opts) : Except String Opts := do
  let fmt := if o.has "json" then "json" else if o.has "html" then "html" else if o.has "svg" then "svg" else o.formatter
  for (k,name) in [("html-highlight-style","LineHighlight"),("html-lines-style","LineNumbers")] do
    if let .error e := readPaint (o.get k "") then throw ("invalid entry for " ++ name ++ ": " ++ e)
  if fmt == "html" then validateRange (o.get "html-highlight" "")
  return {o with formatter := fmt}

end Chrom.Style

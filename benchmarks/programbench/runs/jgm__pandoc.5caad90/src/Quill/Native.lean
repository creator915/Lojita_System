import Quill.Types
namespace Quill.Native
open Quill.Types

-- Both directions use the same argument grammar. '[' prefixes a list type.
def auxSig : String → String × List String
  | "MetaString" => ("MetaValue", ["Text"])
  | "MetaBool" => ("MetaValue", ["Bool"])
  | "MetaList" => ("MetaValue", ["[MetaValue"])
  | "MetaInlines" => ("MetaValue", ["[Inline"])
  | "MetaBlocks" => ("MetaValue", ["[Block"])
  | "MetaMap" => ("MetaValue", ["Map"])
  | "SingleQuote" | "DoubleQuote" => ("QuoteType", [])
  | "InlineMath" | "DisplayMath" => ("MathType", [])
  | "AuthorInText" | "SuppressAuthor" | "NormalCitation" => ("Mode", [])
  | "DefaultStyle" | "Example" | "Decimal" | "LowerRoman" | "UpperRoman"
  | "LowerAlpha" | "UpperAlpha" => ("Style", [])
  | "DefaultDelim" | "Period" | "OneParen" | "TwoParens" => ("Delim", [])
  | "AlignLeft" | "AlignRight" | "AlignCenter" | "AlignDefault" => ("Align", [])
  | "ColWidthDefault" => ("Width", [])
  | "ColWidth" => ("Width", ["Double"])
  | "Caption" => ("Caption", ["Short","[Block"])
  | "TableHead" => ("TableHead", ["Attr","[Row"])
  | "TableBody" => ("TableBody", ["Attr","RowHeadColumns","[Row","[Row"])
  | "TableFoot" => ("TableFoot", ["Attr","[Row"])
  | "Row" => ("Row", ["Attr","[Cell"])
  | "Cell" => ("Cell", ["Attr","Align","RowSpan","ColSpan","[Block"])
  | "RowSpan" => ("RowSpan", ["Int"])
  | "ColSpan" => ("ColSpan", ["Int"])
  | "RowHeadColumns" => ("RowHeadColumns", ["Int"])
  | "Nothing" => ("Short", [])
  | "Just" => ("Short", ["[Inline"])
  | "fromList" => ("Map", ["[Entry"])
  | "Pandoc" => ("Doc", ["Meta","[Block"])
  | _ => ("", [])

def sigOf : String → String × List String
  | "Plain" | "Para" => ("Block", ["[Inline"])
  | "LineBlock" => ("Block", ["[[Inline"])
  | "CodeBlock" => ("Block", ["Attr","Text"])
  | "RawBlock" => ("Block", ["Format","Text"])
  | "BlockQuote" => ("Block", ["[Block"])
  | "OrderedList" => ("Block", ["ListAttrs","[[Block"])
  | "BulletList" => ("Block", ["[[Block"])
  | "DefinitionList" => ("Block", ["[Def"])
  | "Header" => ("Block", ["Int","Attr","[Inline"])
  | "HorizontalRule" | "Null" => ("Block", [])
  | "Div" => ("Block", ["Attr","[Block"])
  | "Figure" => ("Block", ["Attr","Caption","[Block"])
  | "Table" => ("Block", ["Attr","Caption","[Col","TableHead","[TableBody","TableFoot"])
  | "Str" => ("Inline", ["Text"])
  | "Emph" | "Underline" | "Strong" | "Strikeout" | "Superscript" | "Subscript"
  | "SmallCaps" => ("Inline", ["[Inline"])
  | "Quoted" => ("Inline", ["QuoteType","[Inline"])
  | "Cite" => ("Inline", ["[Citation","[Inline"])
  | "Code" => ("Inline", ["Attr","Text"])
  | "Space" | "SoftBreak" | "LineBreak" => ("Inline", [])
  | "Math" => ("Inline", ["MathType","Text"])
  | "RawInline" => ("Inline", ["Format","Text"])
  | "Link" | "Image" => ("Inline", ["Attr","[Inline","Pair"])
  | "Note" => ("Inline", ["[Block"])
  | "Span" => ("Inline", ["Attr","[Inline"])
  | s => auxSig s

def tupleOf : String → List String
  | "Attr" => ["Text","[Text","[Pair"]
  | "Pair" => ["Text","Text"]
  | "Entry" => ["Text","MetaValue"]
  | "Def" => ["[Inline","[[Block"]
  | "ListAttrs" => ["Int","Style","Delim"]
  | "Col" => ["Align","Width"]
  | _ => []

def recordOf : String → KV
  | "Meta" => [("unMeta","Map")]
  | "Citation" => [("citationId","Text"),("citationPrefix","[Inline"),
      ("citationSuffix","[Inline"),("citationMode","Mode"),
      ("citationNoteNum","Int"),("citationHash","Int")]
  | _ => []

def ctorOf (ty : String) (v : J) : String × List J :=
  match ty with
  | "Doc" => ("Pandoc",v.list)
  | "Short" => match v with | .null => ("Nothing",[]) | _ => ("Just",[v])
  | "Map" =>
    let fs := v.fields.mergeSort fun a b => a.1 <= b.1
    ("fromList", [.arr (fs.map fun (k,x) => .arr [.str k,x])])
  | "RowSpan" | "ColSpan" | "RowHeadColumns" => (ty,[v])
  | "Caption" | "TableHead" | "TableBody" | "TableFoot" | "Row" | "Cell" => (ty,v.list)
  | _ =>
    (v.t, match (sigOf v.t).2 with
      | [] => []
      | [_] => [v.c]
      | _ => v.c.list)

def pack (ty name : String) (xs : List J) : J :=
  match ty with
  | "Short" | "RowSpan" | "ColSpan" | "RowHeadColumns" => xs.headD .null
  | "Map" => .obj ((xs.headD .null).list.map fun x => ((x.idx 0).s,x.idx 1))
  | "Doc" | "Caption" | "TableHead" | "TableBody" | "TableFoot" | "Row" | "Cell" => .arr xs
  | _ => match xs with
    | [] => tag name
    | [x] => tag name x
    | _ => node name xs

-- A group may fit on one line; when it breaks, each child gets
-- its own independent layout choice at the new indentation.
structure Layout where
  flat : String
  render : Nat → Nat → String
  afterMark : Option (Nat → Nat → String) := none

def atom (s : String) : Layout := ⟨s,(fun _ _ => s),none⟩
def group (s : String) (broken : Nat → Nat → String) : Layout :=
  let fit := fun n w i => if s.length + i ≤ w && s.length + n ≤ (w*5+3)/6 then s else broken w i
  ⟨s,fit 0,some (fit 2)⟩
def line (i : Nat) := "\n" ++ rep i

def brackets (l r : String) (ds : List Layout) : Layout :=
  if ds.isEmpty then atom (l ++ r) else
  group (l ++ " " ++ String.intercalate " , " (ds.map (·.flat)) ++ " " ++ r)
    fun w i =>
      let nl := line i
      l ++ " " ++ String.intercalate (nl ++ ", ") (ds.map (fun d => (d.afterMark.getD d.render) w (i+2))) ++ nl ++ r

def app (name : String) (args : List Layout) (nested : Bool := false) : Layout :=
  if args.isEmpty then atom name else
  let s := String.intercalate " " (args.map (·.flat))
  let rest := group s fun w i =>
    String.intercalate (line i) (args.map fun a => a.render w i)
  if nested then
    group ("(" ++ name ++ " " ++ s ++ ")") fun w i =>
      "(" ++ name ++ line (i+3) ++ rest.render w (i+3) ++ ")"
  else group (name ++ " " ++ s) fun w i => name ++ line (i+2) ++ rest.render w (i+2)

def parens (d : Layout) : Layout :=
  ⟨"(" ++ d.flat ++ ")", (fun w i => "(" ++ d.render w (i+1) ++ ")"),none⟩

def ctrl := ["NUL","SOH","STX","ETX","EOT","ENQ","ACK","a","b","t","n","v","f","r",
             "SO","SI","DLE","DC1","DC2","DC3","DC4","NAK","SYN","ETB","CAN","EM",
             "SUB","ESC","FS","GS","RS","US"]

def quote (s : String) : String := Id.run do
  let mut out := "\""
  let mut decimal := false
  for c in s.toList do
    if decimal && c.isDigit then out := out ++ "\\&"
    decimal := c.toNat > 127
    out := if c == '"' || c == '\\' then (out.push '\\').push c
      else if c.toNat < 32 then out ++ "\\" ++ ctrl[c.toNat]?.getD ""
      else if c.toNat == 127 then out ++ "\\DEL"
      else if decimal then out ++ "\\" ++ toString c.toNat
      else out.push c
  return out.push '"'

def layout : Nat → Bool → String → J → Layout
  | 0, _, _, _ => atom "[]"
  | n+1, nested, ty, j =>
    let go := layout n
    match ty with
    | "Format" => atom ("(Format " ++ quote j.s ++ ")")
    | "Text" => atom (quote j.s)
    | "Bool" => atom (if j.s == "true" then "True" else "False")
    | "Double" | "Int" =>
      let s := if ty == "Double" && j.s.toNat?.isSome then j.s ++ ".0" else j.s
      if nested && s.startsWith "-" then parens (atom s) else atom s
    | "Meta" | "Citation" =>
      let fields := (recordOf ty).map fun (k,t) =>
        app (k ++ " =") [go false t (if ty == "Meta" then j else j.get k)]
      app ty [brackets "{" "}" fields]
    | _ =>
      if ty.startsWith "[" then brackets "[" "]" (j.list.map (go false (drop 1 ty)))
      else if !(tupleOf ty).isEmpty then
        brackets "(" ")" (((tupleOf ty).zip j.list).map fun (t,v) => go false t v)
      else
        let (name,vs) := ctorOf ty j
        let args := ((sigOf name).2.zip vs).map fun (t,v) => go true t v
        app name args nested

def write (o : Opt) (d : Doc) : String :=
  let bs := J.arr d.blocks
  let doc := if o.standalone then layout 512 false "Doc" (.arr [.obj d.metadata,bs])
             else layout 512 false "[Block" bs
  doc.render o.columns 0

-- Quoted tokens retain the leading quote as a discriminator.
def digitValue (c : Char) : Nat :=
  if c.isDigit then c.toNat - '0'.toNat
  else if 'a' ≤ c.toLower && c.toLower ≤ 'f' then c.toLower.toNat - 'a'.toNat + 10
  else 100

def escape (cs : List Char) : Option (String × List Char) := do
  let c :: rest := cs | none
  if c.isWhitespace then
    let '\\' :: more := rest.dropWhile Char.isWhitespace | none
    return ("",more)
  if c == '&' then return ("",rest)
  if ['\\','"','\''].contains c then return (String.singleton c,rest)
  if c == '^' then
    let h :: tail := rest | none
    guard ('@' ≤ h && h ≤ '_')
    return (String.singleton (Char.ofNat (h.toNat - 64)),tail)
  if c.isDigit || c == 'x' || c == 'o' then
    let (base,xs) := if c == 'x' then (16,rest) else if c == 'o' then (8,rest) else (10,cs)
    let ds := xs.takeWhile (fun d => digitValue d < base)
    guard (!ds.isEmpty)
    let v := ds.foldl (fun a d => a*base + digitValue d) 0
    guard (v ≤ 1114111 && (v < 55296 || v ≥ 57344))
    return (String.singleton (Char.ofNat v),xs.drop ds.length)
  for (name,num) in (ctrl.zipIdx.reverse ++ [("DEL",127)]) do
    if cs.take name.length == name.toList then
      return (String.singleton (Char.ofNat num),cs.drop name.length)
  none

def readText : Nat → List Char → String → Option (String × List Char)
  | _+1, '"' :: cs, acc => some (acc,cs)
  | n+1, '\\' :: cs, acc => do
    let (s,rest) ← escape cs
    readText n rest (acc ++ s)
  | n+1, c :: cs, acc => readText n cs (acc.push c)
  | _, _, _ => none

def delim (c : Char) : Bool := c.isWhitespace || "[](){},=\"".contains c

def tokenize : Nat → List Char → List String → Option (List String)
  | _, [], acc => some acc.reverse
  | 0, _, _ => none
  | n+1, c :: cs, acc => do
    if c.isWhitespace then tokenize n cs acc
    else if c == '"' then
      let (s,rest) ← readText n cs "\""
      tokenize n rest (s :: acc)
    else if delim c then tokenize n cs (String.singleton c :: acc)
    else
      let xs := cs.takeWhile (fun d => !delim d)
      tokenize n (cs.drop xs.length) (String.ofList (c::xs) :: acc)

abbrev Tokens := List String
abbrev Parser := Tokens → Option (J × Tokens)

def parseItems (one : Parser) : Nat → Tokens → List J → Option (J × Tokens)
  | 0, _, _ => none
  | n+1, ts, acc => do
    let (j,next) ← one ts
    match next with
    | "]" :: rest => return (.arr (j::acc).reverse,rest)
    | "," :: rest => parseItems one n rest (j::acc)
    | _ => none

def expect (s : String) (ts : Tokens) : Option Tokens := do
  let h :: tail := ts | none
  guard (s == h)
  return tail

def parseArgs (one : String → Parser) (types : List String) (comma : Bool)
    (ts : Tokens) : Option (List J × Tokens) := do
  let mut rest := ts
  let mut acc := []
  for t in types do
    if comma && !acc.isEmpty then rest ← expect "," rest
    let (v,rs) ← one t rest
    acc := v::acc
    rest := rs
  return (acc.reverse,rest)

def parseRecord (one : String → Parser) (ty : String) (ts : Tokens) :
    Option (J × Tokens) := do
  let mut rest ← expect "{" ts
  let mut acc : Meta := []
  for (key,t) in recordOf ty do
    if !acc.isEmpty then rest ← expect "," rest
    rest ← expect key rest
    rest ← expect "=" rest
    let (v,rs) ← one t rest
    acc := (key,v)::acc
    rest := rs
  rest ← expect "}" rest
  let r := J.obj acc.reverse
  return (if ty == "Meta" then r.get "unMeta" else r,rest)

def parse : Nat → String → Parser
  | 0, _, _ => none
  | _+1, _, [] => none
  | n+1, ty, h::tail => do
    let one := parse n
    if h == "(" then
      let args := tupleOf ty
      if args.isEmpty || tail.head? == some "(" then
        let (v,rs) ← one ty tail
        return (v,← expect ")" rs)
      let (vs,rs) ← parseArgs one args true tail
      return (.arr vs,← expect ")" rs)
    if ty.startsWith "[" then
      guard (h == "[")
      if let "]" :: rs := tail then return (.arr [],rs)
      return ← parseItems (one (drop 1 ty)) n tail []
    match ty with
    | "Format" => if h == "Format" then one "Text" tail else one "Text" (h::tail)
    | "Text" =>
      guard (h.startsWith "\"")
      return (.str (drop 1 h),tail)
    | "Bool" =>
      guard (h == "True" || h == "False")
      return (.bool (h == "True"),tail)
    | "Int" =>
      if let some v := h.toNat? then return (.num v,tail)
      guard (h.toInt?.isSome)
      return (.decimal h,tail)
    | "Double" =>
      guard (h.toList.any Char.isDigit && h.toList.all (fun c => c.isDigit || ".eE+-".contains c))
      return (.decimal h,tail)
    | "Meta" | "Citation" =>
      guard (h == ty)
      if tail.head? == some "{" then return ← parseRecord one ty tail
      let fs := recordOf ty
      let (vs,rs) ← parseArgs one (fs.map Prod.snd) false tail
      if ty == "Meta" then return (vs.headD .null,rs)
      return (.obj ((fs.map Prod.fst).zip vs),rs)
    | _ =>
      let (result,args) := sigOf h
      guard (ty == result)
      let (vs,rs) ← parseArgs one args false tail
      return (pack ty h vs,rs)

def read (s : String) : Option Doc := do
  let ts ← tokenize (s.length+1) s.toList []
  let p := parse (ts.length+2)
  if let some (v,[]) := p "Doc" ts then
    return { metadata := (v.idx 0).fields, blocks := (v.idx 1).list }
  if let some (v,[]) := p "[Block" ts then return { blocks := v.list }
  if let some (v,[]) := p "Block" ts then return { blocks := [v] }
  if let some (v,[]) := p "[Inline" ts then return { blocks := [tag "Plain" v] }
  if let some (v,[]) := p "Inline" ts then return { blocks := [node "Plain" [v]] }
  none

end Quill.Native

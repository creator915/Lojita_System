import Quill.Types
namespace Quill.Read
open Quill.Types

-- Character references are decoded only after separating text and attributes.
private def entityNames : KV :=
  [("amp","&"),("lt","<"),("gt",">"),("quot","\""),("apos","'"),
   ("AMP","&"),("LT","<"),("GT",">"),("QUOT","\""),
   ("ndash","–"),("mdash","—"),("hellip","…"),("laquo","«"),("raquo","»"),
   ("lsquo","‘"),("rsquo","’"),("sbquo","‚"),("ldquo","“"),("rdquo","”"),
   ("bdquo","„"),("euro","€"),("bull","•"),("trade","™"),("minus","−"),
   ("thinsp"," "),("ensp"," "),("emsp"," "),("zwnj","‌"),("zwj","‍"),
   ("lrm","‎"),("rlm","‏"),("larr","←"),("rarr","→"),("uarr","↑"),("darr","↓"),
   ("harr","↔"),("rArr","⇒"),("hArr","⇔"),("dagger","†"),("Dagger","‡"),
   ("prime","′"),("Prime","″"),("frasl","⁄"),("radic","√"),("infin","∞"),
   ("asymp","≈"),("ne","≠"),("le","≤"),("ge","≥"),("equiv","≡"),("sum","∑"),
   ("prod","∏"),("int","∫"),("isin","∈"),("notin","∉"),("hearts","♥"),
   ("clubs","♣"),("diams","♦"),("spades","♠"),("oelig","œ"),("OElig","Œ"),
   ("scaron","š"),("Scaron","Š"),("Yuml","Ÿ"),("NewLine","\n"),("Tab","\t")]

private def latin := words
  ("nbsp iexcl cent pound curren yen brvbar sect uml copy ordf laquo not shy reg macr " ++
   "deg plusmn sup2 sup3 acute micro para middot cedil sup1 ordm raquo frac14 frac12 frac34 iquest " ++
   "Agrave Aacute Acirc Atilde Auml Aring AElig Ccedil Egrave Eacute Ecirc Euml Igrave Iacute Icirc Iuml " ++
   "ETH Ntilde Ograve Oacute Ocirc Otilde Ouml times Oslash Ugrave Uacute Ucirc Uuml Yacute THORN szlig " ++
   "agrave aacute acirc atilde auml aring aelig ccedil egrave eacute ecirc euml igrave iacute icirc iuml " ++
   "eth ntilde ograve oacute ocirc otilde ouml divide oslash ugrave uacute ucirc uuml yacute thorn yuml")

private def greek := words
  "alpha beta gamma delta epsilon zeta eta theta iota kappa lambda mu nu xi omicron pi rho sigmaf sigma tau upsilon phi chi psi omega"

private def decodeOne (x : String) : String := Id.run do
  if let some v := entityNames.lookup x then return v
  let mut n := 0
  if x.toLower.startsWith "#x" then
    for c in (drop 2 x).toLower.toList do
      if 'a' ≤ c && c ≤ 'f' then n := n*16+c.toNat-87
      else if c.isDigit then n := n*16+c.toNat-48
      else return "&" ++ x ++ ";"
  else if x.startsWith "#" then n := ((drop 1 x).toNat?).getD 0
  else if latin.contains x then n := 160 + latin.idxOf x
  else if greek.contains x.toLower then
    n := (if x == x.toLower then 945 else 913) + greek.idxOf x.toLower
  else return "&" ++ x ++ ";"
  return if n == 0 || n > 0x10ffff || (n >= 0xd800 && n <= 0xdfff) then "�"
         else String.singleton (Char.ofNat n)

private def decode (s : String) : String :=
  if !s.contains '&' then s else
  match s.splitOn "&" with
  | [] => ""
  | h :: rest => h ++ String.join (rest.map fun p =>
    let k := (take 33 p).toList.takeWhile (fun c => c.isAlphanum || c == '#')
    let after := drop k.length p
    if !k.isEmpty && after.startsWith ";" then decodeOne (String.ofList k) ++ drop 1 after
    else if ["amp","lt","gt","quot","nbsp","copy","reg"].contains (String.ofList k) &&
            !after.startsWith "=" then decodeOne (String.ofList k) ++ after
    else "&" ++ p)

private def ws (c : Char) : Bool := c.isWhitespace || c.toNat == 12

private def attrsAux : Nat → List Char → KV → KV
  | 0, _, acc => acc.reverse
  | fuel+1, xs, acc =>
    let src := xs.dropWhile (fun c => ws c || c == '/')
    let key := src.takeWhile (fun c => !ws c && c != '=' && c != '/')
    if key.isEmpty then acc.reverse else
    let k := (String.ofList key).toLower
    match (src.drop key.length).dropWhile ws with
    | '=' :: more =>
      let (v,r) := match more.dropWhile ws with
        | q :: tail =>
          if q == '"' || q == '\'' then
            let val := tail.takeWhile (· != q)
            (val,tail.drop (val.length+1))
          else
            let val := (q::tail).takeWhile (!ws ·)
            (val,(q::tail).drop val.length)
        | [] => ([],[])
      attrsAux fuel r ((k,decode (String.ofList v))::acc)
    | r => attrsAux fuel r ((k,"")::acc)

private structure Token where
  name : String := ""
  attrs : KV := []
  raw : String := ""
  endTag : Bool := false
  single : Bool := false
  deriving Inhabited

private def voidTags := words "area base br col command embed hr img input keygen link meta param source track wbr"

private def parseToken (s : String) : Token :=
  let close := s.startsWith "/"
  let v := if close then drop 1 s else s
  let n := v.toList.takeWhile (fun c => !ws c && c != '/')
  let name := (String.ofList n).toLower
  let body := (v.toList.drop n.length)
  { name, attrs := attrsAux body.length body [], raw := "<" ++ s ++ ">", endTag := close
    single := s.endsWith "/" || voidTags.contains name || name.startsWith "!" || name.startsWith "?" }

private def tagBody : List Char → Option Char → String → String × List Char
  | [], _, acc => (acc,[])
  | c::cs, q, acc =>
    if c == '>' && q.isNone then (acc,cs)
    else
      let q' := if q == some c then none else
        if q.isNone && (c == '"' || c == '\'') then some c else q
      tagBody cs q' (acc.push c)

private def commentBody : List Char → String → String × List Char
  | [], acc => (acc,[])
  | '-'::'-'::'>'::cs, acc => (acc ++ "-->",cs)
  | c::cs, acc => commentBody cs (acc.push c)

-- script/style are raw text: '<' in their contents need not introduce a tag.
private def lexAux : Nat → List Char → String → List Token → List Token
  | 0, _, _, acc | _, [], _, acc => acc.reverse
  | f+1, '<'::cs, mode, acc =>
    let valid := match cs with
      | c::_ => c.isAlpha || ['!','?','/'].contains c
      | [] => false
    if !valid || (mode != "" && !(String.ofList (cs.take (mode.length+1))).toLower.startsWith ("/" ++ mode)) then
      lexAux f cs mode ({raw := "<"}::acc)
    else if cs.take 3 == ['!','-','-'] then
      let (raw,tail) := commentBody (cs.drop 3) "<!--"
      lexAux f tail mode ({name := "!--", single := true, raw} :: acc)
    else
      let (s,tail) := tagBody cs none ""
      let t := parseToken s
      let next := if !t.endTag && !t.single && ["script","style","textarea","title"].contains t.name then t.name else ""
      lexAux f tail next (t::acc)
  | f+1, c::cs, mode, acc =>
    let chars := cs.takeWhile (· != '<')
    lexAux f (cs.drop chars.length) mode ({raw := String.ofList (c::chars)}::acc)

private def headings := words "h1 h2 h3 h4 h5 h6"
private def blocks := words
  ("address article aside blockquote body caption center dd details dialog dir div dl dt fieldset " ++
   "figcaption figure footer form h1 h2 h3 h4 h5 h6 head header hgroup hr html li main menu nav " ++
   "ol p pre section summary table tbody td tfoot th thead tr ul")

private inductive Tree where
  | el (tok : Token) (children : List Tree)
  deriving Inhabited
private def Tree.tok : Tree → Token | .el t _ => t
private def Tree.kids : Tree → List Tree | .el _ xs => xs
private def Tree.name (e : Tree) := e.tok.name
private def Tree.get (e : Tree) (k : String) := (e.tok.attrs.lookup k).getD ""
private def Tree.has (e : Tree) (k : String) := (e.tok.attrs.lookup k).isSome
private def Tree.named (e : Tree) (n : String) := e.kids.filter (·.name == n)
private def Tree.child (e : Tree) (n : String) := (e.named n).headD (.el {} [])

-- Each stack frame stores completed children in reverse document order.
private abbrev Stack := List (Token × List Tree)

private def popN : Nat → Stack → Stack
  | n+1, (t,kids)::(p,acc)::r => popN n ((p,.el t kids.reverse :: acc)::r)
  | _, st => st

private def closeUntil (st : Stack) (targets stops : List String) : Stack :=
  let above := st.takeWhile fun p => !(targets.contains p.1.name || stops.contains p.1.name)
  if targets.contains (st[above.length]?.map (·.1.name) |>.getD "") then popN (above.length+1) st else st

private def implicitClose (st : Stack) (n : String) : Stack :=
  let s := if blocks.contains n then closeUntil st ["p"] ["td","th","li","div","blockquote"] else st
  match n with
  | "li" => closeUntil s ["li"] ["ol","ul","menu"]
  | "dt" | "dd" => closeUntil s ["dt","dd"] ["dl"]
  | "th" | "td" => closeUntil s ["th","td"] ["tr","table"]
  | "tr" => closeUntil s ["tr"] ["table"]
  | "thead" | "tbody" | "tfoot" => closeUntil (closeUntil s ["tr"] ["table"]) ["thead","tbody","tfoot"] ["table"]
  | "body" => closeUntil s ["head"] ["html"]
  | "a" => closeUntil s ["a"] []
  | _ => if headings.contains n then closeUntil s headings ["div","section"] else s

private def parse (s : String) : Tree :=
  let chars := ((s.replace "\r\n" "\n").replace "\r" "\n").toList
  let ts := lexAux (chars.length+1) chars "" []
  let stack := ts.foldl (fun st t =>
    if t.endTag then closeUntil st [t.name] []
    else
      let st' := implicitClose st t.name
      if t.single || t.name == "" then
        match st' with
        | (p,k)::r => (p, .el t [] :: k)::r
        | [] => []
      else (t,[])::st') ([({name := "#root"},[])] : Stack)
  .el {name := "#root"} ((popN stack.length stack).headD ({},[])).2.reverse

private def Tree.textAt : Nat → Tree → String
  | 0, _ => ""
  | k+1, e =>
    match e.name with
    | "" => decode e.tok.raw
    | "br" => "\n"
    | _ => String.join (e.kids.map (Tree.textAt k))
private def Tree.text := Tree.textAt 256
private def Tree.rawAt : Nat → Tree → String
  | 0, _ => ""
  | k+1, e =>
    e.tok.raw ++ String.join (e.kids.map (Tree.rawAt k)) ++
      (if e.name == "" || e.tok.single then "" else "</" ++ e.name ++ ">")

private def Tree.attributes (e : Tree) (skip : List String := []) (cls : List String := []) : J :=
  let kv := e.tok.attrs.filterMap fun (k,v) =>
    if ["id","class"].contains k || skip.contains k then none
    else some (if k.startsWith "data-" then drop 5 k else k, v)
  attr (e.get "id") (cls ++ words (e.get "class")) kv

private def Tree.css (e : Tree) (key : String) : String :=
  ((e.get "style").splitOn ";").foldl (fun val p =>
    let (k,v) := splitOnce ":" p
    if (trim k).toLower == key then (trim v).toLower else val) ""

private def Tree.ignored (e : Tree) : Bool :=
  e.name.startsWith "!" || e.name.startsWith "?" ||
  ["script","style","head","title","meta","base","link","template","noscript","iframe"].contains e.name

private structure Ctx where
  o : Opt
  base : String := ""
  singleQ : Bool := false

private def enabled (o : Opt) (k : String) : Bool := o.ext k || o.readerExt.isEmpty

private def resolve (ctx : Ctx) (src : String) : String := Id.run do
  let url := (((trim src).replace " " "%20").replace "\n" "%0A").replace "\t" "%09"
  let b := ctx.base
  if b == "" || url.startsWith "#" || ((url.splitOn "/").headD "").contains ':' then return url
  let parts := b.splitOn "/"
  if url.startsWith "//" then return (parts.headD "") ++ url
  if url.startsWith "/" then return String.intercalate "/" (parts.take 3) ++ url
  return String.intercalate "/" (parts.dropLast ++ [url])

private def lexText (s : String) : List J := Id.run do
  let mut acc := []
  let mut word := ""
  let mut space := false
  for c in s.toList do
    if ws c then
      if !word.isEmpty then acc := str word :: acc
      word := ""
      space := true
    else
      if space then acc := tag "Space" :: acc
      space := false
      word := word.push c
  if !word.isEmpty then acc := str word :: acc
  if space then acc := tag "Space" :: acc
  return acc.reverse

-- Normalize at sibling boundaries, never inside code or raw nodes.
private def coalesce (xs : List J) : List J :=
  (xs.foldl (fun acc j =>
    match acc with
    | prev::tail =>
      if j.t == "Str" && prev.t == "Str" then str (prev.c.s ++ j.c.s) :: tail
      else if j.t == "Space" && ["Space","LineBreak"].contains prev.t then acc
      else if j.t == "LineBreak" && prev.t == "Space" then j::tail
      else j::acc
    | [] => [j]) ([] : List J)).reverse

private def strip (xs : List J) :=
  ((xs.dropWhile (·.t == "Space")).reverse.dropWhile (·.t == "Space")).reverse

private def wrap (xs : List J) (mk : List J → J) (keep : Bool := false) : List J :=
  let inner := strip xs
  let before := (xs.head?.map (·.t)).getD "" == "Space"
  let after := (xs.getLast?.map (·.t)).getD "" == "Space"
  (if before then [tag "Space"] else []) ++
    (if inner.isEmpty && !keep then [] else [mk inner]) ++
    (if after then [tag "Space"] else [])

private def rawHtml (e : Tree) (kind : String) := node kind [.str "html",.str (Tree.rawAt 256 e)]

private def mathNode (display : Bool) (s : String) :=
  node "Math" [tag (if display then "DisplayMath" else "InlineMath"), .str s]

private def codeAttr (e : Tree) : J :=
  let a := e.attributes
  attr a.ident (a.classes.map fun c => if c.startsWith "language-" then drop 9 c else c) a.kvs

private def inlineAt : Nat → Ctx → List Tree → List J
  | 0, _, _ => []
  | k+1, ctx, es => coalesce (es.flatMap fun e =>
    let o := ctx.o
    let go := fun (_ : Unit) => inlineAt k ctx e.kids
    let enclose := fun name => wrap (go ()) (node name)
    let spanOf := fun (a : J) => wrap (go ()) (fun xs => node "Span" [a,.arr xs]) true
    match e.name with
    | "" => lexText (decode e.tok.raw)
    | "br" => [tag "LineBreak"]
    | "wbr" => []
    | "em" | "i" | "var" | "cite" | "dfn" => enclose "Emph"
    | "strong" | "b" => enclose "Strong"
    | "u" => enclose "Underline"
    | "s" | "strike" | "del" => enclose "Strikeout"
    | "sup" => enclose "Superscript"
    | "sub" => enclose "Subscript"
    | "q" =>
      let qs := inlineAt k {ctx with singleQ := !ctx.singleQ} e.kids
      wrap qs fun xs => node "Quoted" [tag (if ctx.singleQ then "SingleQuote" else "DoubleQuote"),.arr xs]
    | "code" | "tt" | "samp" | "kbd" =>
      [node "Code" [codeAttr e,.str (e.text.replace "\n" " ")]]
    | "a" =>
      let a := e.attributes ["href","title","name"]
      let a := if a.ident == "" then a.withId (e.get "name") else a
      if e.has "href" then
        wrap (go ()) (fun xs => node "Link" [a,.arr xs,
          .arr [.str (resolve ctx (e.get "href")),.str (e.get "title")]]) true
      else spanOf a
    | "img" =>
      if !e.has "src" then lexText (e.get "alt") else
      [node "Image" [e.attributes ["src","alt","title"], .arr (strip (lexText (e.get "alt"))),
         .arr [.str (resolve ctx (e.get "src")),.str (e.get "title")]]]
    | "span" =>
      let a := e.attributes
      if a.classes.contains "smallcaps" || e.css "font-variant" == "small-caps" then enclose "SmallCaps"
      else if a.classes.contains "strikeout" || e.css "text-decoration" == "line-through" then enclose "Strikeout"
      else if a.classes.contains "underline" then enclose "Underline"
      else if enabled o "native_spans" then spanOf a
      else if o.ext "raw_html" then
        [node "RawInline" [.str "html",.str e.tok.raw]] ++ go () ++ [node "RawInline" [.str "html",.str "</span>"]]
      else go ()
    | "mark" => spanOf (e.attributes [] ["mark"])
    | "ins" => spanOf (e.attributes [] ["inserted"])
    | "math" => [mathNode (e.get "display" == "block")
        (if e.has "alttext" then e.get "alttext" else trim e.text)]
    | "script" =>
      if (e.get "type").startsWith "math/tex" then
        [mathNode ((e.get "type").contains "display") (trim (String.join (e.kids.map (·.tok.raw))))]
      else if o.ext "raw_html" then [rawHtml e "RawInline"] else []
    | "input" =>
      if e.get "type" == "checkbox" && o.ext "task_lists" then
        [str (if e.has "checked" then "☒" else "☐")]
      else []
    | _ =>
      if e.ignored then
        if o.ext "raw_html" && !(e.name == "!--" && o.flag "strip-comments") then [rawHtml e "RawInline"] else []
      else go ())

private def inls (ctx : Ctx) (xs : List Tree) := strip (inlineAt 256 ctx xs)

private def preformatted (e : Tree) : J :=
  let outer := codeAttr e
  let inner := codeAttr (e.child "code")
  let a := attr (if outer.ident.isEmpty then inner.ident else outer.ident)
    (outer.classes ++ inner.classes).eraseDups (outer.kvs ++ inner.kvs)
  let s := e.text
  let s := if s.startsWith "\n" then drop 1 s else s
  let s := if s.endsWith "\n" then take (s.length-1) s else s
  node "CodeBlock" [a,.str s]

private def listStyle (e : Tree) : J :=
  let v := if e.has "type" then e.get "type" else e.css "list-style-type"
  let style := match v with
    | "a" | "lower-alpha" | "lower-latin" => "LowerAlpha"
    | "A" | "upper-alpha" | "upper-latin" => "UpperAlpha"
    | "i" | "lower-roman" => "LowerRoman"
    | "I" | "upper-roman" => "UpperRoman"
    | "1" | "decimal" => "Decimal"
    | _ => "DefaultStyle"
  .arr [.num ((e.get "start").toNat?.getD 1), tag style, tag "DefaultDelim"]

private abbrev BlockFn := List Tree → List J

private def definitions (ctx : Ctx) (go : BlockFn) (e : Tree) : J := Id.run do
  let mut out := []
  let mut term := []
  let mut defs := []
  for c in e.kids do
    if c.name == "dt" then
      if !defs.isEmpty then
        out := J.arr [.arr term,.arr defs.reverse] :: out
        defs := []
        term := []
      if !term.isEmpty then term := term ++ [tag "LineBreak"]
      term := term ++ inls ctx c.kids
    else if c.name == "dd" then
      defs := J.arr (go c.kids) :: defs
  if !defs.isEmpty || !term.isEmpty then
    out := J.arr [.arr term,.arr defs.reverse] :: out
  return node "DefinitionList" out.reverse

private def align (e : Tree) : String :=
  match (if e.has "align" then (e.get "align").toLower else e.css "text-align") with
  | "left" => "AlignLeft"
  | "right" => "AlignRight"
  | "center" => "AlignCenter"
  | _ => "AlignDefault"

private def spanSize (e : Tree) (k : String) := max 1 ((e.get k).toNat?.getD 1)

private def cells (e : Tree) := e.kids.filter fun c => c.name == "th" || c.name == "td"
private def rowWidth (r : Tree) := ((cells r).map (spanSize · "colspan")).sum

private def makeRow (go : BlockFn) (r : Tree) : J :=
  .arr [r.attributes, .arr ((cells r).map fun c =>
    .arr [c.attributes ["colspan","rowspan","align"],tag (align c),
          .num (spanSize c "rowspan"), .num (spanSize c "colspan"), .arr (go c.kids)])]

private def colWidth (e : Tree) : J := Id.run do
  let s := if e.has "width" then e.get "width" else e.css "width"
  if s.endsWith "%" then
    let (whole,frac) := splitOnce "." (take (s.length - 1) s)
    if let some n := whole.toNat? then
      if n == 100 then return tag "ColWidth" (.decimal "1.0")
      if n < 100 && (n != 0 || frac != "") && frac.toList.all Char.isDigit then
        return tag "ColWidth" (.decimal ("0." ++ (if n < 10 then "0" else "") ++ toString n ++ frac))
  return tag "ColWidthDefault"

private def rowHeaders (rs : List Tree) : Nat :=
  match rs with
  | [] => 0
  | r::tail =>
    let count := fun row => ((cells row).takeWhile (·.name == "th")).length
    tail.foldl (fun n row => min n (count row)) (count r)

private def makeTable (ctx : Ctx) (go : BlockFn) (e : Tree) : J := Id.run do
  let top := e.child "thead"
  let bottom := e.child "tfoot"
  let mut first := top.named "tr"
  let mut groups := (e.named "tbody").map fun g => (g.attributes, g.named "tr")
  let direct := e.named "tr"
  if !direct.isEmpty || groups.isEmpty then groups := (noAttr,direct)::groups
  if let (a,r::rs)::gs := groups then
    if first.isEmpty && !(cells r).isEmpty && (cells r).all (·.name == "th") then
      first := [r]
      groups := (a,rs)::gs
  let last := bottom.named "tr"
  let rs := first ++ groups.flatMap Prod.snd ++ last
  let specs := (e.named "col" ++ (e.named "colgroup").flatMap (·.named "col")).flatMap fun c =>
    List.replicate (min 1000 (spanSize c "span")) (J.arr [tag (align c),colWidth c])
  let n := min 4096 (rs.foldl (fun n' r => max n' (rowWidth r)) specs.length)
  let cols := specs ++ List.replicate (n-specs.length) (J.arr [tag "AlignDefault",tag "ColWidthDefault"])
  let rowJson := fun (xs : List Tree) => J.arr (xs.map (makeRow go))
  let cap := inls ctx (e.child "caption").kids
  let caption := J.arr [.null,.arr (if cap.isEmpty then [] else [node "Plain" cap])]
  let bodies := groups.map fun (a,rows) => J.arr [a,.num (rowHeaders rows),.arr [],rowJson rows]
  return node "Table" [e.attributes,caption,.arr cols,
    .arr [top.attributes,rowJson first],.arr bodies,.arr [bottom.attributes,rowJson last]]

private def flush (ctx : Ctx) (rev : List Tree) (kind := "Plain") : List J :=
  let xs := inls ctx rev.reverse
  if xs.isEmpty then [] else [node kind xs]

private def isBlock (e : Tree) : Bool :=
  blocks.contains e.name || (e.name == "script" && !(e.get "type").startsWith "math/tex") ||
    ["style","!--","iframe","template"].contains e.name

private def blockAt : Nat → Ctx → List Tree → List J
  | 0, _, _ => []
  | k+1, ctx, xs => Id.run do
    let o := ctx.o
    let go := blockAt k ctx
    let mut pending := []
    let mut result := []
    for e in xs do
      if !isBlock e || (e.name == "!--" && !pending.isEmpty) then
        pending := e :: pending
        continue
      result := (flush ctx pending).reverse ++ result
      pending := []
      let body := e.kids
      let bs := match e.name with
        | "p" =>
          let p := inls ctx body
          if p.isEmpty && !o.ext "empty_paragraphs" then [] else [node "Para" p]
        | "h1" | "h2" | "h3" | "h4" | "h5" | "h6" =>
          let lev := headings.idxOf e.name + 1
          [node "Header" [.num lev,e.attributes,.arr (inls ctx body)]]
        | "hr" => [tag "HorizontalRule"]
        | "blockquote" => [node "BlockQuote" (go body)]
        | "pre" => [preformatted e]
        | "ul" | "ol" | "menu" =>
          let items := (e.named "li").map fun (li : Tree) => J.arr (go li.kids)
          if e.name == "ol" then [node "OrderedList" [listStyle e,.arr items]]
          else [node "BulletList" items]
        | "dl" => [definitions ctx go e]
        | "table" => [makeTable ctx go e]
        | "figure" =>
          let fig := go (body.filter (·.name != "figcaption"))
          let cap := go (e.child "figcaption").kids
          [node "Figure" [e.attributes,.arr [.null,.arr cap],.arr fig]]
        | "head" => []
        | "div" | "section" =>
          if enabled o "native_divs" then
            let a := e.attributes [] (if e.name == "section" then ["section"] else [])
            if o.ext "line_blocks" && a.classes.contains "line-block" then
              let lines := (inls ctx body).foldr (fun (j : J) acc =>
                if j.t == "LineBreak" then [] :: acc
                else (j :: acc.headD []) :: acc.drop 1) ([[]] : List (List J))
              [node "LineBlock" (lines.map J.arr)]
            else [node "Div" [a,.arr (go body)]]
          else if o.ext "raw_html" then
            [node "RawBlock" [.str "html",.str e.tok.raw]] ++ go body ++
              [node "RawBlock" [.str "html",.str ("</" ++ e.name ++ ">")]]
          else go body
        | _ =>
          if e.ignored then
            if o.ext "raw_html" && !(e.name == "!--" && o.flag "strip-comments") then [rawHtml e "RawBlock"]
            else []
          else go body
      result := bs.reverse ++ result
    return result.reverse ++ flush ctx pending

private def freshId (base : String) (used : List String) : String := Id.run do
  if !(used.contains base) then return base
  for i in [1:used.length+2] do
    let candidate := base ++ "-" ++ toString i
    if !(used.contains candidate) then return candidate
  return base

-- Headers share a document-wide identifier namespace, even inside lists and sections.
private def assign : Nat → Opt → J → StateM (List String) J
  | 0, _, j => pure j
  | k+1, o, j => do
    match j with
    | .arr xs => return .arr (← xs.mapM (assign k o))
    | .obj _ =>
      if j.t == "Header" then
        let a := j.arg 1
        let used ← get
        let id' := if a.ident == "" then freshId (slug o (stringify (j.arg 2))) used else a.ident
        set (id'::used)
        return node "Header" [j.arg 0,a.withId id',j.arg 2]
      else if ["Div","BlockQuote","OrderedList","BulletList","DefinitionList","Figure","Table"].contains j.t then
        return tag j.t (← assign k o j.c)
      else return j
    | _ => return j

private def addMeta (m : Meta) (k : String) (v : J) : Meta :=
  match m.lookup k with
  | none => m ++ [(k,v)]
  | some prev =>
    let vs := if prev.t == "MetaList" then prev.c.list else [prev]
    m.map fun (name,j) => (name, if name == k then node "MetaList" (vs ++ [v]) else j)

private def html (o : Opt) (s : String) : Doc := Id.run do
  let root := parse s
  let doc := (root.named "html").headD root
  let hd := (doc.named "head").headD doc
  let body := (doc.named "body").headD doc
  let ctx : Ctx := { o, base := (hd.child "base").get "href" }
  let mut m := []
  let lang := if doc.has "lang" then doc.get "lang" else doc.get "xml:lang"
  if !lang.isEmpty then m := addMeta m "lang" (tag "MetaString" (.str lang))
  for e in hd.kids do
    if e.name == "title" then
      m := addMeta m "title" (node "MetaInlines" (inls ctx e.kids))
    if e.name == "meta" && e.has "name" && e.has "content" then
      m := addMeta m (e.get "name") (node "MetaInlines" (strip (lexText (e.get "content"))))
  let mut bs := blockAt 256 ctx body.kids
  if enabled o "auto_identifiers" || o.ext "gfm_auto_identifiers" then
    bs := ((bs.mapM (assign 256 o)).run []).1
  return {metadata := m, blocks := bs}

-- Lightweight text-format adapters. The caller's Markdown reader still handles
-- paragraph boundaries, list nesting, code fences, and inline parsing.
private def braces : List Char → Nat → String → String × List Char
  | [], _, a => (a,[])
  | '\\'::c::cs, n, a => braces cs n ((a.push '\\').push c)
  | '}'::cs, 0, a => (a,cs)
  | '}'::cs, n+1, a => braces cs n (a.push '}')
  | '{'::cs, n, a => braces cs (n+1) (a.push '{')
  | c::cs, n, a => braces cs n (a.push c)

private def tex : Nat → List Char → String → String
  | 0, _, acc | _, [], acc => acc
  | k+1, '%'::cs, acc => tex k (cs.dropWhile (· != '\n')) acc
  | k+1, '~'::cs, acc => tex k cs (acc.push ' ')
  | k+1, '\\'::c::cs, acc =>
    if !c.isAlpha then
      let v := match c with
        | '\\' => "  \n"
        | '(' | ')' => "$"
        | '[' | ']' => "$$"
        | _ => String.singleton c
      tex k cs (acc ++ v)
    else
      let cmd := (c::cs).takeWhile Char.isAlpha
      let name := String.ofList cmd
      let r := ((c::cs).drop cmd.length).dropWhile (· == '*')
      match r with
      | '{'::arg =>
        let (s,tail) := braces arg 0 ""
        let inner := fun (_ : Unit) => tex k s.toList ""
        let headings' := words "section subsection subsubsection paragraph subparagraph"
        let val := match name with
          | "chapter" | "part" => "\n\n# " ++ inner () ++ "\n\n"
          | "emph" | "textit" => "*" ++ inner () ++ "*"
          | "textbf" => "**" ++ inner () ++ "**"
          | "texttt" => "\x60" ++ s ++ "\x60"
          | "url" => "<" ++ s ++ ">"
          | "includegraphics" => "![](" ++ s ++ ")"
          | "begin" | "end" => if s == "verbatim" then "\n\x60\x60\x60\n" else "\n\n"
          | "documentclass" | "usepackage" | "label" => ""
          | _ => if headings'.contains name then
                   "\n\n" ++ rep (headings'.idxOf name + 1) '#' ++ " " ++ inner () ++ "\n\n"
                 else inner ()
        match name, tail with
        | "href", '{'::args =>
          let (label,rest) := braces args 0 ""
          tex k rest (acc ++ "[" ++ tex k label.toList "" ++ "](" ++ s ++ ")")
        | _, _ => tex k tail (acc ++ val)
      | _ =>
        let v := match name with
          | "item" => "\n- "
          | "par" => "\n\n"
          | "newline" | "linebreak" => "  \n"
          | "maketitle" | "noindent" => ""
          | _ => "\\" ++ name
        tex k r (acc ++ v)
  | k+1, c::cs, acc => tex k cs (acc.push c)

private def orgInline (s : String) : String :=
  let chunks := s.splitOn "[["
  let linked := chunks.headD "" ++ String.join ((chunks.drop 1).map fun t =>
    let (a,tail) := splitOnce "]]" t
    let (url,label) := splitOnce "][" a
    if !t.contains "]]" then "[[" ++ t
    else "[" ++ (if label.isEmpty then url else label) ++ "](" ++ url ++ ")" ++ tail)
  (((linked.replace "*" "**").replace "~" "\x60").replace "=" "\x60").splitOn " " |>.map (fun w =>
    if w.length > 2 && w.startsWith "/" && w.endsWith "/" then "*" ++ take (w.length-2) (drop 1 w) ++ "*"
    else w) |> String.intercalate " "

private def org (s : String) : String := Id.run do
  let mut out := []
  let mut code := false
  for line in s.splitOn "\n" do
    let lower := (trim line).toLower
    if lower.startsWith "#+end_src" || lower.startsWith "#+end_example" then
      code := false
      out := "\x60\x60\x60\n" :: out
    else if code then out := line :: out
    else if lower.startsWith "#+begin_src" || lower.startsWith "#+begin_example" then
      code := true
      out := ("\n\x60\x60\x60" ++ ((words lower)[1]?.getD "")) :: out
    else if !lower.startsWith "#+" && !lower.startsWith "# " then
      let stars := (line.toList.takeWhile (· == '*')).length
      if stars > 0 && (drop stars line).startsWith " " then
        out := ("\n" ++ rep stars '#' ++ orgInline (drop stars line) ++ "\n") :: out
      else out := orgInline line :: out
  return String.intercalate "\n" out.reverse

private def rstInline (s : String) : String :=
  let chunks := (s.replace "\x60\x60" "\x01").splitOn "\x60"
  let text := chunks.headD "" ++ String.join ((chunks.drop 1).map fun p =>
    if p.startsWith "_" then drop 1 p
    else if p.endsWith ">" && p.contains " <" then
      let (label,url) := splitOnce " <" p
      "[" ++ label ++ "](" ++ take (url.length-1) url ++ ")"
    else p)
  text.replace "\x01" "\x60"

private def rst (s : String) : String := Id.run do
  let mut out := []
  let mut levels := []
  let mut code := false
  for line in s.splitOn "\n" do
    let l := trim line
    if code then
      if l == "" || line.startsWith " " then
        out := (drop 3 line) :: out
        continue
      code := false
      out := "\x60\x60\x60\n" :: out
    if l.startsWith ".. code-block::" || l.startsWith ".. code::" then
      code := true
      out := ("\n\x60\x60\x60" ++ trim (splitOnce "::" l).2) :: out
      continue
    if let c::cs := l.toList then
      if "=-~^\"'+#*".contains c && !cs.isEmpty && cs.all (· == c) then
        if let title::tail := out then
          if trim title != "" then
            if !(levels.contains c) then levels := levels ++ [c]
            out := ("\n" ++ rep (levels.idxOf c + 1) '#' ++ " " ++ title ++ "\n") :: tail
            continue
    out := rstInline line :: out
  if code then out := "\x60\x60\x60" :: out
  return String.intercalate "\n" out.reverse

def read (md : String → Doc) (o : Opt) (s : String) : Doc :=
  match o.reader with
  | "html" | "html4" | "html5" | "xhtml" => html o s
  | "latex" | "tex" =>
    let body := if s.contains "\\begin{document}" then (splitOnce "\\begin{document}" s).2 else s
    md (tex (body.length+1) body.toList "")
  | "rst" => md (rst s)
  | "org" => md (org s)
  | _ => md s


end Quill.Read

import Ty.Types
namespace Ty.Markup
open Ty.Types

private abbrev Cs := List Char
private abbrev Eval := String → Result

private def clean (s : String) := s.trimAscii.toString

private def nameChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '-' || c.toNat ≥ 128

private def closer : Char → Char
  | '(' => ')'
  | '[' => ']'
  | '{' => '}'
  | c => c

-- Consume until a separator outside of strings and nested argument groups.
private def untilAux (stop : Char → Bool) (code : Bool)
    (stack acc : Cs) : Cs → Cs × Cs
  | [] => (acc.reverse, [])
  | c :: cs =>
    if stack.isEmpty && stop c then (acc.reverse, c :: cs)
    else if c == '\\' then
      match cs with
      | [] => ((c :: acc).reverse, [])
      | d :: ds => untilAux stop code stack (d :: c :: acc) ds
    else
      let next := if stack.head? == some c then stack.drop 1
        else if stack.head? == some '"' then stack
        else if code && ['(', '[', '{', '"'].contains c then closer c :: stack
        else stack
      untilAux stop code next (c :: acc) cs

private def cut (xs : Cs) (stop : Char → Bool) (code := false) :=
  untilAux stop code [] [] xs

private def argsAux : Nat → Cs → List String
  | 0, _ | _, [] => []
  | n+1, xs =>
    let (a,b) := cut xs (· == ',') true
    let s := clean (String.ofList a)
    let tail := argsAux n (b.drop 1)
    if s.isEmpty then tail else s :: tail

private def splitNamed (s : String) : String × String :=
  let (a,b) := cut s.toList (· == ':') true
  if b.isEmpty then ("",s) else
    (clean (String.ofList a), clean (String.ofList (b.drop 1)))

private def moreCode : Nat → Cs → String × Cs
  | 0, xs => ("",xs)
  | n+1, c :: cs =>
    if ['(', '[', '{', '"'].contains c then
      let (a,b) := cut cs (· == closer c) (c != '"')
      let (s,r) := moreCode n (b.drop 1)
      (String.ofList (c :: a ++ b.take 1) ++ s,r)
    else if c == '.' && (cs.head?.any nameChar) then
      let (a,b) := cs.span nameChar
      let (s,r) := moreCode n b
      (String.ofList (c :: a) ++ s,r)
    else ("", c :: cs)
  | _, [] => ("",[])

private def expression (xs : Cs) : String × String × Cs :=
  let (a,b) := xs.span nameChar
  let name := String.ofList a
  if ["let","set","show","import","include"].contains name then
    let (arg,r) := cut b (fun c => c == '\n' || c == ';') true
    (name, clean (String.ofList arg), r)
  else
    let (s,r) := moreCode 128 b
    (name,name ++ s,r)

private def seqVal : List Val → Val
  | [v] => v
  | vs => content "sequence" [("children", .arr vs)]

private def asList (v : Val) :=
  if v.string == "sequence" && v.kind == "content" then (v.get "children").list else [v]

private def display (v : Val) : Val :=
  match v with
  | .nil => seqVal []
  | .obj "content" .. => v
  | .float x =>
    let s := toString x
    let trimmed := (s.dropEndWhile (· == '0')).toString
    txt (if !s.contains '.' then s else if trimmed.endsWith "." then trimmed ++ "0" else trimmed)
  | _ => txt v.string

private def evaluate (ev : Eval) (sub : String → Val) (s : String) : Val :=
  match ev s with
  | .ok v => v
  | .error _ =>
    let body := ((s.drop 1).dropEnd 1).toString
    if s.startsWith "[" then sub body
    else if s.startsWith "\"" then .str body
    else if s == "true" || s == "false" then .bool (s == "true")
    else if let some n := s.toInt? then .int n
    else .nil

private def callArgs (ev : Eval) (sub : String → Val) (s : String) : Fields :=
  let (inside,rest) := if s.startsWith "(" then
      let (a,r) := cut s.toList.tail (· == ')') true
      (argsAux (a.length+1) a, r.drop 1)
    else ([],s.toList)
  let args := inside.map fun x =>
    let (k,v) := splitNamed x
    (k, evaluate ev sub v)
  if rest.head? == some '[' then
    args ++ [("", sub (String.ofList (rest.tail.dropLast)))]
  else args

private def codeVal (ev : Eval) (sub : String → Val) (doc : Bool)
    (name s : String) : Val :=
  if name == "set" && doc then
    let key := String.ofList (s.toList.takeWhile nameChar)
    let fs := callArgs ev sub ((s.drop key.length).toString)
    .obj "setting" key fs
  else if ["let","set","show","import","include"].contains name then .nil
  else match ev s with
  | .ok v => display v
  | .error _ =>
    let suffix := (s.drop name.length).toString
    if name.isEmpty || suffix.isEmpty then display (evaluate ev sub s)
    else
      let args := callArgs ev sub suffix
      let fs := args.filter fun a => a.1 != ""
      let ps := args.filterMap fun (k,v) => if k.isEmpty then some v else none
      let x := ps.headD .nil
      let body := display (ps.getLast?.getD .nil)
      match name with
      | "metadata" => content name [("value",x)]
      | "link" => content name [("dest",x),("body",body)]
      | "text" => body
      | "linebreak" | "pagebreak" | "parbreak" => content name fs
      | "raw" => content name (("text",x) :: fs)
      | "image" => content name (("path",x) :: fs)
      | _ => content name (fs ++ [("body",body)])

private def withLabel (v : Val) (l : String) : Val :=
  match v with
  | .obj "content" n fs =>
    .obj "content" n (fs ++ [("label", .obj "label" ("<" ++ l ++ ">") [])])
  | _ => v

private def attach : List Val → String → List Val
  | [], _ => []
  | v :: vs, l =>
    if v.string == "space" || v.string == "parbreak" then v :: attach vs l
    else withLabel v l :: vs

private def labelChar (c : Char) :=
  nameChar c || c == ':' || c == '.'

private def endLabel (s : String) : String × Option String :=
  match (clean s).toList.reverse with
  | '>' :: xs =>
    let (a,b) := xs.span labelChar
    if b.head? == some '<' && !a.isEmpty then
      (clean (String.ofList b.tail.reverse),some (String.ofList a.reverse))
    else (clean s,none)
  | _ => (clean s,none)

-- Normal words and their intervening single spaces are one text element.
private def flush (rev : Cs) (out : List Val) : List Val :=
  if rev.isEmpty then out else txt (String.ofList rev.reverse) :: out

private def plain (c : Char) : Bool :=
  !c.isWhitespace && !['#','*','_','<','@','\\','~', '`', '$', '"', '/'].contains c

private def blockMark (c : Char) : Bool :=
  ['=','-','+'].contains c

private def stripComment (line : Cs) : Cs :=
  match line with
  | '/' :: '/' :: _ => []
  | _ =>
    let (a,b) := cut line (· == '/')
    if b.take 2 == ['/','/'] && a.getLast?.any Char.isWhitespace then a else line

private def blockLine (sub : String → Val) (c : Char) (marks : Cs) (line : Cs) : Val :=
  let (s,l) := endLabel (String.ofList (stripComment line))
  let body := sub s
  let v := if c == '=' then
      content "heading" [("depth", .int marks.length),("body",body)]
    else content (if c == '-' then "list.item" else "enum.item") [("body",body)]
  match l with
  | some x => withLabel v x
  | none => v
 
private def skipComment (nl : Bool) : Cs → Cs × Bool
  | [] => ([],nl)
  | '*' :: '/' :: rest => (rest,nl)
  | c :: cs => skipComment (nl || c == '\n') cs

private structure Scan where
  xs : Cs
  rev : Cs := []
  out : List Val := []
  bol : Bool := true

private def step (ev : Eval) (sub : String → Val) (doc : Bool) (st : Scan) : Scan :=
  let ⟨xs,rev,out,bol⟩ := st
  match xs with
  | [] => st
  | c :: cs => Id.run do
    let put := fun (v : Val) (r : Cs) => Scan.mk r [] (v :: (flush rev out)) false
    let literal := Scan.mk cs (c :: rev) out false
    if bol && blockMark c then
      let (marks,r) := xs.span (fun d => d == c && c == '=')
      let r := if c == '=' then r else cs
      if r.isEmpty || r.head?.any Char.isWhitespace then
        let (line,rest) := cut r (· == '\n')
        return put (blockLine sub c marks line) rest
    if c.isWhitespace then
      let (ws,r) := xs.span Char.isWhitespace
      let n := (ws.filter (· == '\n')).length
      if ws == [' '] && !rev.isEmpty && r.head?.any plain &&
          !(String.ofList (r.take 5)).startsWith "http" then
        return literal
      return ⟨r, [], content (if n > 1 then "parbreak" else "space") :: (flush rev out), bol || n > 0⟩
    if c == '#' then
      let (name,s,r) := expression cs
      let v := codeVal ev sub doc name s
      let rest := if r.head? == some ';' then r.tail else r
      if ["let","set","show","include","import"].contains name then
        let next := if rest.head? == some '\n' then rest.tail else rest
        return ⟨next,[], if v.kind == "setting" then v :: (flush rev out) else (flush rev out), true⟩
      return ⟨rest,[], (asList v).reverse ++ (flush rev out),false⟩
    if c == '<' then
      let (l,r) := cs.span labelChar
      if r.head? == some '>' && !l.isEmpty then
        return ⟨r.tail,[],attach (flush rev out) (String.ofList l),false⟩
    if c == '@' then
      let (l,r) := cs.span labelChar
      let key := (String.ofList l).dropEndWhile (· == '.')
      if !key.isEmpty then
        return put (content "ref" [("target",.obj "label" ("<" ++ key.toString ++ ">") [])])
          (cs.drop key.toString.length)
    if c == '*' || c == '_' then
      if rev.head?.any Char.isAlphanum && cs.head?.any Char.isAlphanum then return literal
      let (a,r) := cut cs (· == c)
      if !r.isEmpty then
        return put (content (if c == '*' then "strong" else "emph")
          [("body", sub (String.ofList a))]) r.tail
    if c == '$' then
      let (a,r) := cut cs (· == '$')
      return put (content "equation" [("block",.bool (a.head? == some ' ' && a.getLast? == some ' ')),
        ("body",txt (clean (String.ofList a)))]) r.tail
    if c == '`' then
      let (marks,rest) := xs.span (· == '`')
      let (a,r) := cut rest (· == '`')
      let block := marks.length >= 3 && a.contains '\n'
      let body := if block then ((cut a (· == '\n')).2).drop 1 else a
      return put (content "raw" [("text", .str (clean (String.ofList body))),
        ("block", .bool block)]) (r.drop marks.length)
    if c == '\\' then
      if let d :: ds := cs then
        if !d.isWhitespace then return put (txt (String.singleton d)) ds
      return put (content "linebreak") cs
    if c == '~' then return put (txt " ") cs
    if c == '"' then return put (content "smartquote" [("double",.bool true)]) cs
    if c == '/' && cs.head? == some '/' then
      return { st with xs := (cut cs (· == '\n')).2 }
    if c == '/' && cs.head? == some '*' then
      let (r,newline) := skipComment false cs.tail
      return { st with xs := r, bol := bol || newline }
    if c == 'h' then
      let p := String.ofList (xs.take 8)
      if p.startsWith "https://" || p.startsWith "http://" then
        let (url,_) := xs.span (fun d => !d.isWhitespace && d != ']' && d != '<')
        let s := ((String.ofList url).dropEndWhile fun (d : Char) => ".,;!".contains d).toString
        return put (content "link" [("dest",.str s), ("body",txt s)]) (xs.drop s.length)
    if c == '-' && cs.head? == some '-' then
      if cs.tail.head? == some '-' then return put (txt "—") (cs.drop 2)
      return put (txt "–") cs.tail
    if c == '.' && cs.take 2 == ['.','.'] then return put (txt "…") (cs.drop 2)
    return literal

private def walk (ev : Eval) (sub : String → Val) (doc : Bool) : Nat → Scan → List Val
  | 0, st => (flush st.rev st.out).reverse
  | n+1, st =>
    if st.xs.isEmpty then (flush st.rev st.out).reverse
    else walk ev sub doc n (step ev sub doc st)

private def readMarkup (ev : Eval) (doc : Bool) : Nat → String → Val
  | 0, s => txt s
  | n+1, s =>
    seqVal (walk ev (readMarkup ev doc n) doc s.length { xs := s.toList })

def parse (s : String) (ev : String → Result) : Val :=
  readMarkup ev false 96 (s.replace "\r\n" "\n")

private def numField (v : Val) (d : Nat) :=
  match v with
  | .int i => i.toNat
  | _ => d

private def prepareHeading (styles : Fields) (v : Val) : Val :=
  let get := fun (k : String) (d : Val) => v.get k ((styles.lookup k).getD d)
  let depth := numField (get "depth" .nil) 1
  let off := numField (get "offset" .nil) 0
  let level := numField (get "level" .nil) (depth + off)
  let auto := Val.obj "auto" "auto" []
  content "heading" ([
    ("level",.int level),("depth",.int depth),("offset",.int off),
    ("numbering",get "numbering" .nil),
    ("supplement",get "supplement" (txt "Section")),
    ("outlined",get "outlined" (.bool true)),("bookmarked",get "bookmarked" auto),
    ("hanging-indent",get "hanging-indent" auto),("body",v.get "body")] ++
    v.fields.filter (fun x => x.1 == "label"))

-- Apply settings in source order; keep document settings for HTML head construction.
private def prepare (s : String) (ev : Eval) : Fields × List Val := Id.run do
  let vs := asList (readMarkup ev true 96 (s.replace "\r\n" "\n"))
  let mut styles : Fields := []
  let mut info : Fields := []
  let mut out : List Val := []
  for v in vs do
    if v.kind == "setting" then
      if v.string == "heading" then styles := v.fields ++ styles
      if v.string == "document" then info := v.fields ++ info
    else if v.string == "heading" then out := prepareHeading styles v :: out
    else out := v :: out
  return (info, out.reverse)

private def collect : Nat → Val → List Val
  | 0,_ => []
  | n+1,v =>
    if v.kind != "content" then []
    else if v.string == "sequence" then (asList v).flatMap (collect n)
    else
      let children := ["body","caption","item","children"].flatMap fun k =>
        let x := v.get k
        if x.kind == "array" then x.list.flatMap (collect n) else collect n x
      v :: children

private def synthesize (v : Val) : Val :=
  let labels := v.fields.filter fun p => p.1 == "label"
  match v.string with
  | "strong" => content "strong" ([("delta",.int 300),("body",v.get "body")] ++ labels)
  | "figure" =>
    let kind := v.get "kind" (.obj "function" "image" [])
    let supplement := v.get "supplement" (txt "Figure")
    let numbering := v.get "numbering" (.str "1")
    let counter := Val.obj "counter" ("counter(figure.where(kind: " ++ kind.string ++ "))") []
    let caption := if (v.get "caption").kind == "none" then Val.nil else
      content "caption" [("separator",txt ": "),("body",v.get "caption"),("kind",kind),
        ("supplement",supplement),("numbering",numbering),("counter",counter)]
    content "figure" ([("body",v.get "body"),("alt",v.get "alt"),("placement",v.get "placement"),
      ("scope",v.get "scope" (.str "column")),("caption",caption),("kind",kind),
      ("supplement",supplement),("numbering",numbering),("gap",v.get "gap" (.str "0.65em")),
      ("outlined",v.get "outlined" (.bool true)),("counter",counter)] ++ labels)
  | "raw" =>
    let lines := (v.get "text").string.splitOn "\n"
    let body := lines.zipIdx.map fun (s,i) => content "line" [("number",.int (i+1)),("count",.int lines.length),("text",.str s),("body",txt s)]
    content "raw" ([("text",v.get "text"),("block",v.get "block" (.bool false)),
      ("lang",v.get "lang"),("align",.str "start"),("syntaxes",.arr []),("theme",.str "auto"),
      ("tab-size",.int 2),("lines",.arr body)] ++ labels)
  | _ => v

private def paragraph (nodes : List Val) : Val :=
  let tag := content "tag"
  let children := nodes.flatMap fun el =>
    if ["strong","emph"].contains el.string then
      [tag,content "styled" [("child",el.get "body"),("styles",.str "styles(..)")],tag]
    else if (el.get "label").kind != "none" then [tag,el,tag] else [el]
  content "par" [("leading",.str "0.65em"),("spacing",.str "1.2em"),("justify",.bool false),
    ("justification-limits",.dict [("spacing",.dict [("min",.str "66.67% + 0pt"),("max",.str "150% + 0pt")]),
      ("tracking",.dict [("min",.str "0pt"),("max",.str "0pt")])]),("linebreaks",.str "auto"),
    ("first-line-indent",.dict [("amount",.str "0pt"),("all",.bool false)]),("hanging-indent",.str "0pt"),
    ("body",seqVal children)]

private def paras (nodes : List Val) : List Val := Id.run do
  let mut rev := []
  let mut pending : List Val := []
  for el in nodes ++ [content "parbreak"] do
    if ["text","strong","emph","link","space","styled","linebreak","smartquote"].contains el.string then
      if el.string != "space" || !pending.isEmpty then pending := el :: pending
    else
      let p := (pending.dropWhile (·.string == "space")).reverse
      if !p.isEmpty then rev := paragraph p :: rev
      pending := []
  return rev.reverse

def document (s : String) (ev : String → Result) : List Val :=
  let nodes := (prepare s ev).2
  (nodes.flatMap (collect 96)).map synthesize ++ paras nodes

private def esc (s : String) :=
  ((s.replace "&" "&amp;").replace "<" "&lt;").replace ">" "&gt;"

private def attr (s : String) :=
  (esc s).replace "\"" "&quot;"

private def tag (t s : String) := "<" ++ t ++ ">" ++ s ++ "</" ++ t ++ ">"

private def addInline (acc s : String) : String :=
  if s == " " && (acc.isEmpty || acc.endsWith " " || acc.endsWith "<br>") then acc
  else if s == "<br>" then acc.trimAsciiEnd.toString ++ s
  else acc ++ s

private def inlineVal : Nat → Val → String
  | 0,_ => ""
  | n+1,v =>
    if v.kind != "content" then esc v.string else
    let body := inlineVal n (v.get "body")
    match v.string with
    | "text" => esc (v.get "text").string
    | "space" => " "
    | "smartquote" => "\""
    | "styled" => inlineVal n (v.get "child")
    | "strong" => tag "strong" body
    | "emph" => tag "em" body
    | "strike" => tag "s" body
    | "sub" | "super" | "underline" =>
      tag (if v.string == "super" then "sup" else if v.string == "sub" then "sub" else "u") body
    | "raw" => tag "code" (esc (v.get "text").string)
    | "linebreak" => "<br>"
    | "link" =>
      let dest := (v.get "dest").string
      "<a href=\"" ++ attr dest ++ "\">" ++ (if body.isEmpty then esc dest else body) ++ "</a>"
    | "sequence" =>
      (asList v).foldl (fun a x => addInline a (inlineVal n x)) ""
    | "equation" | "metadata" => ""
    | "image" =>
      "<img src=\"" ++ attr (v.get "path").string ++ "\" alt=\"" ++ attr (v.get "alt").string ++ "\">"
    | _ => body

private def render (v : Val) := clean (inlineVal 96 v)

private structure HtmlState where
  lines : List String := []
  para : String := ""
  mode : String := ""
  figs : Nat := 0
  counts : List Nat := []

private def emit (st : HtmlState) (line : String) : HtmlState :=
  { st with lines := ("    " ++ line ++ "\n") :: st.lines }

private def finish (st : HtmlState) : HtmlState :=
  let par := clean st.para
  let x := if st.mode != "" then emit st ("</" ++ st.mode ++ ">") else st
  let y := if par != "" then emit x (tag "p" par) else x
  { y with para := "", mode := "" }

private def bump (ns : List Nat) : Nat → List Nat
  | 0 => []
  | 1 => [ns.headD 0 + 1]
  | n+2 => ns.headD 1 :: bump ns.tail (n+1)

private def headingHtml (st : HtmlState) (v : Val) : HtmlState :=
  let level := min 64 (numField (v.get "level") 1)
  let numbering := (v.get "numbering").string
  let ns := if numbering.isEmpty then st.counts else bump st.counts level
  let num := if numbering.isEmpty then "" else
    String.intercalate "." (ns.map toString) ++ (if numbering.endsWith "." then ". " else " ")
  emit {st with counts := ns} (tag ("h" ++ toString (min 6 (level+1))) (num ++ render (v.get "body")))

private def figureHtml (st : HtmlState) (v : Val) : HtmlState := Id.run do
  let mut y := emit st "<figure>"
  let body := render (v.get "body")
  if !body.isEmpty then y := emit y ("  " ++ tag "p" body)
  let caption := render (v.get "caption")
  let num := st.figs+1
  if !caption.isEmpty then
    y := emit y ("  " ++ tag "figcaption" ("Figure " ++ toString num ++ ": " ++ caption))
  return emit {y with figs := num} "</figure>"

private def htmlStep (st : HtmlState) (v : Val) : HtmlState :=
  match v.string with
  | "space" => { st with para := addInline st.para " " }
  | "parbreak" | "pagebreak" => finish st
  | "metadata" => st
  | "heading" => headingHtml (finish st) v
  | "figure" => figureHtml (finish st) v
  | "list.item" | "enum.item" =>
    let mode := if v.string == "list.item" then "ul" else "ol"
    let y := if st.mode == mode then st else emit (finish st) ("<" ++ mode ++ ">")
    emit { y with mode } ("  " ++ tag "li" (render (v.get "body")))
  | "equation" => if (v.get "block").string == "true" then finish st else st
  | "block" | "par" => emit (finish st) (tag "p" (render (v.get "body")))
  | _ =>
    if v.string == "raw" && (v.get "block").string == "true" then
      emit (finish st) (tag "pre" (render v))
    else
      let y := if st.mode.isEmpty then st else finish st
      { y with para := addInline y.para (inlineVal 96 v) }

private def headInfo (fs : Fields) : String := Id.run do
  let info := Val.dict fs
  let mut out := ""
  let title := info.get "title"
  if title.kind != "none" then out := "    " ++ tag "title" (render title) ++ "\n"
  for (k,name) in [("author","authors"),("description","description"),("keywords","keywords")] do
    let x := info.get k
    let val := if x.kind == "array" then String.intercalate ", " (x.list.map Val.string) else x.string
    if !val.isEmpty then
      out := out ++ "    <meta name=\"" ++ name ++ "\" content=\"" ++ attr val ++ "\">\n"
  return out

def html (s : String) (ev : String → Result) : String :=
  let (info,vs) := prepare s ev
  let st := finish (vs.foldl htmlStep {})
  "<!DOCTYPE html>\n<html lang=\"en\">\n  <head>\n" ++
  "    <meta charset=\"utf-8\">\n" ++
  "    <meta name=\"viewport\" content=\"width=device-width, initial-scale=1\">\n" ++
  headInfo info ++ "  </head>\n  <body>" ++ (if st.lines.isEmpty then "" else "\n" ++ String.join st.lines.reverse ++ "  ") ++ "</body>\n</html>\n"

end Ty.Markup


import Quill.Types
import Quill.Wire
namespace Quill.Biblio
open Quill.Types

def parts (s : String) : List String := Id.run do
  let mut a := ""
  let mut fields := []
  let mut depth := 0
  let mut quoted := false
  for c in s.toList do
    if c == '"' && depth == 0 then quoted := !quoted
    else if c == '{' then depth := depth+1
    else if c == '}' then depth := depth-1
    else if c == ',' && depth == 0 && !quoted then
      fields := trim a :: fields
      a := ""
    else a := a.push c
  return (trim a :: fields).reverse

def name (s : String) : J :=
  let ws := words s
  let (f,g) := if s.contains "," then splitOnce "," s else (ws.getLast?.getD "", String.intercalate " " ws.dropLast)
  .obj ([("family",.str (trim f))] ++ if trim g == "" then [] else [("given",.str (trim g))])

def sentence (s : String) : String :=
  match words s with
  | [] => ""
  | a::xs => String.intercalate " " (a::xs.map fun w => if w == w.toUpper then w else w.toLower)

def titleCase (s : String) := String.intercalate " " ((words s).map fun w =>
  if ["a","and","an","the","or","of","in","for","by","on","from","to","with"].contains w then w
  else (take 1 w).toUpper ++ drop 1 w)

def bibEntry (s : String) : Option J := do
  let (kind,rest) := splitOnce "{" s
  let ident::xs := parts rest | none
  guard (ident != "" && !xs.isEmpty)
  let ty := match (trim kind).toLower with
    | "article" => "article-journal" | "inproceedings" => "paper-conference"
    | "incollection" => "chapter" | "misc" => "document" | t => t
  let mut fs : Meta := [("id",.str ident),("type",.str ty)]
  for x in xs do
    let (key,v) := splitOnce "=" x
    let v := (trim v).replace "--" "–"
    if v.isEmpty then continue
    match (trim key).toLower with
    | "author" | "editor" => fs := ((trim key).toLower,.arr ((v.splitOn " and ").map name))::fs
    | "year" | "date" =>
      let dates := (v.splitOn "-").filterMap String.toNat?
      fs := ("issued",.obj [("date-parts",.arr [.arr (dates.map J.num)])])::fs
    | "title" => fs := ("title",.str (sentence v))::fs
    | k =>
      let field := match k with
        | "journal" | "booktitle" => "container-title"
        | "address" => "publisher-place" | "number" => "issue" | "pages" => "page"
        | "doi" => "DOI" | "url" => "URL" | "isbn" => "ISBN"
        | "publisher" | "note" | "volume" | "edition" | "abstract" => k
        | _ => ""
      if field != "" then fs := (field,.str v)::fs
  return .obj (fs.mergeSort fun a b => a.1 <= b.1)

def loadRefs (s : String) : List J :=
  if (ltrim s).startsWith "[" then ((Wire.json s).toOption.getD .null).list
  else ((s.splitOn "@").drop 1).filterMap bibEntry

def year (b : J) :=
  let y := (((b.get "issued").get "date-parts").idx 0).idx 0
  if y.s != "" then y.s else "n.d."
def family (a : J) := if (a.get "family").s != "" then (a.get "family").s else (a.get "literal").s
def citeName (b : J) :=
  match (b.get "author").list.map family with
  | [] => titleCase (b.get "title").s
  | [a] => a
  | [a,c] => a ++ " and " ++ c
  | a::_ => a ++ " et al."

def txt (s : String) := ((words s).map str).intersperse (tag "Space")

def inlineCite (b c : J) : String :=
  let pre := stringify (c.get "citationPrefix")
  let post := (stringify (c.get "citationSuffix")).replace "p.\u00a0" ""
  let name' := citeName b
  (if pre == "" then "" else pre ++ " ") ++
    match (c.get "citationMode").t with
    | "AuthorInText" => name' ++ " (" ++ year b ++ post ++ ")"
    | "SuppressAuthor" => year b ++ post
    | _ => name' ++ " " ++ year b ++ post

def reference (b : J) : J := Id.run do
  let mut names := []
  for a in (b.get "author").list do
    let g := (a.get "given").s
    let s := if g == "" then family a else if names.isEmpty then family a ++ ", " ++ g else g ++ " " ++ family a
    names := names ++ [s]
  let author := if names.length <= 1 then names.headD "" else
    String.intercalate ", " names.dropLast ++ ", and " ++ names.getLast?.getD ""
  let lead := if author == "" then "" else author ++ (if author.endsWith "." then " " else ". ")
  let mut xs := txt (lead ++ year b ++ ".") ++ [tag "Space"]
  let title := titleCase (b.get "title").s
  let container := (b.get "container-title").s
  if container.isEmpty then
    xs := xs ++ [node "Emph" (txt title),str "."]
    let publisher := (b.get "publisher").s
    if publisher != "" then xs := xs ++ [tag "Space"] ++ txt (publisher ++ ".")
  else
    xs := xs ++ [node "Span" [noAttr,.arr (txt ("“" ++ title ++ ".”"))],tag "Space",node "Emph" (txt container)]
    let vol := (b.get "volume").s
    let no := (b.get "issue").s
    let page := (b.get "page").s
    let suffix' := vol ++ (if no == "" then "" else " (" ++ no ++ ")") ++ (if page == "" then "" else ": " ++ page)
    xs := xs ++ (if suffix' == "" then [str "."] else [tag "Space"] ++ txt (suffix' ++ "."))
  return node "Div" [attr ("ref-" ++ (b.get "id").s) ["csl-entry"],.arr [node "Para" xs]]

def bibliography (refs : List J) (ids : List String) : List J :=
  let used := refs.filter fun b => ids.contains "*" || ids.contains (b.get "id").s
  let sorted := used.mergeSort fun a b => citeName a <= citeName b
  if used.isEmpty then [] else [node "Div" [attr "refs" ["references","csl-bib-body","hanging-indent"],.arr (sorted.map reference)]]

def toMeta : Nat → String → J → J
  | 0,_,_ => .null
  | n+1,key,v =>
    if key == "issued" then tag "MetaString" (.str (String.intercalate "-" ((((v.get "date-parts").idx 0).list.map J.s))))
    else match v with
    | .arr xs => node "MetaList" (xs.map (toMeta n ""))
    | .obj xs => tag "MetaMap" (.obj (xs.map fun (k,x) => (k,toMeta n k x)))
    | _ =>
      if ["id","type","family","given","literal","URL","DOI"].contains key then tag "MetaString" (.str v.s)
      else node "MetaInlines" (txt v.s)

def read (s : String) : Doc :=
  let c := J.obj [("citationId",.str "*"),("citationPrefix",.arr []),("citationSuffix",.arr []),
         ("citationMode",tag "NormalCitation"),("citationNoteNum",.num 0),("citationHash",.num 0)]
  {metadata := [("nocite",node "MetaInlines" [node "Cite" [.arr [c],.arr [str "[@*]"]]]),
    ("references",toMeta 32 "" (.arr (loadRefs s)))]}

def pretty : Nat → Nat → J → String
  | 0,_,v => Wire.encode v
  | n+1,i,v =>
    let go := pretty n (i+2)
    let join := fun (l r : String) (xs : List String) =>
      if xs.isEmpty then l ++ r else
      let gap := "\n" ++ rep (i+2)
      l ++ gap ++ String.intercalate ("," ++ gap) xs ++ "\n" ++ rep i ++ r
    match v with
    | .obj fs => join "{" "}" (fs.map fun (k,x) => Wire.quote k ++ ": " ++ go x)
    | .arr xs => join "[" "]" (xs.map go)
    | _ => Wire.encode v

end Quill.Biblio

import Quill.Types
import Quill.Wire
import Quill.Inline
import Quill.Markdown
import Quill.Catalog
import Quill.Cli
namespace Quill.Metadata
open Quill.Types Quill.Wire Quill.Cli

def set (m : Meta) (k : String) (v : J) : Meta :=
  (k,v) :: m.filter (·.1 != k)
def merge (a b : Meta) := b.foldl (fun xs (k,v) => set xs k v) a

def keyVal (s : String) : String × String :=
  let k := String.ofList (s.toList.takeWhile fun c => c != '=' && c != ':')
  (k,if k == s then "true" else drop (k.length+1) s)

def unquote (s : String) : String :=
  if s.length >= 2 && s.startsWith "'" && s.endsWith "'" then ((take (s.length-1) (drop 1 s)).dropEnd 1).toString.replace "''" "'"
  else if s.startsWith "\"" && s.endsWith "\"" then
    match json s with | .ok x => x.s | _ => take (s.length-2) (drop 1 s)
  else s

def entries (s : String) : KV := Id.run do
  let mut es : KV := []
  for line in s.splitOn "\n" do
    let t := trim line
    if t == "" || t.startsWith "#" || t == "---" || t == "..." then continue
    if (line.startsWith " " || line.startsWith "- ") && !es.isEmpty then
      let (k,v) := es.headD ("","")
      es := (k,v ++ "\n" ++ t)::es.drop 1
    else if t.contains ':' then
      let (k,v) := splitOnce ":" t
      es := (unquote (trim k),trim (splitOnce " #" v).1)::es
  return es.reverse

def splitFlow (s : String) : List String := Id.run do
  let mut vs := []
  let mut v := ""
  let mut q := ' '
  for c in s.toList do
    if q == ' ' && c == ',' then
      vs := trim v::vs
      v := ""
    else
      if q == c then q := ' ' else if q == ' ' && (c == '"' || c == '\'') then q := c
      v := v.push c
  if v != "" then vs := trim v :: vs
  return vs.reverse

def many? (v : String) : Option (List String) :=
  if v.startsWith "[" && v.endsWith "]" then some (splitFlow (take (v.length - 2) (drop 1 v)))
  else if v.startsWith "- " then some ((v.splitOn "\n").map (drop 2))
  else none

def defaults (raw : Opt) (configs : KV) : Check Opt := do
  let mut opts : KV := []
  let mut fs := []
  for (path,s) in configs do
    for (name,x) in entries s do
      let k := match name with
        | "reader" | "read" => "from"
        | "writer" | "write" => "to"
        | "output-file" => "output"
        | "table-of-contents" => "toc"
        | "filters" => "filter"
        | "metadata-files" => "metadata-file"
        | "variables" => "variable"
        | _ => name
      let v := trim x
      let vs := ((many? v).getD [v]).map unquote
      if k == "input-files" || k == "input-file" then fs := fs ++ vs
      else if k == "metadata" || k == "variable" then
        for (key,value) in entries v do
          opts := opts ++ [(k,key ++ ":" ++ unquote value)]
      else if k == "verbosity" then
        if v == "INFO" then opts := opts ++ [("verbose","true")]
        if v == "ERROR" then opts := opts ++ [("quiet","true")]
      else if syntaxTable.any (·.1 == k) then
        opts := opts ++ vs.map fun a => (if k == "filter" && a.endsWith ".lua" then "lua-filter" else k,a)
      else throw (fail 64 ("Error parsing " ++ path ++ ":\nAeson exception:\nError in $: Unknown option " ++ quote name))
  return {raw with opts := opts ++ raw.opts, files := fs ++ raw.files}

def inl (o : Opt) (s : String) := node "MetaInlines" (Inline.parse o {} s)
def markdown (o : Opt) (s : String) := Markdown.read Inline.parse Inline.parseAttr o s

def value (o : Opt) : Nat → String → J
  | 0,x => tag "MetaString" (.str x)
  | d+1,x =>
    let s := trim x
    let v := s.toLower
    if ["null","~",""].contains v then tag "MetaString" (.str "")
    else if ["yes","true","on","no","false","off"].contains v then tag "MetaBool" (.bool (["yes","true","on"].contains v))
    else if let some vs := many? s then node "MetaList" (vs.map (value o d))
    else if s.startsWith "|" || s.startsWith ">" then
      let body := String.intercalate (if s.startsWith "|" then "\n" else " ") ((s.splitOn "\n").drop 1)
      node "MetaBlocks" (markdown o body).blocks
    else if x.startsWith "\n" && s.contains ": " then
      tag "MetaMap" (.obj ((entries s).map fun (k,y) => (k,value o d y)))
    else inl o (unquote (s.replace "\n" " "))

def yaml (o : Opt) (s : String) : Check Meta := do
  let mut m := []
  for (k,v) in entries s do
    if v.startsWith "[" && !v.endsWith "]" then
      throw (fail 64 ("Error parsing YAML metadata at (line 1, column 1):\nYAML parse exception at line " ++ toString ((rtrim s).splitOn "\n").length.succ ++ ", column 0,\nwhile parsing a flow sequence:\ndid not find expected ',' or ']'"))
    if !k.endsWith "_" then m := set m k (value o 32 v)
  return m

def readMd (o : Opt) (s : String) : Check Doc := do
  let mut ls := s.splitOn "\n"
  let mut m := []
  if o.ext "pandoc_title_block" then
    for k in ["title","author","date"] do
      let first::rest := ls | break
      if !first.startsWith "%" then break
      let ext := rest.takeWhile fun l => l.startsWith " " && trim l != ""
      ls := rest.drop ext.length
      let line := trim (String.intercalate (if k == "author" then ";" else "\n") (drop 1 first::ext.map trim))
      if line != "" then
        let val := if k == "author" then node "MetaList" (((line.splitOn ";").map trim).filter (· != "") |>.map (inl o)) else inl o line
        m := set m k val
  if o.ext "yaml_metadata_block" && s.contains "---" then
    let mut acc := []
    let mut blank := true
    for _ in ls do
      let l::rest := ls | break
      if blank && rtrim l == "---" && trim (rest.headD "") != "" then
        let body := rest.takeWhile (fun x => !["---","..."].contains (rtrim x))
        if body.length < rest.length && body.any (·.contains ':') then
          m := merge m (← yaml o (String.intercalate "\n" body))
          ls := rest.drop (body.length+1)
          blank := true
          continue
      acc := l::acc
      blank := trim l == ""
      ls := rest
    ls := acc.reverse
  let doc := markdown o (String.intercalate "\n" ls)
  return {doc with metadata := m}

def command (o : Opt) (files : KV) (d : Doc) : Check Doc := do
  let mut m := []
  for file in o.vals "metadata-file" do
    m := merge m (← yaml o ((files.lookup file).getD ""))
  let mut cli := []
  for s in o.vals "metadata" do
    let (k,v) := keyVal s
    let j := if ["true","false"].contains v.toLower then tag "MetaBool" (.bool (v.toLower == "true")) else tag "MetaString" (.str v)
    match cli.lookup k with
    | none => cli := (k,j)::cli
    | some x => cli := set cli k (node "MetaList" ((if x.t == "MetaList" then x.c.list else [x]) ++ [j]))
  return {d with metadata := merge (merge m d.metadata) cli}

def shift (o : Opt) (d : Doc) : Doc := Id.run do
  let byN := (o.get "shift-heading-level-by").toInt?.getD 0
  if byN == 0 then return d
  let mut md := d.metadata
  let mut bs := []
  for j in d.blocks do
    if j.t == "Header" then
      let n := Int.ofNat (j.arg 0).n + byN
      if n == 0 && bs.isEmpty then md := set md "title" (tag "MetaInlines" (j.arg 2))
      else if n <= 0 then bs := tag "Para" (j.arg 2)::bs
      else bs := node "Header" [.num n.toNat,j.arg 1,j.arg 2] :: bs
    else bs := j :: bs
  return {d with metadata := md,blocks := bs.reverse}

end Quill.Metadata

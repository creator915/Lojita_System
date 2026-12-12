import Tags.Types
import Tags.Registry
import Tags.Config
import Tags.Listings
namespace Tags.Render
open Tags.Types Tags.Registry Tags.Config Tags.Listings

def quote (s : String) : String := Id.run do
  let mut r := "\""
  for x in s.toList do
    match x with
    | '\n' => r := r ++ "\\n"
    | '\t' => r := r ++ "\\t"
    | '\r' => r := r ++ "\\r"
    | '"' | '\\' => r := (r.push '\\').push x
    | _ =>
      if x.toNat < 32 then
        let hex := "0123456789ABCDEF".toList
        r := ((r ++ "\\u00").push hex[x.toNat/16]!).push hex[x.toNat%16]!
      else r := r.push x
  return r.push '"'

def kv (key val : String) (raw := false) := quote key ++ ": " ++ if raw then val else quote val

def escape (s : String) := (((s.replace "\\" "\\\\").replace "\t" "\\t").replace "\n" "\\n").replace "\r" "\\r"

def cutLine (t : Tag) (line : String) : String :=
  if !t.truncate || !line.contains t.name || t.name == "" then line
  else take line ((left line t.name).length + t.name.length + 1)

def makePat (line : String) (nl back : Bool) (limit : Nat) : String := Id.run do
  let slash := if back then '?' else '/'
  let mut out := ""
  let mut anchored := nl
  for x in line.toList do
    if limit > 0 && out.utf8ByteSize >= limit then
      anchored := false
      break
    if x == slash || x == '\\' then out := out.push '\\'
    out := out.push x
  if out.endsWith "$" && out.utf8ByteSize >= line.utf8ByteSize then
    out := (out.dropEnd 1).toString ++ "\\$"
  return (String.singleton slash ++ "^" ++ out ++ (if anchored then "$" else "")).push slash

def compactLine (s : String) :=
  let str := compact s
  if str != "" && s != untrail s then str ++ " " else str

def isC (lang : String) := ["C","C++","CUDA","CPreProcessor"].contains lang
def isFileScope (t : Tag) := (t.file && isC t.lang) || t.extra == "fileScope"
def extraDesc (t : Tag) (qual := false) :=
  let xs := [(isFileScope t,"fileScope"),(t.kind == "file","inputFile"),
             (t.extra == "guest","guest"),(qual,"qualified"),(t.role != "","reference"),
             (t.extra == "subparser","subparser"),(t.extra == "anonymous","anonymous"),(t.extra == "arityAppended","arityAppended")]
  String.intercalate "," ((xs.filter Prod.fst).map Prod.snd)

def noValText (s : String) := if s == "" then "-" else s
def endText (t : Tag) := if t.endLine > 0 then toString t.endLine else ""
def nthText (t : Tag) := (t.nth.map toString).getD ""
def hasInherits (t : Tag) := t.inherits != "" || (t.lang == "Python" && t.k == "c")
def rolesText (t : Tag) := if t.role == "" then "def" else t.role

def xValue (t : Tag) (path line pat : String) (epoch : Nat) (k : String) : String :=
  match k with
  | "N" => t.name
  | "F" => path
  | "P" => pat
  | "C" => compactLine line
  | "K" | "z" => t.kind
  | "k" => t.k
  | "l" => t.lang
  | "s" | "Z" => t.scope
  | "p" => t.scopeKind
  | "n" => toString t.line
  | "e" => endText t
  | "T" => if t.kind == "file" then toString epoch else "0"
  | "R" => if t.role == "" then "D" else "R"
  | "r" => rolesText t
  | "E" => t.extra
  | "f" => if t.file then "file" else "-"
  | "S" => noValText t.signature
  | "m" => noValText t.impl
  | "a" => noValText t.access
  | "i" => if hasInherits t then t.inherits else "-"
  | "t" => noValText t.typeref
  | "o" => nthText t
  | "x" => t.xpath
  | _ => (t.fields.lookup k).getD ""

def xFormat (c : Cfg) (get : String → String) : Except String String := do
  let defFmt := if c.opt "format" "2" == "2" then "%-16N %-10K %4n %-16F %C" else "%-16N %4n %-16F %C"
  let fmt := if c.opt "_xformat" == "%" then defFmt else c.opt "_xformat" defFmt
  let xs := fmt.toList.toArray
  let mut i := 0
  let mut buf := ""
  for _ in [:xs.size] do
    if i >= xs.size then break
    let x := xs[i]!
    i := i+1
    if x != '%' then
      buf := buf.push x
      continue
    if xs[i]? == some '%' then
      buf := buf.push '%'
      i := i+1
      continue
    let rightAlign := xs[i]? != some '-'
    if !rightAlign then i := i+1
    let mut w := 0
    for _ in [i:xs.size] do
      let ch := xs[i]!
      if !ch.isDigit then break
      w := min 100000 (w*10 + ch.toNat - 48)
      i := i+1
    let mut id := ""
    if xs[i]? == some '{' then
      i := i+1
      for _ in [i:xs.size] do
        let ch := xs[i]!
        i := i+1
        if ch == '}' then break
        id := id.push ch
      let name := (id.splitOn ".").getLast?.getD id
      let some row := c.fields.find? (col · 1 == name) | throw ("No such field name: " ++ id)
      id := if col row 0 == "-" then name else col row 0
    else
      id := String.singleton (xs[i]?.getD ' ')
      i := i+1
      if !c.fields.any (col · 0 == id) then throw ("No such field letter: " ++ id)
    buf := buf ++ pad (get id) w rightAlign
  return buf

structure View where
  path : String
  flags : String
  pre : String
  epoch : Nat
  limit : Nat
  back : Bool
  format : String
  mode : String
  excmd : String
  deriving Inhabited

def view (c : Cfg) (path : String) (epoch : Nat) : View :=
  { path, epoch
    flags := String.join ((c.fields.filter fun r => col r 2 == "yes" && col r 3 == "NONE").map (col · 0))
    limit := (c.opt "pattern-length-limit").toNat?.getD 96
    back := c.on "back"
    pre := if c.on "put-field-prefix" then "UCTAGS" else ""
    format := c.opt "format" "2"
    mode := c.fmt
    excmd := c.excmd }

def json (v : View) (t : Tag) (pat : String) : String := Id.run do
  let f := v.flags
  let p := v.pre
  let file := t.kind == "file"
  let mut a := #[kv "_type" "tag"]
  if f.contains 'N' then a := a.push (kv "name" t.name)
  if f.contains 'F' then a := a.push (kv "path" v.path)
  if f.contains 'P' then a := a.push (kv "pattern" (if file then "false" else pat) file)
  if f.contains 'f' && t.file then a := a.push (kv "file" "true" true)
  if f.contains 'l' then a := a.push (kv "language" t.lang)
  if f.contains 'n' then a := a.push (kv "line" (toString t.line) true)
  if f.contains 't' && t.typeref != "" then a := a.push (kv "typeref" t.typeref)
  if f.contains 'K' || f.contains 'k' || f.contains 'z' then a := a.push (kv "kind" t.kind)
  if f.contains 'i' && hasInherits t then
    a := a.push (kv "inherits" (if t.inherits == "" then "false" else t.inherits) (t.inherits == ""))
  if f.contains 'a' && t.access != "" then a := a.push (kv "access" t.access)
  if f.contains 'm' && t.impl != "" then a := a.push (kv "implementation" t.impl)
  if f.contains 'S' && t.signature != "" then a := a.push (kv "signature" t.signature)
  if t.scope != "" then
    if f.contains 's' || f.contains 'Z' then a := a.push (kv (p ++ "scope") t.scope)
    if f.contains 's' || f.contains 'p' then a := a.push (kv (p ++ "scopeKind") t.scopeKind)
  if f.contains 'r' then a := a.push (kv (p ++ "roles") (rolesText t))
  if f.contains 'E' && t.extra != "" then a := a.push (kv (p ++ "extras") t.extra)
  if f.contains 'x' && t.xpath != "" then a := a.push (kv (p ++ "xpath") t.xpath)
  if f.contains 'e' && t.endLine != 0 then a := a.push (kv (p ++ "end") (endText t) true)
  if f.contains 'T' && file then a := a.push (kv (p ++ "epoch") (toString v.epoch) true)
  if f.contains 'o' && t.nth.isSome then a := a.push (kv (p ++ "nth") (nthText t) true)
  for (k,val) in t.fields do a := a.push (kv (p ++ k) val)
  return if a.size == 1 then "" else "{" ++ String.intercalate ", " a.toList ++ "}\n"

def ctags (v : View) (t : Tag) (pat : String) (num : Nat) : String := Id.run do
  let f := v.flags
  let p := v.pre
  let line := toString t.line
  let cmd := if t.kind == "file" || v.excmd == "number" then toString num
    else if v.excmd == "combineV2" then line ++ ";" ++ pat else pat
  let esc := if v.mode == "e-ctags" then id else escape
  let start := esc t.name ++ "\t" ++ esc v.path ++ "\t" ++ cmd
  if v.format != "2" then return start ++ "\n"
  let mut a := ""
  if f.contains 'k' || f.contains 'K' || f.contains 'z' then
    a := "\t" ++ (if f.contains 'z' then "kind:" else "") ++
      (if f.contains 'K' || !f.contains 'k' then t.kind else t.k)
  if f.contains 'n' then a := a ++ "\tline:" ++ line
  if f.contains 'l' then a := a ++ "\tlanguage:" ++ t.lang
  if (f.contains 's' || f.contains 'Z') && t.scope != "" then
    a := a ++ "\t" ++ (if f.contains 'Z' then p ++ "scope:" else "") ++ t.scopeKind ++ ":" ++ esc t.scope
  if f.contains 't' && t.typeref != "" then a := a ++ "\ttyperef:" ++ esc t.typeref
  if f.contains 'f' && t.file then a := a ++ "\tfile:"
  if f.contains 'i' && hasInherits t then a := a ++ "\tinherits:" ++ esc t.inherits
  if f.contains 'a' && t.access != "" then a := a ++ "\taccess:" ++ t.access
  if f.contains 'm' && t.impl != "" then a := a ++ "\timplementation:" ++ t.impl
  if f.contains 'S' && t.signature != "" then a := a ++ "\tsignature:" ++ esc t.signature
  if f.contains 'r' then a := a ++ "\t" ++ p ++ "roles:" ++ rolesText t
  if f.contains 'E' && t.extra != "" then a := a ++ "\t" ++ p ++ "extras:" ++ t.extra
  if f.contains 'x' && t.xpath != "" then a := a ++ "\t" ++ p ++ "xpath:" ++ esc t.xpath
  if f.contains 'e' && t.endLine != 0 then a := a ++ "\t" ++ p ++ "end:" ++ endText t
  if f.contains 'T' && t.kind == "file" then a := a ++ "\t" ++ p ++ "epoch:" ++ toString v.epoch
  if f.contains 'o' && t.nth.isSome then a := a ++ "\t" ++ p ++ "nth:" ++ nthText t
  for (k,val) in t.fields do a := a ++ "\t" ++ p ++ k ++ ":" ++ esc val
  return start ++ (if a.isEmpty then "" else ";\"" ++ a) ++ "\n"

def extraFields (s : Src) (t : Tag) : List (String × String) := Id.run do
  let mut fields := t.fields
  let raw := trim (s.line t.line)
  let ws := words raw
  if isC t.lang && t.k == "d" && t.role == "" then
    let rest := right (right raw "define") t.name
    let val := if rest.startsWith "(" then right rest ")" else rest
    fields := fields ++ [("macrodef",trim val)]
  if isC t.lang && ["f","m","p","v","l","x"].contains t.k then
    let props := ["inline","extern","static","virtual","consteval","constexpr","constinit","mutable","explicit","friend","export"].filter ws.contains
    let props := if t.signature.endsWith " const" then props ++ ["const"] else props
    if !props.isEmpty then fields := fields ++ [("properties",String.intercalate "," props)]
  if t.lang == "C++" && t.k == "g" && raw.contains "enum class" then fields := fields ++ [("properties","scopedenum")]
  if t.lang == "C++" && ["c","s","f","p"].contains t.k then
    let tmp := if raw.startsWith "template" then raw else if t.line > 1 then trim (s.line (t.line-1)) else ""
    if tmp.startsWith "template" then fields := fields ++ [("template","<" ++ left (right tmp "<") ">" ++ ">")]
  if t.lang == "TypeScript" && ws.contains "static" && t.scope != "" then
    fields := fields ++ [("properties","static")]
  if t.lang == "Go" && t.k == "f" && raw.startsWith "func (" then
    fields := fields ++ [("receiver",ident (drop raw 6))]
  return fields

def expandTags (c : Cfg) (s : Src) (ts : List Tag) : List Tag := Id.run do
  let mut out := #[]
  let kinds := c.kindRows s.lang
  let features := (c.extras.filter (col · 2 == "yes")).map (col · 1)
  for raw in ts do
    let l := if raw.lang == "" then s.lang else raw.lang
    let rows := if l == s.lang then kinds else c.kindRows l
    let r := ((rows.find? (col · 2 == raw.kind)).orElse fun _ => rows.find? (col · 1 == raw.k)).getD []
    if col r 3 == "no" || !c.enabled l then continue
    if raw.name == "" && !features.contains "nulltag" then continue
    if raw.role != "" && (!features.contains "reference" || !c.roleOn l raw.k raw.role) then continue
    let t := {raw with lang := l, k := r[1]?.getD raw.k, kind := if col r 2 != "" then col r 2 else raw.kind}
    if isFileScope t && !features.contains "fileScope" then continue
    if t.extra != "" && t.extra != "singleton" && !features.contains t.extra then continue
    let fields := if c.fmt == "xref" then extraFields s t else (extraFields s t).filter fun pair => c.field pair.1 l
    let t := {t with fields}
    out := out.push { t with extra := extraDesc t }
    if features.contains "qualified" && (t.scope != "" || t.qual.isSome) then
      let sep := if isC l || l == "Rust" then "::" else "."
      let custom := !languages.contains l
      let name := if custom || l == "Fortran" then "" else t.qual.getD (joinScope t.scope t.name sep)
      if name != "" && name != t.name then out := out.push {t with name, extra := extraDesc t true, endLine := if l == "Java" then 0 else t.endLine}
  if features.contains "inputFile" then
    out := out.push { tag ((s.path.splitOn "/").getLast?.getD s.path) 1 "F" with
      kind := "file", lang := s.lang, extra := "inputFile", endLine := s.lines.size }
  return out.toList

def etags (s : Src) (v : View) (ts : List Tag) : String := Id.run do
  let mut offsets := #[0]
  for l in s.content.splitOn "\n" do offsets := offsets.push (offsets.back! + l.utf8ByteSize + 1)
  let mut buf := ""
  for t in ts do
    let raw := if t.kind == "file" then "" else cutLine t (s.line t.line)
    buf := buf ++ raw ++ "\x7f" ++ t.name ++ "\x01" ++ toString t.line ++ "," ++ toString (offsets[t.line-1]?.getD 0) ++ "\n"
  return "\x0c\n" ++ v.path ++ "," ++ toString buf.utf8ByteSize ++ "\n" ++ buf

def directive (s : Src) (v : View) (n : Nat) : View × Nat := Id.run do
  let mut file := v.path
  let mut num := n
  for i in [:n-1] do
    let l := trim (s.lines[i]?.getD "")
    if l.startsWith "#" then
      let w := words ((drop l 1).replace "line " "")
      if let some k := (col w 0).toNat? then
        num := k + n - i - 2
        if (col w 1).startsWith "\"" then file := longName (col w 1)
  return ({v with path := file}, num)

def linesFor (c : Cfg) (s : Src) (v : View) (tags : List Tag) : List String := Id.run do
  let ts := expandTags c s tags
  if c.fmt == "etags" then return [etags s v ts]
  let mut out := #[]
  for t in ts do
    let raw := s.line t.line
    let line := cutLine t raw
    let nl := line == raw && (!t.truncate || raw.endsWith t.name) && (t.line < s.lines.size || s.content.endsWith "\n")
    let pat := makePat line nl v.back v.limit
    let (v,num) := if c.on "line-directives" && isC t.lang then directive s v t.line else (v,t.line)
    let rendered := match c.fmt with
    | "xref" => (xFormat c (xValue t v.path raw pat v.epoch)).toOption.getD "" ++ "\n"
    | "json" => json v t pat
    | _ => ctags v t pat num
    if rendered != "" then out := out.push rendered
  return out.toList

def sortLines (c : Cfg) (ls : List String) : List String := Id.run do
  if c.sort == 0 || c.fmt == "etags" then return ls
  let sorted := if c.sort == 2 then
      ((ls.map (fun l => (l.toUpper,l))).mergeSort (fun a b => a.1 ≤ b.1)).map Prod.snd
    else ls.mergeSort (· ≤ ·)
  let mut out := #[]
  for s in sorted do
    let same := if c.sort == 2 then out.back?.any (fun (x : String) => x.toUpper == s.toUpper)
      else out.back? == some s
    if !same then out := out.push s
  return out.toList

end Tags.Render

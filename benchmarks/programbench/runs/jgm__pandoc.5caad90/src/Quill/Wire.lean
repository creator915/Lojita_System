import Quill.Types
namespace Quill.Wire
open Quill.Types

def hex (n : Nat) : String := Id.run do
  let mut s := ""
  for k in [0:8] do
    let d := n / (16 ^ (7-k)) % 16
    if d != 0 || s != "" || k == 7 then
      s := s.push (Char.ofNat (d + if d < 10 then 48 else 55))
  return s

def quote (s : String) : String :=
  (s.toList.foldl (fun a c => match c with
    | '"' => a ++ "\\\""
    | '\\' => a ++ "\\\\"
    | '\n' => a ++ "\\n"
    | '\r' => a ++ "\\r"
    | '\t' => a ++ "\\t"
    | _ => if c.toNat < 32 then a ++ "\\u00" ++ (if c.toNat < 16 then "0" else "") ++ (hex c.toNat).toLower else a.push c) "\"").push '"'

def encodeAux : Nat → J → String
  | 0,_ => "null"
  | n+1,j =>
    match j with
    | .str s => quote s
    | .null => "null"
    | .arr xs => "[" ++ String.intercalate "," (xs.map (encodeAux n)) ++ "]"
    | .obj xs => "{" ++ String.intercalate "," (xs.map fun (k,v) => quote k ++ ":" ++ encodeAux n v) ++ "}"
    | other => other.s

def encode := encodeAux 512
def docValue (d : Doc) : J :=
  .obj [("pandoc-api-version",.arr [.num 1,.num 23,.num 1,.num 2]),
        ("meta",.obj (d.metadata.mergeSort fun a b => a.1 <= b.1)),("blocks",.arr d.blocks)]

abbrev Input := List Char
def ws (cs : Input) := cs.dropWhile Char.isWhitespace
def jerr (cs : Input) (want : String) :=
  "Unexpected " ++ (if cs.isEmpty then "end-of-input" else quote (String.ofList (cs.take 100))) ++ ", expecting " ++ want
def unhex (cs : List Char) := cs.foldl (fun n c => n * 16 + (if c.isDigit then c.toNat - 48 else c.toLower.toNat - 87)) 0

def stringAux : Nat → Input → String → Except String (String × Input)
  | _, '"'::xs, s => .ok (s,xs)
  | n+1, '\\'::'u'::a::b::c::d::xs,s =>
    let u := unhex [a,b,c,d]
    match xs with
    | '\\'::'u'::e::f::g::h::ys =>
      if u >= 0xd800 && u < 0xdc00 then
        stringAux n ys (s.push (Char.ofNat ((u - 0xd800)*1024 + unhex [e,f,g,h] + 0x10000 - 0xdc00)))
      else stringAux n xs (s.push (Char.ofNat u))
    | _ => stringAux n xs (s.push (Char.ofNat u))
  | n+1, '\\'::c::xs,s =>
    stringAux n xs (s.push (match c with | 'n' => '\n' | 't' => '\t' | 'r' => '\r' | 'b' => Char.ofNat 8 | 'f' => Char.ofNat 12 | _ => c))
  | n+1, c::xs,s => stringAux n xs (s.push c)
  | _,_,_ => .error "Unexpected end-of-input, expecting string character"

def jsonAux : Nat → Nat → Input → Except String (J × Input)
  | 0,_,_ => .error "JSON nesting limit exceeded"
  | depth+1,size,cs => do
    let s := ws cs
    match s with
    | '"'::xs =>
      let (v,t) ← stringAux size xs ""
      return (.str v,t)
    | 'n'::'u'::'l'::'l'::xs => return (.null,xs)
    | 't'::'r'::'u'::'e'::xs => return (.bool true,xs)
    | 'f'::'a'::'l'::'s'::'e'::xs => return (.bool false,xs)
    | '{'::xs | '['::xs =>
      let obj := s.head? == some '{'
      let close := if obj then '}' else ']'
      let mut fields : Meta := []
      let mut vals := []
      let mut remn := ws xs
      for _ in [:size] do
        if remn.head? == some close then break
        let mut key := ""
        if obj then
          let '"' :: rest := remn | throw (jerr remn "record key literal or }")
          let (k,r) ← stringAux size rest ""
          let ':' :: t := ws r | throw (jerr (ws r) ":")
          key := k
          remn := t
        let (v,r) ← jsonAux depth size remn
        if obj then fields := (key,v)::fields else vals := v::vals
        remn := ws r
        if remn.head? == some close then break
        let ','::t := remn | throw (jerr remn (if obj then ", or }" else ", or ]"))
        remn := ws t
      return (if obj then .obj fields.reverse else .arr vals.reverse,remn.drop 1)
    | c::_ =>
      if c.isDigit || c == '-' then
        let digits := s.takeWhile fun a => a.isDigit || "-.eE+".contains a
        let num := String.ofList digits
        return (match num.toNat? with | some k => .num k | none => .decimal num,s.drop digits.length)
      throw (jerr s "JSON value")
    | [] => throw (jerr s "JSON value")

def json (s : String) : Except String J := do
  let (v,r) ← jsonAux 512 (s.length+1) s.toList
  if !(ws r).isEmpty then throw (jerr (ws r) "end-of-input")
  return v

def readJson (s : String) : Except String Doc := do
  let j ← json (rtrim s ++ "\n\n")
  let .obj fs := j | throw "Error in $: mempty"
  let some ver := fs.lookup "pandoc-api-version" | throw "Error in $: JSON missing pandoc-api-version."
  if (ver.idx 0).n != 1 || (ver.idx 1).n != 23 then
    throw ("Error in $: Incompatible API versions: encoded with " ++ encode ver ++ " but attempted to decode with [1,23,1,2].")
  let some m := fs.lookup "meta" | throw "Error in $: key \"meta\" not found"
  let some bs := fs.lookup "blocks" | throw "Error in $: key \"blocks\" not found"
  let tags := "Plain, Para, LineBlock, CodeBlock, RawBlock, BlockQuote, OrderedList, BulletList, DefinitionList, Header, HorizontalRule, Table, Figure, Div"
  for b in bs.list, i in [:bs.list.length] do
    if !(tags.splitOn ", ").contains b.t then
      throw ("Error in $.blocks[" ++ toString i ++ "]: When parsing Text.Pandoc.Definition.Block expected an Object with a tag field where the value is one of [" ++ tags ++ "], but got " ++ b.t ++ ".")
  return {metadata := m.fields,blocks := bs.list}

def csvRows (sep : Char) (s : String) : Except String (List (List String)) := do
  let mut rows := []
  let mut row := []
  let mut cell := ""
  let mut quoted := false
  let mut closing := false
  for c in (s ++ "\n").toList do
    if quoted then
      if c == '"' then
        if closing then
          cell := cell.push c
          closing := false
        else closing := true
        continue
      if !closing then
        cell := cell.push c
        continue
      quoted := false
      closing := false
    if c == sep || c == '\n' then
      if c == '\n' then
        if cell != "" || !row.isEmpty then rows := (cell::row).reverse :: rows
        row := []
      else row := cell :: row
      cell := ""
    else if c == '"' && cell == "" then quoted := true
    else if !c.isWhitespace || !cell.isEmpty then cell := cell.push c
  if quoted then throw ("Error at \"csv\" (line " ++ toString ((rtrim s).splitOn "\n").length.succ.succ ++ ", column 1):\nunexpected end of input")
  return rows.reverse

def csvText (s : String) : List J :=
  let xs := (s.splitOn "\n").map fun line =>
    let parts := (words line).map str
    parts.intersperse (tag "Space") ++ (if line.endsWith " " then [tag "Space"] else [])
  (xs.intersperse [tag "LineBreak"]).flatten

def readCsv (sep : Char) (s : String) : Except String Doc := do
  let h::rows ← csvRows sep s | return {}
  let a := tag "AlignDefault"
  let mkRow := fun (r : List String) =>
    let cells := (List.range h.length).map fun i =>
      let xs := csvText (r[i]?.getD "")
      J.arr [noAttr,a,.num 1,.num 1,.arr (if xs.isEmpty then [] else [node "Plain" xs])]
    J.arr [noAttr,.arr cells]
  return { blocks := [node "Table" [noAttr,.arr [.null,.arr []],
    .arr (h.map fun _ => .arr [a,tag "ColWidthDefault"]),
    .arr [noAttr,.arr [mkRow h]],.arr [.arr [noAttr,.num 0,.arr [],.arr (rows.map mkRow)]],.arr [noAttr,.arr []]]] }

end Quill.Wire

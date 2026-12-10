import Tmd.Types
import Tmd.Unicode
import Tmd.Head
import Tmd.Links
namespace Tmd.QSelect

open Tmd.Types

private def chars (cs : List Char) := String.ofList cs

private def ws (c : Char) : Bool :=
  let n := c.toNat
  c.isWhitespace || n == 11 || n == 12 || n == 0x85 || n == 0xa0 || n == 0x1680 ||
  (n >= 0x2000 && n <= 0x200a) || n == 0x2028 || n == 0x2029 || n == 0x202f ||
  n == 0x205f || n == 0x3000

private def wordsOf (s : String) : List String :=
  (s.splitToList ws).filter (!·.isEmpty)

private def asciiPunct (c : Char) : Bool :=
  let n := c.toNat
  (n >= 33 && n <= 47) || (n >= 58 && n <= 64) || (n >= 91 && n <= 96) || (n >= 123 && n <= 126)

private def unescapeChars : List Char → List Char
  | '\\' :: c :: cs =>
    if asciiPunct c then c :: unescapeChars cs else '\\' :: c :: unescapeChars cs
  | c :: cs => c :: unescapeChars cs
  | [] => []

private def objectOf (tag : String) (fields : List (String × J)) : J :=
  .obj (("type",.str tag)::fields)

private def mkCode (n last : Nat) (lang body : String) : V :=
  let langJ := if lang.isEmpty then J.null else J.str lang
  -- The query representation uses 1 for both lines, unlike the CLI block
  -- representation. The actual source span stays on V for associations.
  .atom (objectOf "code" [("language",langJ),("content",.str body),("start_line",.nat 1),("end_line",.nat 1)])
    body ("```"++lang++"\n"++body++"\n```") ("```" ++ lang ++ "\n" ++ body ++ "\n```") body n last

private def asStrings (xs : List String) : J := .arr (xs.map J.str)

private def mkTable (n last : Nat) (hdr : List String) (rows : List (List String)) : V :=
  let t := "Table("++toString hdr.length++"x"++toString rows.length++")"
  let row := fun (xs : List String) => "| " ++ String.intercalate " | " (xs.map (fun s => s.replace "|" "\\|")) ++ " |"
  let m := String.intercalate "\n" ((hdr :: List.replicate hdr.length "---" :: rows).map row)
  .atom (objectOf "table" [("headers",asStrings hdr),("rows",.arr (rows.map asStrings))]) t m m t n last

private def mkList (n last first : Nat) (ordered : Bool) (items : List (Option Bool × String)) : V :=
  let js := items.map (fun (check,s) =>
    J.obj [("content",.str s),("checked",(check.map J.bool).getD .null)])
  let t := String.intercalate "\n" (items.map Prod.snd)
  let m := String.intercalate "\n" (items.zipIdx.map (fun ((check,s),i) =>
    (if ordered then toString (i+1) ++ ". " else "- ") ++
      (match check with | none => "" | some true => "[x] " | some false => "[ ] ") ++ s))
  .atom (objectOf "list" [("ordered",.bool ordered),("items",.arr js)]) t m m t n last

private def fromHeading (h : H) : V :=
  let title := h.title
  .atom (objectOf "heading" [("level",.nat h.level),("text",.str title),("line",.nat h.queryLine)])
    title (rep h.level '#' ++ " " ++ title) h.raw h.body h.byteStart (h.byteStart+h.raw.utf8ByteSize-1)

private def stringVal? : J → Option String
  | .str s => some s
  | _ => none

private def strList? : J → Option (List String)
  | .arr xs => xs.mapM stringVal?
  | _ => none

-- If the block decoder supplies an already decoded leaf for a block class
-- absent from the source projection, its fields can be used directly. More
-- elaborate, section-specific JSON shapes are not themselves query values.
private def decodedLeaf? (b : J) : Option V := do
  let n := (b.field "start_line").asStr.toNat?.getD 1
  let last := (b.field "end_line").asStr.toNat?.getD n
  match (b.field "type").asStr with
  | "code" | "code_block" =>
    let body ← stringVal? (b.field "content")
    return mkCode n last (b.field "language").asStr body
  | "table" =>
    let hdr ← strList? (b.field "headers")
    let .arr rows := b.field "rows" | none
    let rs ← rows.mapM strList?
    return mkTable n last hdr rs
  | "list" =>
    let .bool ordered := b.field "ordered" | none
    let .arr rows := b.field "items" | none
    let items ← rows.mapM (fun r => do
      let s ← stringVal? (r.field "content")
      let c := match r.field "checked" with | .bool v => some v | _ => none
      return (c,s))
    return mkList n last 1 ordered items
  | _ => none

def build (src : String) (hs : List H) (blocks : List J) : QDoc :=
  let numLines := (src.splitOn "\n").length
  let leaves := blocks.filterMap fun b =>
    if (b.field "type").asStr == "image" then
      let alt := (b.field "alt").asStr
      let m := "!["++alt++"]("++(b.field "src").asStr++")"
      some (V.atom b alt m m alt 1 numLines)
    else decodedLeaf? b
  let vals := hs.map fromHeading ++ Links.links src ++ leaves
  let words := (wordsOf src).length
  let rootJ := objectOf "document" [("heading_count",.nat hs.length),("word_count",.nat words)]
  let summary := "Document: "++toString hs.length++" headings, "++toString words++" words"
  ⟨.atom rootJ src summary summary src 1 numLines, vals⟩

private def valOf : Nat → J → V
  | 0, _ => V.null
  | _+1, .null => V.null
  | _+1, .bool b => V.bool b
  | _+1, .str s => V.str s
  | _+1, .num s =>
    match s.toNat? with
    | some n => V.num n
    | none => .atom (.num s) s s s s 0 0
  | n+1, .arr xs => .array (xs.map (valOf n))
  | n+1, .obj xs => .object (xs.map fun (k,j) => (k,valOf n j))

private def getField? (v : V) (key : String) : Option V := match v with
  | .atom (.obj fs) .. => (fs.find? (·.1 == key)).map (fun p => valOf 512 p.2)
  | .object fs => (fs.find? (·.1 == key)).map Prod.snd
  | _ => none

private def slug (s : String) : String := Head.slug (s.replace "_" "-")

private def property? (v : V) (k : String) : Option V :=
  let j := v.toJson
  let items := (j.field "items").asArr
  if let .object xs := v then (xs.find? (·.1 == k)).map Prod.snd else
  match v.kind,k with
  | "document","content" | "document","text" | "heading","content" | "code","content" => some (.str v.content)
  | "document","words" | "document","word_count" => getField? v "word_count"
  | "document","heading_count" => getField? v "heading_count"
  | "heading","md" | "heading","markdown" => some (.str v.md)
  | "heading","text" | "code","text" | "link","text" | "image","text" => some (.str v.text)
  | "heading","level" | "heading","line" | "code","language" | "code","start_line"
  | "code","end_line" | "link","url" | "image","alt" | "image","src" | "image","title"
  | "table","rows" | "list","ordered" => getField? v k
  | "link","type" => getField? v "link_type"
  | "heading","offset" | "link","offset" => some (.num v.start)
  | "heading","slug" => some (.str (slug v.text))
  | "code","lang" => getField? v "language"
  | "table","columns" | "table","cols" => some (.num (j.field "headers").asArr.length)
  | "list","items" => some (.array (items.map fun b => V.str (b.field "content").asStr))
  | "list","count" | "list","length" => some (.num items.length)
  | "image","url" => getField? v "src"
  | _, _ => none

private def err (s : String) := "error: " ++ s ++ "\n\n"

private def propErr (k : String) (v : V) := err ("Property '" ++ k ++ "' not found on " ++ v.kind)

private def selectorKind : String → Option String
  | "h" | "headings" | "headers" | "header" | "heading" | "h1" | "h2" | "h3" | "h4" | "h5" | "h6" => some "heading"
  | "code" | "codeblock" | "codeblocks" | "pre" => some "code"
  | "link" | "links" | "anchor" | "a" => some "link"
  | "img" | "images" | "image" => some "image"
  | "table" | "tables" => some "table"
  | "ol" | "ul" | "lists" | "list" => some "list"
  | "p" | "para" | "paragraphs" | "paragraph" => some "paragraph"
  | "blockquote" | "blockquotes" | "quotes" | "quote" | "bq" => some "blockquote"
  | _ => none

private inductive Axis where | global | child | descendant
  deriving BEq

private def directOnly (hs : List V) : List V := Id.run do
  let mut rev := []
  let mut skipEnd : Option Nat := none
  for h in hs do
    if !(skipEnd.any (fun n => h.start <= n)) then
      rev := h :: rev
      skipEnd := some h.stop
  return rev.reverse

private def pool (doc : QDoc) (v : V) (axis : Axis) (kind : String) : List V :=
  let all := doc.elems.filter (·.kind == kind)
  if axis == .global then all
  else if v.kind == "document" then []
  else if v.kind == "heading" then
    if kind == "heading" then
      let within := all.filter (fun h => v.start < h.start && h.start <= v.stop)
      if axis == .child then directOnly within else within
    -- The query's section traversal exposes the block collection for each
    -- matching heading, but does not expose inline links as section children.
    else if kind == "code" then all
    else []
  else []

private def selectKind (doc : QDoc) (v : V) (axis : Axis) (k kind : String) : List V :=
  let xs := pool doc v axis kind
  if ["h1","h2","h3","h4","h5","h6"].contains k then
    let lev := (k.drop 1).toString
    xs.filter (fun h => (h.toJson.field "level").asStr == lev)
  else xs

private def unquote (s : String) : String :=
  match (strip s).toList with
  | c :: tail =>
    if (c == '"' || c == '\'') && tail.getLast? == some c then chars (unescapeChars tail.dropLast)
    else strip s
  | [] => ""

private def quoted (s : String) := s.startsWith "\"" || s.startsWith "'"

private def testAttr (v : V) (key op lit : String) : Bool :=
  let k := (strip key |>.dropPrefix ".").toString
  match property? v k with
  | none => false
  | some x =>
    let a := x.text
    let b := unquote lit
    match op with
    | "=" | "==" | ":" => a == b
    | "!=" => a != b
    | "*=" | "~=" | "~" => (Unicode.lower a).contains (Unicode.lower b)
    | "^=" => a.startsWith b
    | "$=" => a.endsWith b
    | _ =>
      match a.toInt?, b.toInt? with
      | some i, some j =>
        match op with | "<=" => i <= j | ">=" => i >= j | "<" => i < j | ">" => i > j | _ => false
      | _, _ => false

private def attrFilter? (v : V) (s : String) : Option Bool := do
  if quoted s then none else
  let ops := ["!=","<=",">=","^=","$=","*=","~=","==","=","<",">","~",":"]
  let op ← ops.find? (fun op => s.contains op)
  let (key :: more) := s.splitOn op | none
  if key.isEmpty || more.isEmpty then none else
    some (testAttr v key op (String.intercalate op more))

private def namedFilter (v : V) (raw : String) : Bool :=
  let pat := unquote raw
  if !quoted raw && v.kind == "link" && ["external","relative","anchor"].contains pat then
    (v.toJson.field "link_type").asStr == pat
  else if quoted raw then Unicode.lower v.text == Unicode.lower pat
  else (Unicode.lower v.text).contains (Unicode.lower pat)

private def signedPos (len : Nat) (i : Int) : Int := if i < 0 then (len : Int) + i else i

private def nthAt {α : Type} (xs : List α) (i : Int) : List α :=
  let j := signedPos xs.length i
  if j < 0 then [] else xs[j.toNat]?.toList

private def bound (len fallback : Nat) (i : Option Int) :=
  (i.map (fun n => min len (signedPos len n).toNat)).getD fallback

private def sliced {α : Type} (xs : List α) (lo hi : Option Int) : List α :=
  let len := xs.length
  let i := bound len 0 lo
  let j := bound len len hi
  (xs.drop i).take (j-i)

private def slice? (s : String) : Option (Option Int × Option Int) := do
  let [a,b] := s.splitOn ":" | none
  let i ← if (strip a).isEmpty then some none else (strip a).toInt?.map some
  let j ← if (strip b).isEmpty then some none else (strip b).toInt?.map some
  return (i,j)

private def iterateVal : V → List V
  | .array xs => xs
  | .object xs => xs.map Prod.snd
  | v => [v]

private def indexVal (v : V) (i : Int) : List V :=
  match v with
  | .array xs => nthAt xs i
  | .atom (.str s) .. => (nthAt s.toList i).map (fun c => V.str (String.singleton c))
  | _ => nthAt [v] i

private def sliceVal (v : V) (lo hi : Option Int) : List V :=
  match v with
  | .array xs => [.array (sliced xs lo hi)]
  | .atom (.str s) .. => [V.str (chars (sliced s.toList lo hi))]
  | _ => sliced [v] lo hi

private def bracket (container : Bool) (xs : List V) (arg : String) : Except String (List V) :=
  let s := strip arg
  if s.isEmpty then return if container then xs.flatMap iterateVal else xs
  else if let some i := s.toInt? then return if container then xs.flatMap (indexVal · i) else nthAt xs i
  else if let some (lo,hi) := slice? s then
    return if container then xs.flatMap (sliceVal · lo hi) else sliced xs lo hi
  else if container && quoted s then
    let k := unquote s
    xs.mapM (fun x => match property? x k with | some z => .ok z | none => .error (propErr k x))
  else return xs.filter (namedFilter · s)

private structure Sel where
  name : String
  args : List String

-- '>' and '>>' are operators only outside filter brackets. Keep bracket
-- expressions opaque here (including quoted brackets and comparison signs).
private def splitPath (a : Axis) (depth : Nat) (quote : Option Char) (escaped : Bool)
    (buf : String) (rev : List (Axis × String)) : List Char → Except String (List (Axis × String))
  | [] =>
    if depth != 0 || quote.isSome then .error (err "Unclosed selector filter")
    else if (strip buf).isEmpty then .error (err "Expected a selector")
    else .ok (((a,strip buf) :: rev).reverse)
  | c :: cs =>
    if escaped then splitPath a depth quote false (buf.push c) rev cs
    else if c == '\\' then splitPath a depth quote true (buf.push c) rev cs
    else if let some q := quote then
      splitPath a depth (if c == q then none else quote) false (buf.push c) rev cs
    else if depth != 0 && (c == '"' || c == '\'') && !(buf.toList.getLast?.any Char.isAlphanum) then
      splitPath a depth (some c) false (buf.push c) rev cs
    else if c == '[' then splitPath a (depth+1) none false (buf.push c) rev cs
    else if c == ']' then
      if depth == 0 then .error (err "Unexpected ']'")
      else splitPath a (depth-1) none false (buf.push c) rev cs
    else if depth == 0 && c == '>' then
      if a == .child && buf.isEmpty then splitPath .descendant 0 none false "" rev cs
      else
        let left := strip buf
        let piece := if left.isEmpty && rev.isEmpty then "." else left
        if piece.isEmpty then .error (err "Expected a selector")
        else splitPath .child 0 none false "" ((a,piece)::rev) cs
    else splitPath a depth none false (buf.push c) rev cs

private def readArg (depth : Nat) (quote : Option Char) (buf : String) :
    List Char → Except String (String × List Char)
  | [] => .error (err "Unclosed selector filter")
  | '\\' :: c :: rest => readArg depth quote ((buf.push '\\').push c) rest
  | c :: rest =>
    if let some q := quote then
      readArg depth (if c == q then none else quote) (buf.push c) rest
    else if (c == '"' || c == '\'') && !(buf.toList.getLast?.any Char.isAlphanum) then
      readArg depth (some c) (buf.push c) rest
    else if c == '[' then readArg (depth+1) none (buf.push c) rest
    else if c == ']' then
      if depth == 0 then .ok (buf,rest)
      else readArg (depth-1) none (buf.push c) rest
    else readArg depth none (buf.push c) rest

private def moreArgs : Nat → List Char → List String → Except String (List String × List Char)
  | 0, cs, rev => return (rev.reverse,cs)
  | n+1, '[' :: cs, rev => do
    let (arg,tail) ← readArg 0 none "" cs
    moreArgs n (tail.dropWhile ws) (arg::rev)
  | _+1, cs, rev => return (rev.reverse,cs)

private def selsAux : Nat → List Char → Except String (List Sel)
  | 0, _ => .error (err "Expected a selector")
  | n+1, cs => do
    let name := cs.takeWhile (fun c => c != '[' && c != '.' && !ws c)
    let (args,tail) ← moreArgs (n+1) ((cs.drop name.length).dropWhile ws) []
    let sel : Sel := ⟨chars name,args⟩
    match tail with
    | [] => return [sel]
    | '.' :: rest => return sel :: (← selsAux n rest)
    | _ => .error (err ("Unexpected input '" ++ chars tail ++ "'"))

private def sels (s : String) : Except String (List Sel) :=
  match (strip s).toList with
  | '.' :: cs => selsAux (cs.length+1) cs
  | '[' :: cs => selsAux (cs.length+2) ('[' :: cs)
  | _ => .error (err ("Expected selector starting with '.', got '" ++ s ++ "'"))

private def assocChildren? (v : V) (axis : Axis) (name : String) : Option (List V) :=
  if axis == .global then none else
  match v.kind,name with
  | "list","item" | "list","li" | "list","items" => (getField? v "items").map iterateVal
  | "table","row" | "table","tr" | "table","rows" => (getField? v "rows").map iterateVal
  | "array","cell" | "array","td" => some (iterateVal v)
  | _, _ => none

private def selectOne (doc : QDoc) (v : V) (axis : Axis) (sel : Sel) : Except String (List V) := do
  let name := sel.name
  let (ct, xs) ←
    if name.isEmpty then pure (true,[v])
    else if let some kind := selectorKind name then pure (false,selectKind doc v axis name kind)
    else if axis != .global then pure (false,[])
    else if name == "*" then
      if axis == .global then pure (false,doc.elems)
      else pure (false,(["heading","list","table","code","link"].flatMap (pool doc v axis)).mergeSort
                          (fun x y => x.start <= y.start))
    else match property? v name with
      | some value => pure (true,[value])
      | none => .error (propErr name v)
  if ct then return xs
  let (idxs,filters) := sel.args.partition (fun s => s.isEmpty || s.toInt?.isSome || (slice? s).isSome)
  let ys := xs.filter fun v => filters.all (namedFilter v)
  if let some i := idxs.getLast? then bracket false ys i else return ys

private def flatSelect (vs : List V) (f : V → Except String (List V)) : Except String (List V) := do
  let mut rev := []
  for v in vs do
    let xs ← f v
    rev := xs.reverse ++ rev
  return rev.reverse

private def evalSels (doc : QDoc) (v : V) (axis : Axis) (ss : List Sel) : Except String (List V) := do
  -- An attached property after a selector is resolved on the current input
  -- (e.g. .h.abc diagnoses "on document"). An explicit pipe changes inputs.
  let ss := match ss with
    | x :: y :: tail => if (selectorKind x.name).isSome && (selectorKind y.name).isNone then y :: tail else ss
    | _ => ss
  let mut vs := [v]
  let mut a := axis
  for s in ss do
    vs ← flatSelect vs (fun u => selectOne doc u a s)
    a := .global
  return vs

def run (doc : QDoc) (v : V) (term : String) : Except String (List V) := do
  let path ← splitPath .global 0 none false "" [] (strip term).toList
  let mut values := [v]
  for (axis,step) in path do
    let ss ← sels step
    if let [s] := ss then
      if axis != .global && (selectorKind s.name).isSome then
        let (idxs,filters) := s.args.partition (fun arg => arg.isEmpty || arg.toInt?.isSome || (slice? arg).isSome)
        let all ← flatSelect values (fun u => selectOne doc u axis {s with args := filters})
        values ← if let some idx := idxs.getLast? then bracket false all idx else pure all
        continue
    values ← flatSelect values (fun u => evalSels doc u axis ss)
  return values

end Tmd.QSelect







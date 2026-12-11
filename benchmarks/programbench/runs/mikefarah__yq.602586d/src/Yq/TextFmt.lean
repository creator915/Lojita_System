import Yq.Types
import Yq.Yaml
namespace Yq.TextFmt

open Yq.Types

private abbrev Res := Except String

private def trim (s : String) : String := s.trimAscii.toString

private def fromRev (xs : List Char) : String := String.ofList xs.reverse

private def normalizeNL (s : String) : String := s.replace "\r\n" "\n"

private def linesOut (xs : List String) : String :=
  if xs.isEmpty then "" else String.intercalate "\n" xs ++ "\n"

private def result (file : String) (v : Val) : List Item := [{v, file}]

private inductive Part where
  | key (s : String)
  | ix (i : Nat)
  deriving BEq

-- Insert at the old position for a duplicate field; retain source key order.
private def setKV : List (Val × Val) → String → Val → List (Val × Val)
  | [], k, v => [(str k,v)]
  | (a,b)::xs, k, v =>
    if a.text == k then (a,v)::xs else (a,b)::setKV xs k v

private def atPart (v : Val) : Part → Option Val
  | .key k => match v with
    | .obj xs _ => ((xs.find? fun (a,_) => a.text == k).map Prod.snd)
    | _ => none
  | .ix i => match v with
    | .seq xs _ => xs[i]?
    | _ => none

private def getPath (v : Val) : List Part → Option Val
  | [] => some v
  | p::ps => (atPart v p).bind fun w => getPath w ps

private def setSlot (xs : List Val) (i : Nat) (v : Val) : List Val :=
  if i < xs.length then xs.set i v else xs ++ List.replicate (i-xs.length) nullV ++ [v]

private def putPath (v : Val) : List Part → Val → Val
  | [], w => w
  | .key k :: ps, w =>
    let xs := match v with | .obj l _ => l | _ => []
    .obj (setKV xs k (putPath ((atPart v (.key k)).getD nullV) ps w))
      (match v with | .obj _ a => a | _ => {})
  | .ix i :: ps, w =>
    let xs := match v with | .seq l _ => l | _ => []
    .seq (setSlot xs i (putPath (xs[i]?.getD nullV) ps w))
      (match v with | .seq _ a => a | _ => {})

-- CSV/TSV. A record is committed only at an unquoted newline (or EOF).
private inductive CsvMode where
  | start | bare | quoted | afterQuote
  deriving BEq

private structure CsvCursor where
  mode : CsvMode := .start
  buf : List Char := []
  fields : List String := []
  rows : List (Nat × List String) := []
  line : Nat := 1
  first : Nat := 1
  column : Nat := 1

private def csvField (st : CsvCursor) : CsvCursor :=
  {st with fields := fromRev st.buf :: st.fields, buf := [], mode := .start}

private def csvEnd (st : CsvCursor) : CsvCursor :=
  let rows := if st.mode == .start && st.fields.isEmpty then st.rows
    else (st.first,(fromRev st.buf :: st.fields).reverse) :: st.rows
  {rows, line := st.line+1, first := st.line+1}

private def csvError (st : CsvCursor) (msg : String) : String :=
  let span := if st.first == st.line then "parse error on line "
    else "record on line " ++ toString st.first ++ "; parse error on line "
  span ++ toString st.line ++ ", column " ++ toString st.column ++ ": " ++ msg

private def csvScan (sep : Char) : List Char → CsvCursor → Res (List (Nat × List String))
  | [], st =>
    if st.mode == .quoted then .error (csvError st "extraneous or missing \" in quoted-field")
    else .ok (csvEnd st).rows.reverse
  | c::cs, st =>
    let next := {st with column := st.column + c.utf8Size}
    if st.mode == .quoted then
      if c == '"' then csvScan sep cs {next with mode := .afterQuote}
      else if c == '\n' then csvScan sep cs {next with buf := c :: st.buf, line := st.line+1, column := 1}
      else csvScan sep cs {next with buf := c :: st.buf}
    else if c == sep then csvScan sep cs (csvField next)
    else if c == '\n' then csvScan sep cs (csvEnd st)
    else if c == '"' then
      match st.mode with
      | .start => csvScan sep cs {next with mode := .quoted}
      | .afterQuote => csvScan sep cs {next with mode := .quoted, buf := c :: st.buf}
      | _ => .error (csvError st "bare \" in non-quoted-field")
    else if st.mode == .afterQuote then
      .error (csvError st "extraneous or missing \" in quoted-field")
    else csvScan sep cs {next with mode := .bare, buf := c :: st.buf}

private def delim (cfg : Settings) (tsv : Bool) : Char :=
  if tsv then '\t'
  else match (opt cfg "csv-separator" ",").toList with
    | [c] => c
    | ['\\','t'] => '\t'
    | _ => ','

private def csvAtom (c : String) : Val :=
  if c == "" then emptyV else
  match Yaml.parse [] "" c with
  | .ok (d::_) => if d.v.tag == "!!str" then str c else d.v
  | _ => str c

private def parseCsv (cfg : Settings) (tsv : Bool) (file input : String) : Res (List Item) := do
  let sep := delim cfg tsv
  if sep == '\n' || sep == '\r' || sep == '"' || sep == '\x00' then
    throw "csv: invalid field or comment delimiter"
  let rows ← csvScan sep (normalizeNL input).toList {}
  let (_,hdr) :: data := rows | return []
  let auto := flag cfg (if tsv then "tsv-auto-parse" else "csv-auto-parse") true
  let vals ← data.mapM fun (line, cells) => do
    if cells.length != hdr.length then throw ("record on line " ++ toString line ++ ": wrong number of fields")
    return obj ((hdr.zip cells).map fun (h,c) => (h, if auto then csvAtom c else str c))
  return result file (arr vals)

private def csvQuote (sep : Char) (s : String) : String :=
  if s == "\\." || s.toList.any (fun c => c == '"' || c == sep || c == '\r' || c == '\n') ||
      ((s.toList.head?).any Char.isWhitespace) then
    "\"" ++ s.replace "\"" "\"\"" ++ "\""
  else s

private def csvLine (sep : Char) (xs : List String) : String :=
  String.intercalate (String.singleton sep) (xs.map (csvQuote sep))

private def badCell (i : Nat) (v : Val) :=
  "csv encoding only works for arrays of scalars (string/numbers/booleans), child[" ++ toString i ++ "] is a " ++ v.tag

private def cellText (v : Val) (i : Nat) : Res String :=
  match v with | .scalar s _ => .ok s | _ => .error (badCell i v)

private def renderCsv (cfg : Settings) (tsv : Bool) (v : Val) : Res String := do
  let sep := delim cfg tsv
  if sep == '\n' || sep == '\r' || sep == '"' || sep == '\x00' then throw "csv: invalid field or comment delimiter"
  let .seq xs _ := v | throw ("csv encoding only works for arrays, got: " ++ v.tag)
  match xs with
  | [] => return ""
  | .obj first _ :: _ =>
    let keys := first.map Prod.fst
    let hdr := csvLine sep (keys.map Val.text)
    let rows ← xs.zipIdx.mapM fun (x,i) => do
      let .obj _ _ := x | throw ("csv object encoding only works for arrays of flat objects (string key => string/numbers/boolean value), child[" ++ toString i ++ "] is a " ++ x.tag)
      let cells ← keys.zipIdx.mapM fun (k,j) =>
        match lookup? x k with
        | none => pure ""
        | some w => cellText w j
      return csvLine sep cells
    return linesOut (hdr :: rows)
  | .seq .. :: _ =>
    let rows ← xs.zipIdx.mapM fun (x,i) => do
      let .seq ys _ := x | throw (badCell i x)
      return csvLine sep (← ys.zipIdx.mapM fun (w,j) => cellText w j)
    return linesOut rows
  | _ => return linesOut [csvLine sep (← xs.zipIdx.mapM fun (w,j) => cellText w j)]

-- Properties and shell output both traverse scalar leaves, but have different
-- key grammars and *different* rules for escaping values.
private def leaves (revPath : List Part) (v : Val) : List (List Part × Val) :=
  match v with
  | .scalar .. => [(revPath.reverse, v)]
  | .obj kvs _ =>
    let rec go : List (Val × Val) → List (List Part × Val)
      | [] => []
      | (k,w)::ws => leaves (.key k.text :: revPath) w ++ go ws
    go kvs
  | .seq xs _ =>
    let rec goSeq (i : Nat) : List Val → List (List Part × Val)
      | [] => []
      | w::ws => leaves (.ix i :: revPath) w ++ goSeq (i+1) ws
    goSeq 0 xs
termination_by structural v

private def hexDigit (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - '0'.toNat)
  else if 'a' <= c && c <= 'f' then some (10 + c.toNat - 'a'.toNat)
  else if 'A' <= c && c <= 'F' then some (10 + c.toNat - 'A'.toNat)
  else none

private def hexCode (cs : List Char) : Option Nat :=
  cs.foldlM (fun n c => do return n*16 + (← hexDigit c)) 0

private def unitChar (n : Nat) : Bool :=
  n < 0x110000 && !(0xd800 <= n && n <= 0xdfff)

private def propUnescape : List Char → Res (List Char)
  | [] => .ok []
  | '\\'::'u'::a::b::c::d::rest => do
    let some n := hexCode [a,b,c,d] | throw "invalid Unicode escape in properties"
    if 0xd800 <= n && n <= 0xdbff then
      let '\\'::'u'::e::f::g::h::tail := rest | throw "missing low surrogate in properties"
      let some m := hexCode [e,f,g,h] | throw "invalid Unicode escape in properties"
      if m < 0xdc00 || m > 0xdfff then throw "invalid low surrogate in properties"
      return Char.ofNat (0x10000 + (n-0xd800)*1024 + (m-0xdc00)) :: (← propUnescape tail)
    if !unitChar n then throw "invalid Unicode scalar in properties"
    return Char.ofNat n :: (← propUnescape rest)
  | '\\'::'u'::_ => .error "incomplete Unicode escape in properties"
  | '\\'::c::rest => do
    let c' := match c with
      | 'n' => '\n' | 'r' => '\r' | 't' => '\t' | 'f' => '\x0c' | _ => c
    return c' :: (← propUnescape rest)
  | c::rest => do return c :: (← propUnescape rest)

private def propSpace (c : Char) : Bool := c == ' ' || c == '\t' || c == '\x0c'

private def propLtrim (s : String) : String := String.ofList (s.toList.dropWhile propSpace)

private def propLines (s : String) : List String := Id.run do
  let mut pending : Option String := none
  let mut out : List String := []
  for row in ((normalizeNL s).replace "\r" "\n").splitOn "\n" do
    let line := match pending with | none => row | some p => p ++ propLtrim row
    let leading := propLtrim line
    let rev := line.toList.reverse
    if !(pending.isNone && (leading.startsWith "#" || leading.startsWith "!")) &&
        (rev.takeWhile (· == '\\')).length % 2 == 1 then
      pending := some (fromRev (rev.drop 1))
    else
      out := line :: out
      pending := none
  return (pending.toList ++ out).reverse

private def propFields : List Char → List Char → String × String
  | [], acc => (fromRev acc,"")
  | '\\'::c::cs, acc => propFields cs (c::'\\'::acc)
  | c::cs, acc =>
    if c == ':' || c == '=' then (fromRev acc, String.ofList (cs.dropWhile propSpace))
    else if propSpace c then
      let tail := cs.dropWhile propSpace
      let val := match tail with
        | d::ds => if d == ':' || d == '=' then ds.dropWhile propSpace else tail
        | [] => []
      (fromRev acc, String.ofList val)
    else propFields cs (c::acc)

-- Split on unescaped dots. Backslash escapes are decoded *after* this split.
private def propSegments : List Char → List Char → List String
  | [], acc => [fromRev acc]
  | '\\'::c::cs, acc => propSegments cs (c::'\\'::acc)
  | '.'::cs, acc => fromRev acc :: propSegments cs []
  | c::cs, acc => propSegments cs (c::acc)

private def keyOrIndex (s : String) : Part :=
  match s.toNat? with
  | some n => if toString n == s then .ix n else .key s
  | none => .key s

private def propSegment (s : String) : Res (List Part) := do
  let pieces := s.splitOn "["
  let h := pieces.headD ""
  let tail := pieces.drop 1
  let ids : Option (List Nat) := tail.mapM fun t => do
    if !t.endsWith "]" then none else (t.dropEnd 1).toString.toNat?
  if !tail.isEmpty then
    if let some ns := ids then
      let name := String.ofList (← propUnescape h.toList)
      return (if h.isEmpty then [] else [.key name]) ++ ns.map Part.ix
  return [keyOrIndex (String.ofList (← propUnescape s.toList))]

private def withHead (v : Val) (rev : List String) : Val :=
  if rev.isEmpty then v else v.withAnn {v.ann with head := String.intercalate "\n" rev.reverse}

-- Work with sparse key maps while reading. A map describes an array exactly
-- when all its (unique) keys fit into 0..size-1 and are decimal indices.
-- Thus mixed/sparse numeric property keys are not lost or expanded into holes.
private def propsCollections (v : Val) : Val :=
  match v with
  | .obj kvs m =>
    let rec children : List (Val × Val) → List (Val × Val)
      | [] => []
      | (k,w)::ws => (k,propsCollections w) :: children ws
    let xs := children kvs
    let len := xs.length
    let indexed : Option (List (Nat × Val)) := xs.mapM fun (k,w) => do
      let n ← k.text.toNat?
      if n < len && toString n == k.text then some (n,w) else none
    match indexed with
    | some ys@(_::_) => arr ((ys.mergeSort (fun a b => a.1 <= b.1)).map Prod.snd)
    | _ => .obj xs m
  | w => w
termination_by structural v

private def propPut (root : Val) : List String → Val → Res Val
  | [], w => pure w
  | k::ps, w => do
    let n := k.toNat?
    if root.kind == "seq" || (root.tag == "!!null" && n.isSome) then
      let some i := n | throw ("cannot index array with '" ++ k ++ "' (strconv.ParseInt: parsing \"" ++ k ++ "\": invalid syntax)")
      if i > 1000000 then throw ("array index too large: " ++ k)
      let xs := match root with | .seq l _ => l | _ => []
      return arr (setSlot xs i (← propPut (xs[i]?.getD nullV) ps w))
    else
      let key := (n.map toString).getD k
      let xs := match root with | .obj l _ => l | _ => []
      let child := (lookup? root (str key)).getD nullV
      return .obj (setKV xs key (← propPut child ps w)) {}

private def parseProps (file input : String) : Res (List Item) := do
  let mut root := obj []
  let mut comments : List String := []
  let rows := propLines input
  for row in rows do
    let line := propLtrim row
    if line.startsWith "#" || line.startsWith "!" then
      comments := (line.drop 1).toString.trimAsciiStart.toString :: comments
    else if !line.isEmpty then
      let (k,s) := propFields line.toList []
      let path := (String.ofList (← propUnescape k.toList)).splitOn "."
      let v := withHead (str (String.ofList (← propUnescape s.toList))) comments
      root ← propPut root path v
      comments := []
  return result file root

private def escapeProp (s : String) (key : Bool) : String :=
  String.join (s.toList.zipIdx.map fun (c,i) =>
    match c with
    | '\n' => "\\n" | '\r' => "\\r" | '\t' => "\\t" | '\x0c' => "\\f" | '\\' => "\\\\"
    | ' ' => if key || i == 0 then "\\ " else " "
    | _ => if key && (c == '=' || c == ':') then "\\" ++ String.singleton c else String.singleton c)

private def propName (brackets : Bool) (path : List Part) : String :=
  (path.foldl (fun (p : Bool × String) part =>
    let dot := if p.1 then "" else "."
    match part with
    | .key k => (false, p.2 ++ dot ++ escapeProp k true)
    | .ix n => (false, if brackets then p.2 ++ "[" ++ toString n ++ "]" else p.2 ++ dot ++ toString n)
    ) (true,"")).2

private def commentOut (prefixMark text : String) : List String :=
  if text.isEmpty then [] else (text.splitOn "\n").map (fun l =>
    if l.startsWith prefixMark then l else if l.isEmpty then prefixMark else prefixMark ++ " " ++ l)

private def renderProps (cfg : Settings) (v : Val) : String :=
  linesOut ((leaves [] v).flatMap fun (path,w) =>
    let key := propName (flag cfg "properties-array-brackets") path
    let start := if path.isEmpty then "" else key ++ opt cfg "properties-separator" " = "
    commentOut "#" w.ann.head ++ [start ++ escapeProp w.text false])

private def shellComponent (s : String) : String :=
  String.ofList (s.toList.map fun c => if c.isAlphanum || c == '_' then c else '_')

private def shellName (ps : List Part) : String :=
  let name := String.intercalate "_" (ps.map fun | .key k => shellComponent k | .ix n => toString n)
  if name.toList.head?.any Char.isDigit || name.isEmpty then "_" ++ name else name

private def safeShell (c : Char) : Bool :=
  c.isAlphanum || "_@%+=:,./-".toList.contains c

private def shellQuote (s : String) : String :=
  if !s.isEmpty && s.toList.all safeShell then s else "'" ++ s.replace "'" "'\\''" ++ "'"

private def renderShell (v : Val) : String :=
  linesOut ((leaves [] v).map fun (path,w) =>
    let pref := if path.isEmpty then "" else shellName path ++ "="
    pref ++ shellQuote w.text)

-- INI sections are named string maps. INI has no sequence-valued property.
private def iniQuoteChar (c : Char) : Bool := c == '"' || c == '\'' || c.toNat == 96

private def iniAssignment : List Char → List Char → Option Char → Option (String × String)
  | [], _, _ => none
  | c::cs, acc, some q =>
    iniAssignment cs (c::acc) (if c == q then none else some q)
  | c::cs, acc, none =>
    if c == '=' || c == ':' then some (trim (fromRev acc), String.ofList cs)
    else iniAssignment cs (c::acc) (if acc.isEmpty && iniQuoteChar c then some c else none)

private def unquoteIniKey (s : String) : String :=
  match s.toList with
  | c::cs => if iniQuoteChar c && cs.getLast? == some c then String.ofList cs.dropLast else s
  | [] => s

private def iniUnquoted : List Char → Bool → List Char
  | [], _ => []
  | c::cs, space =>
    if space && (c == ';' || c == '#') then [] else c :: iniUnquoted cs c.isWhitespace

private def iniClose (q : Char) : List Char → List Char → Res String
  | [], _ => .error "unclosed quoted value in INI"
  | '\\'::c::cs, acc =>
    if c == q || c == '\\' then iniClose q cs (c::acc) else iniClose q cs (c::'\\'::acc)
  | c::cs, acc => if c == q then .ok (fromRev acc) else iniClose q cs (c::acc)

private def iniBlock (marker : String) (first : String) (more : List String) : Res (String × List String) := do
  let rec collect (acc : List String) : List String → Res (String × List String)
    | [] => .error "unclosed multiline INI value"
    | row :: rows =>
      match row.splitOn marker with
      | part :: _ :: _ => .ok (String.intercalate "\n" ((part::acc).reverse), rows)
      | _ => collect (row::acc) rows
  collect [] (first::more)

private def iniValue (raw : String) (more : List String) : Res (String × List String) := do
  let s := trim raw
  if s.startsWith "\"\"\"" then iniBlock "\"\"\"" (s.drop 3).toString more
  else if s.startsWith "'''" then iniBlock "'''" (s.drop 3).toString more
  else match s.toList with
    | q::cs =>
      if iniQuoteChar q then return (← iniClose q cs [],more)
      else return (trim (String.ofList (iniUnquoted s.toList true)),more)
    | [] => return ("",more)

private def iniRead : Nat → List String → Option String → List String → Val → Res Val
  | _, [], _, _, root => .ok root
  | 0, _::_, _, _, _ => .error "invalid INI line"
  | n+1, row::rows, sectionName, comments, root => do
    let line := trim row
    if line.isEmpty then iniRead n rows sectionName comments root
    else if line.startsWith ";" || line.startsWith "#" then
      iniRead n rows sectionName ((line.drop 1).toString.trimAsciiStart.toString::comments) root
    else if line.startsWith "[" then
      let tail := (line.drop 1).toString.splitOn "]"
      let name :: _ :: _ := tail | throw ("unclosed section: " ++ line)
      let name := trim name
      if name.isEmpty then throw "empty INI section name"
      if name == "DEFAULT" then iniRead n rows none [] root
      else
        let sectionVal := (atPart root (.key name)).getD (obj [])
        iniRead n rows (some name) [] (putPath root [.key name] (withHead sectionVal comments))
    else
      let some (rawKey,valText) := iniAssignment line.toList [] none | throw ("key-value delimiter not found: " ++ line)
      let key := unquoteIniKey rawKey
      let (v,rest) ← iniValue valText rows
      let path := sectionName.toList.map Part.key ++ [.key key]
      iniRead n rest sectionName [] (putPath root path (withHead (str v) comments))

private def parseIni (file input : String) : Res (List Item) := do
  let rows := (normalizeNL input).splitOn "\n"
  return result file (← iniRead rows.length rows none [] (obj []))

private def iniValueOut (s : String) : String :=
  if s.contains '\n' then "\"\"\"" ++ s ++ "\"\"\""
  else if trim s != s || s.contains '#' || s.contains ';' || s.toList.head?.any iniQuoteChar then
    "\"" ++ (s.replace "\\" "\\\\").replace "\"" "\\\"" ++ "\""
  else s

private def iniKeyOut (s : String) : String :=
  if s.contains '=' || s.contains ':' || trim s != s then "\"" ++ s ++ "\"" else s

private def iniGroup (sectionName : Option String) (a : Ann) (kvs : List (Val × Val)) : List String :=
  let fields := kvs.filterMap fun (k,v) => match v with
    | .scalar s m => some (iniKeyOut k.text, s, m.head)
    | _ => none
  let width := fields.foldl (fun n (k,_,_) => max n k.length) 0
  commentOut ";" a.head ++ sectionName.toList.map (fun s => "[" ++ s ++ "]") ++
    fields.flatMap (fun (k,v,c) =>
      commentOut ";" c ++ [k ++ String.ofList (List.replicate (width - k.length) ' ') ++ " = " ++ iniValueOut v])

private def iniGroups (sectionName : Option String) (v : Val) : List String :=
  match v with
  | .obj kvs a =>
    let own := iniGroup sectionName a kvs
    let rec others : List (Val × Val) → List String
      | [] => []
      | (k,w)::ws =>
        let child := match sectionName with | some s => s ++ "." ++ k.text | none => k.text
        iniGroups (some child) w ++ others ws
    (if own.isEmpty then [] else [String.intercalate "\n" own]) ++ others kvs
  | _ => []
termination_by structural v

private def renderIni (v : Val) : String :=
  linesOut ((iniGroups none v).intersperse "")

-- TOML tokens carry decoded strings; punctuation inside a string (including
-- inline '#' and newlines in triple quotes) never becomes a grammar token.
private inductive TTok where
  | word (s : String) | quoted (s : String) | comment (s : String)
  | gap | eol | lb | rb | lc | rc | eq | dot | comma
  deriving BEq

private def tPunct : Char → Option TTok
  | '[' => some .lb | ']' => some .rb | '{' => some .lc | '}' => some .rc
  | '=' => some .eq | '.' => some .dot | ',' => some .comma | _ => none

private def tBareChar (c : Char) : Bool :=
  c > ' ' && c != '#' && c != '"' && c != '\'' && (tPunct c).isNone

private def tEscape : Char → Option Char
  | '"' => some '"' | '\\' => some '\\' | 'n' => some '\n' | 'r' => some '\r'
  | 't' => some '\t' | 'b' => some '\x08' | 'f' => some '\x0c' | _ => none

private def ht (c : Char) : Bool := c == ' ' || c == '\t'

private def tString (q : Char) (multi : Bool) :
    Nat → List Char → List Char → Res (String × List Char)
  | 0, _, _ | _, [], _ => .error "toml: unterminated string"
  | n+1, c::cs, rev => do
    if c == q then
      if !multi then return (fromRev rev,cs)
      else if cs.take 2 == [q,q] then
        let rest := cs.drop 2
        let extras := (rest.take 2).takeWhile (· == q)
        return (fromRev (extras ++ rev), rest.drop extras.length)
      else tString q multi n cs (c::rev)
    else if c == '\\' && q == '"' then
      let d::ds := cs | throw "toml: unfinished escape"
      if d == 'u' || d == 'U' then
        let k := if d == 'u' then 4 else 8
        let digits := ds.take k
        let some v := hexCode digits | throw "toml: invalid Unicode escape"
        if digits.length != k || !unitChar v then throw "toml: invalid Unicode scalar"
        tString q multi n (ds.drop k) (Char.ofNat v::rev)
      else if multi && (d == '\n' || ht d) then
        let '\n'::tail := cs.dropWhile ht | throw "toml: invalid line-ending backslash"
        tString q multi n (tail.dropWhile (fun x => ht x || x == '\n')) rev
      else
        let some e := tEscape d | throw ("toml: unknown escape \\" ++ String.singleton d)
        tString q multi n ds (e::rev)
    else if (c < ' ' && c != '\t' && !(multi && c == '\n')) || c == '\x7f' then
      throw "toml: invalid control character in string"
    else tString q multi n cs (c::rev)

private def tLex : Nat → List Char → List TTok → Res (List TTok)
  | _, [], rev => .ok rev.reverse
  | 0, _, _ => .error "toml: unexpected end of input"
  | n+1, c::cs, rev => do
    if c == '"' || c == '\'' then
      let multi := cs.take 2 == [c,c]
      let tail := if multi then cs.drop 2 else cs
      let tail := if multi && tail.head? == some '\n' then tail.drop 1 else tail
      let (s,rest) ← tString c multi (n+1) tail []
      tLex n rest (.quoted s :: rev)
    else if c == '#' then
      let comment := String.ofList (cs.takeWhile (· != '\n'))
      tLex n (cs.dropWhile (· != '\n')) (.comment (trim comment) :: rev)
    else if c == '\n' then tLex n cs (.eol :: rev)
    else if ht c then tLex n (cs.dropWhile ht) (.gap :: rev)
    else if let some tok := tPunct c then tLex n cs (tok :: rev)
    else if tBareChar c then
      let s := String.ofList (c :: cs.takeWhile tBareChar)
      tLex n (cs.dropWhile tBareChar) (.word s :: rev)
    else throw ("toml: unexpected character " ++ String.singleton c)

private def tBareKey (s : String) : Bool :=
  !s.isEmpty && s.toList.all (fun c => c.isAlphanum || c == '_' || c == '-')

private def tKeys : List TTok → List String → Bool → Res (List String × List TTok)
  | .gap::ts, rev, want => tKeys ts rev want
  | .word s::ts, rev, true =>
    if tBareKey s then tKeys ts (s::rev) false else .error ("toml: invalid bare key " ++ s)
  | .quoted s::ts, rev, true => tKeys ts (s::rev) false
  | .dot::ts, rev, false => tKeys ts rev true
  | ts, rev, false => .ok (rev.reverse, ts)
  | _, _, true => .error "toml: expected a key"

private def tGaps (ts : List TTok) : List TTok := ts.dropWhile (· == .gap)

private def tNoise (ts : List TTok) : List TTok :=
  ts.dropWhile fun | .gap | .eol | .comment .. => true | _ => false

private def dateOK (s : String) : Bool := Id.run do
  let [y,m,d] := s.splitOn "-" | return false
  if y.length != 4 || m.length != 2 || d.length != 2 then return false
  let some yr := y.toNat? | return false
  let some mo := m.toNat? | return false
  let some day := d.toNat? | return false
  let leap := yr%4 == 0 && (yr%100 != 0 || yr%400 == 0)
  let limit := if mo == 2 then (if leap then 29 else 28)
    else if [4,6,9,11].contains mo then 30 else 31
  return mo >= 1 && mo <= 12 && day >= 1 && day <= limit

private def clockOK (s : String) (maxSec : Nat) : Bool := Id.run do
  let [hh,mm,ss] := s.splitOn ":" | return false
  let parts := ss.splitOn "."
  let sec := parts.headD ""
  if hh.length != 2 || mm.length != 2 || sec.length != 2 || parts.length > 2 then return false
  if let some f := parts[1]? then
    if f.isEmpty || !f.toList.all Char.isDigit then return false
  return (hh.toNat?).any (· < 24) && (mm.toNat?).any (· < 60) && (sec.toNat?).any (· <= maxSec)

private def timeOffsetOK (s : String) : Bool := Id.run do
  let cs := s.toList
  let head := cs.takeWhile (fun c => c != '+' && c != '-' && c != 'Z' && c != 'z')
  if !clockOK (String.ofList head) 60 then return false
  match cs.drop head.length with
  | [] | ['Z'] | ['z'] => return true
  | sign::os =>
    if sign != '+' && sign != '-' then return false
    let [hr,mi] := (String.ofList os).splitOn ":" | return false
    return hr.length == 2 && mi.length == 2 &&
      hr.toNat?.any (· < 24) && mi.toNat?.any (· < 60)

private def stampOK (s : String) : Bool :=
  let cs := s.toList
  let date := String.ofList (cs.take 10)
  if dateOK date then match cs.drop 10 with
    | [] => true
    | c::tail => (c == 'T' || c == 't' || c == ' ') && timeOffsetOK (String.ofList tail)
  else clockOK s 60

-- The underscore must occur between two digits of the same radix.
private def tDigits (radix : Nat) (s : String) : Bool :=
  let fields := s.splitOn "_"
  fields.all fun f => !f.isEmpty && f.toList.all (fun c => (hexDigit c).any (· < radix))

private def unsign (s : String) : String :=
  if s.startsWith "-" || s.startsWith "+" then (s.drop 1).toString else s

private def decIntOK (s : String) : Bool :=
  tDigits 10 s && (s == "0" || !s.startsWith "0")

private def floatOK (s : String) : Bool := Id.run do
  let parts := (unsign s).toLower.splitOn "e"
  let mant := parts.headD ""
  if parts.length > 2 then return false
  if let some e := parts[1]? then
    if !tDigits 10 (unsign e) then return false
  match mant.splitOn "." with
  | [a,b] => return decIntOK a && tDigits 10 b
  | [a] => return decIntOK a && parts.length == 2
  | _ => return false

private def tomScalar (s : String) : Res Val := do
  if s == "true" || s == "false" then return boolV (s == "true")
  if stampOK s then return .scalar s {tag := "!!timestamp"}
  if unsign s == "inf" || unsign s == "nan" then
    let inf := if s.startsWith "-" then "-.inf" else ".inf"
    return .scalar (if unsign s == "inf" then inf else ".nan") {tag := "!!float"}
  let radix := if s.startsWith "0x" then 16 else if s.startsWith "0o" then 8
    else if s.startsWith "0b" then 2 else 0
  if radix != 0 then
    let mag := (s.drop 2).toString
    if !(tDigits radix mag) then throw ("toml: invalid integer " ++ s)
    let n := (mag.replace "_" "").toList.foldl (fun n c => n * radix + (hexDigit c).getD 0) 0
    return num (Int.ofNat n)
  let norm := s.replace "_" ""
  if decIntOK (unsign s) then
    let n := (unsign norm).toNat?.getD 0
    return num (if s.startsWith "-" then -(Int.ofNat n) else Int.ofNat n)
  if floatOK s then return .scalar norm {tag := "!!float"}
  throw ("toml: invalid value " ++ s)

private def tParts : List TTok → List String → String × List TTok
  | .word s::ts, rev => tParts ts (s::rev)
  | .dot::ts, rev => tParts ts ("."::rev)
  | ts, rev => (String.join rev.reverse, ts)

private def tAtom (s : String) (ts : List TTok) : Res (Val × List TTok) := do
  let (key,rest) := tParts ts [s]
  if dateOK key then
    if let .gap :: .word t :: more := rest then
      let (clock,tail) := tParts more [t]
      if timeOffsetOK clock then return (← tomScalar (key ++ " " ++ clock),tail)
  return (← tomScalar key,rest)

private def tInsert (root : Val) : List String → Val → Res Val
  | [], _ => .error "toml: empty assignment"
  | k :: ks, v => do
    let .obj fields m := root | throw ("toml: expected a table for key " ++ k)
    let old := atPart root (.key k)
    if ks.isEmpty then
      if old.isSome then throw ("toml: duplicate key " ++ k)
      return .obj (setKV fields k v) m
    else
      let w ← tInsert (old.getD (obj [])) ks v
      return .obj (setKV fields k w) m

mutual
  private def tValue : Nat → List TTok → Res (Val × List TTok)
    | 0, _ => .error "toml: missing value"
    | n+1, ts => match tGaps ts with
      | .word s :: rest => tAtom s rest
      | .quoted s :: rest => .ok (str s,rest)
      | .lb :: rest => tArray n rest []
      | .lc :: rest => tInline n rest (obj []) []
      | _ => .error "toml: expected a value"

  private def tArray : Nat → List TTok → List Val → Res (Val × List TTok)
    | 0, _, _ => .error "toml: unterminated array"
    | n+1, ts, rev => do
      let ts := tNoise ts
      if let .rb :: rest := ts then return (arr rev.reverse,rest)
      let (v,rest) ← tValue n ts
      match tNoise rest with
      | .comma::more => tArray n more (v::rev)
      | .rb::more => return (arr (v::rev).reverse,more)
      | _ => throw "toml: expected ',' or ']' in array"

  private def tInline : Nat → List TTok → Val → List (List String) → Res (Val × List TTok)
    | 0, _, _, _ => .error "toml: unterminated inline table"
    | n+1, ts, table, assigned => do
      let ts := tGaps ts
      if let .rc :: rest := ts then return (table,rest)
      let (ks,more) ← tKeys ts [] true
      let .eq::more := more | throw "toml: expected '=' in inline table"
      if assigned.any (fun path => path.isPrefixOf ks) then throw "toml: key already assigned"
      let (v,more) ← tValue n more
      let table ← tInsert table ks v
      match tGaps more with
      | .comma::tail =>
        if (tGaps tail).head? == some .rc then throw "toml: trailing comma in inline table"
        tInline n tail table (ks::assigned)
      | .rc::tail => return (table,tail)
      | _ => throw "toml: expected ',' or '}' in inline table"
end

private structure TDoc where
  root : Val := obj []
  focus : List Part := []
  declared : List (List Part) := []
  arrayTables : List (List Part) := []
  assigned : List (List Part) := []

-- The path to a table beneath [[a]] goes through the *most recent*
-- element of a. Ordinary array values cannot serve this purpose.
private def tableAddress (d : TDoc) (basePath : List Part) : List String → Res (List Part)
  | [] => .ok basePath
  | k :: ks => do
    let p := basePath ++ [.key k]
    if ks.isEmpty then return p
    match getPath d.root p with
    | some (.seq xs _) =>
      if xs.isEmpty || !d.arrayTables.contains p then throw ("toml: not an array of tables: " ++ k)
      tableAddress d (p ++ [.ix (xs.length-1)]) ks
    | some (.scalar ..) => throw ("toml: not a table: " ++ k)
    | _ => tableAddress d p ks

private def tTable (d : TDoc) (ks : List String) (repeated : Bool)
    (revComments : List String) (lineComment : String) : Res TDoc := do
  let p ← tableAddress d [] ks
  if d.assigned.any (fun q => q.isPrefixOf p) then throw "toml: cannot redefine assigned value as table"
  let old := getPath d.root p
  let table := withHead ((obj []).withAnn {line := lineComment}) revComments
  if repeated then
    let i ← match old with
      | some (.seq xs _) => if d.arrayTables.contains p then pure xs.length else throw "toml: value is not an array of tables"
      | none => pure 0
      | _ => throw "toml: cannot redefine table as array of tables"
    let focus := p ++ [.ix i]
    let arrayTables := if i == 0 then p :: d.arrayTables else d.arrayTables
    return {d with root := putPath d.root focus table, focus, arrayTables}
  else
    if d.declared.contains p then throw ("toml: duplicate table " ++ String.intercalate "." ks)
    let v ← match old with
      | none => pure table
      | some (.obj xs _) => pure (Val.obj xs table.ann)
      | _ => throw "toml: value is not a table"
    return {d with root := putPath d.root p v, focus := p, declared := p :: d.declared}

private def tPut (d : TDoc) (ks : List String) (v : Val) : Res TDoc := do
  let p := d.focus ++ ks.map Part.key
  if d.assigned.any (fun q => q.isPrefixOf p) then throw ("toml: key already assigned: " ++ String.intercalate "." ks)
  let sectionVal := (getPath d.root d.focus).getD (obj [])
  let sectionVal ← tInsert sectionVal ks v
  let (_,declared) := ks.dropLast.foldl (fun (s : List Part × List (List Part)) k =>
    let parentPath := s.1 ++ [.key k]
    (parentPath,parentPath::s.2)) (d.focus,d.declared)
  return {d with root := putPath d.root d.focus sectionVal, declared, assigned := p :: d.assigned}

private def tEol (ts : List TTok) : Res (String × List TTok) := do
  let (c,ts) := match tGaps ts with
    | .comment s :: rest => (s,rest)
    | rest => ("",rest)
  match ts with
  | [] => return (c,[])
  | .eol::rest => return (c,rest)
  | _ => throw "toml: expected end of line"

private def tRead : Nat → List TTok → TDoc → List String → Res Val
  | _, [], d, _ => .ok d.root
  | 0, _, _, _ => .error "toml: unexpected end of document"
  | n+1, .gap::rest, d, comments | n+1, .eol::rest, d, comments => tRead n rest d comments
  | n+1, .comment s::rest, d, comments => tRead n rest d (s::comments)
  | n+1, .lb::rest, d, comments => do
    let repeated := rest.head? == some .lb
    let (ks,rest) ← tKeys (if repeated then rest.drop 1 else rest) [] true
    let .rb::rest := rest | throw "toml: unclosed table header"
    if repeated && rest.head? != some .rb then throw "toml: unclosed array-of-tables header"
    let (e,more) ← tEol (if repeated then rest.drop 1 else rest)
    let d ← tTable d ks repeated comments e
    tRead n more d []
  | n+1, ts, d, comments => do
    let (ks,rest) ← tKeys ts [] true
    let .eq::rest := rest | throw "toml: expected '=' after key"
    let (v,rest) ← tValue n rest
    let (e,more) ← tEol rest
    let d ← tPut d ks (withHead (v.withAnn {v.ann with line := e}) comments)
    tRead n more d []

private def parseToml (file input : String) : Res (List Item) := do
  let chars := (normalizeNL input).toList
  let tokens ← tLex chars.length chars []
  return result file (← tRead (2*tokens.length+2) tokens {} [])

private def hexChar (n : Nat) : Char :=
  if n < 10 then Char.ofNat ('0'.toNat + n) else Char.ofNat ('A'.toNat + n-10)

private def tCharOut (c : Char) : String :=
  match c with
  | '"' => "\\\"" | '\\' => "\\\\" | '\x08' => "\\b" | '\x0c' => "\\f"
  | '\t' => "\\t" | '\n' => "\\n" | '\r' => "\\r"
  | _ => if c < ' ' || c == '\x7f' then
       "\\u00" ++ String.ofList [hexChar (c.toNat/16),hexChar (c.toNat%16)]
    else String.singleton c

private def tQuote (s : String) : String := "\"" ++ String.join (s.toList.map tCharOut) ++ "\""

private def tKeyOut (s : String) : String := if tBareKey s then s else tQuote s

private def tValueOut (v : Val) : Res String :=
  match v with
  | .scalar s _ =>
    match v.tag with
    | "!!bool" => .ok s.toLower
    | "!!int" => .ok s
    | "!!float" => .ok (match s.toLower with
      | ".inf" | "+.inf" => "inf" | "-.inf" => "-inf" | ".nan" => "nan" | _ => s)
    | "!!timestamp" => .ok (if stampOK s then s else tQuote s)
    | "!!null" => .ok "\"\""
    | _ => .ok (tQuote s)
  | .seq xs _ => do
    let rec elems : List Val → Res (List String)
      | [] => .ok []
      | h::t => do return (← tValueOut h) :: (← elems t)
    return "[" ++ String.intercalate ", " (← elems xs) ++ "]"
  | .obj kvs _ => do
    let rec fields : List (Val × Val) → Res (List String)
      | [] => .ok []
      | (k,w)::tail => do
        let .scalar key _ := k | throw "toml requires scalar keys"
        return (tKeyOut key ++ " = " ++ (← tValueOut w)) :: (← fields tail)
    let fs ← fields kvs
    if fs.isEmpty then return "{}"
    return "{ " ++ String.intercalate ", " fs ++ " }"
termination_by structural v

private def tableLike : Val → Bool
  | .obj .. => true
  | .seq xs _ => !xs.isEmpty && xs.all (fun | .obj .. => true | _ => false)
  | _ => false

private def tLine (s comment : String) : String :=
  if comment.isEmpty then s else s ++ (if comment.startsWith "#" then "  " else "  # ") ++ comment

private def tBlocks (revKeys : List String) (repeated : Bool) (v : Val) : Res (List String) :=
  match v with
  | .obj kvs ann => do
    let path := String.intercalate "." revKeys.reverse
    let header := if repeated then "[[" ++ path ++ "]]" else "[" ++ path ++ "]"
    let title := commentOut "#" ann.head ++ (if revKeys.isEmpty then [] else [tLine header ann.line])
    let fields ← kvs.foldlM (fun (rev : List String) (k,w) => do
      if tableLike w then return rev
      let .scalar name _ := k | throw "toml requires scalar keys"
      let line := tLine (tKeyOut name ++ " = " ++ (← tValueOut w)) w.ann.line
      return line :: ((commentOut "#" k.ann.head ++ commentOut "#" w.ann.head).reverse ++ rev)
      ) []
    let own := if fields.isEmpty && kvs.any (fun (_,w) => tableLike w) then [] else title ++ fields.reverse
    let rec sections : List (Val × Val) → Res (List String)
      | [] => .ok []
      | (k,w)::tail => do
        if !tableLike w then sections tail
        else
          let .scalar name _ := k | throw "toml requires scalar keys"
          return (← tBlocks (tKeyOut name::revKeys) false w) ++ (← sections tail)
    return (if own.isEmpty then [] else [String.intercalate "\n" own]) ++ (← sections kvs)
  | .seq xs _ =>
    let rec records : List Val → Res (List String)
      | [] => .ok []
      | x::tail => do return (← tBlocks revKeys true x) ++ (← records tail)
    records xs
  | _ => .error "toml: expected table"
termination_by structural v

private def renderToml (v : Val) : Res String := do
  match v with
  | .obj .. => return linesOut ((← tBlocks [] false v).intersperse "")
  | _ => return linesOut [← tValueOut v]

private def unbom (s : String) : String :=
  if s.startsWith "\uFEFF" then (s.drop 1).toString else s

def parse (cfg : Settings) (fmt file input : String) : Except String (List Item) :=
  match fmt.toLower with
  | "csv" | "c" => parseCsv cfg false file (unbom input)
  | "tsv" | "t" => parseCsv cfg true file (unbom input)
  | "props" | "properties" | "p" => parseProps file (unbom input)
  | "ini" | "i" => parseIni file (unbom input)
  | "toml" => parseToml file (unbom input)
  | "shell" | "sh" | "s" => .error "no support for decoding format shell"
  | _ => .error ("unsupported input format: " ++ fmt)

def render (cfg : Settings) (fmt : String) (v : Val) : Except String String :=
  match fmt.toLower with
  | "csv" | "c" => renderCsv cfg false v
  | "tsv" | "t" => renderCsv cfg true v
  | "props" | "properties" | "p" => .ok (renderProps cfg v)
  | "ini" | "i" => .ok (renderIni v)
  | "toml" => renderToml v
  | "shell" | "sh" | "s" => .ok (renderShell v)
  | _ => .error ("unsupported output format: " ++ fmt)

end Yq.TextFmt

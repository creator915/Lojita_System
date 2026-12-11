import Ty.Types
namespace Ty.Formats
open Ty.Types

abbrev CS := List Char
abbrev E := Except String
abbrev BS := List UInt8

def utf (s : String) : BS := s.toUTF8.data.toList

def fromUtf (bs : BS) : E String := do
  let some s := String.fromUTF8? bs.toByteArray | throw "file is not valid UTF-8"
  return s

def bytes (bs : BS) : Val :=
  .obj "bytes" ("bytes(" ++ toString bs.length ++ ")")
    [("data", .arr (bs.map fun b => .int b.toNat))]

def asBytes (v : Val) : E BS := do
  match v with
  | .str s => return utf s
  | .obj "bytes" _ _ => return (v.get "data").list.map fun x => x.num.toUInt8
  | .arr xs => xs.mapM fun
      | .int i => if i < 0 || i > 255 then throw "byte out of range" else pure i.toNat.toUInt8
      | x => throw ("expected integer, found " ++ x.kind)
  | _ => throw ("expected string or array, found " ++ v.kind)

def normalize (s : String) : String :=
  String.intercalate "/" (((s.splitOn "/").foldl (fun acc p =>
    if p == "" || p == "." then acc else if p == ".." then acc.drop 1 else p :: acc)
      ([] : List String)).reverse)

def file (ctx : Context) (path : String) : E String := do
  let base := String.intercalate "/" ((ctx.cfg.get "in").splitOn "/").dropLast
  let root := ctx.cfg.get "root" base
  let key := normalize ((if path.startsWith "/" then root else base) ++ "/" ++ path)
  let some (_,s) := ctx.files.find? (fun p => normalize p.1 == key)
    | throw ("file not found (searched at " ++ key ++ ")")
  return s

def trim (s : String) : String := s.trimAscii.toString
def ws (s : CS) := s.dropWhile Char.isWhitespace
def unbom (s : String) := if s.startsWith "\uFEFF" then (s.drop 1).toString else s

def csv (s : String) (named : Fields) : Result := do
  let [sep] := ((Val.dict named).get "delimiter" (.str ",")).string.toList
    | throw "delimiter must be a single character"
  if sep.toNat > 127 then throw "delimiter must be an ASCII character"
  let dict := ((Val.dict named).get "row-type").string == "dictionary"
  let mut rows := []
  let mut row : List String := []
  let mut first : Option (List String) := none
  let mut cell := ""
  let mut quoted := false
  let mut skip := false
  let mut start := true
  let chars := s.toList ++ ['\n']
  for c in chars, next in (chars.drop 1 ++ ['\n']) do
    if skip then
      skip := false
    else if quoted then
      if c != '"' then cell := cell.push c
      else if next == '"' then
        cell := cell.push c
        skip := true
      else quoted := false
    else if c == sep then
      row := cell :: row
      cell := ""
      start := true
    else if c == '\n' || c == '\r' then
      if start && row.isEmpty then continue
      let r := (cell :: row).reverse
      if let some h := first then
        if h.length != r.length then throw "failed to parse CSV (unequal field lengths)"
        rows := (if dict then Val.dict (h.zip (r.map Val.str)) else .arr (r.map Val.str)) :: rows
      else
        first := some r
        if !dict then rows := Val.arr (r.map Val.str) :: rows
      row := []
      cell := ""
      start := true
    else
      if start && c == '"' then quoted := true else cell := cell.push c
      start := false
  return .arr rows.reverse

def baseNat (base : Nat) (s : CS) : Option Nat := do
  if s.isEmpty then return ← none
  let mut n := 0
  for c in s do
    let d := if c.isDigit then c.toNat - 48 else if c.toLower >= 'a' then c.toLower.toNat - 87 else 100
    if d >= base then return ← none
    n := n * base + d
  return n

def decimal (s : String) : Option Val := do
  if let some i := s.toInt? then return .int i
  let (m, e) ← match s.toLower.splitOn "e" with
    | [m] => some (m,"0")
    | [m,e] => some (m,e)
    | _ => none
  let exp ← (e.replace "+" "").toInt?
  let (a,b) ← match m.splitOn "." with
    | [a] => some (a,"")
    | [a,b] => some (a,b)
    | _ => none
  let n ← ((a ++ b).replace "+" "").toInt?
  let k := exp - (b.length : Int)
  let pow := Float.ofNat (10 ^ min k.natAbs 320)
  return .float (if k < 0 then Float.ofInt n / pow else Float.ofInt n * pow)

def failMsg (fmt : String) := "failed to parse " ++ fmt

def scalarChar (n : Nat) : E Char := do
  if (n >= 0xd800 && n <= 0xdfff) || n > 0x10ffff then throw "invalid Unicode scalar value"
  return Char.ofNat n

def quoted (q : Char) (xs : CS) (fmt : String) : E (String × CS) := do
  let mut tail := xs
  let mut acc := ""
  for _ in [:xs.length] do
    let c :: cs := tail | break
    tail := cs
    if c == q then
      if fmt == "YAML" && q == '\'' && cs.head? == some q then
        acc := acc.push q
        tail := cs.drop 1
      else return (acc,cs)
    else if c == '\\' && q == '"' then
      let e :: es := cs | break
      tail := es
      if e == 'u' || (fmt != "JSON" && (e == 'U' || e == 'x')) then
        let k := if e == 'u' then 4 else if e == 'U' then 8 else 2
        let some n := baseNat 16 (es.take k) | throw (failMsg fmt)
        tail := es.drop k
        if n >= 0xd800 && n <= 0xdbff then
          let '\\' :: 'u' :: rest := tail | throw (failMsg fmt)
          let some lo := baseNat 16 (rest.take 4) | throw (failMsg fmt)
          if lo < 0xdc00 || lo > 0xdfff then throw (failMsg fmt)
          tail := rest.drop 4
          acc := acc.push (← scalarChar (65536 + (n - 0xd800)*1024 + lo - 0xdc00))
        else acc := acc.push (← scalarChar n)
      else
        let some d := ([('t','\t'),('n','\n'),('r','\r'),('f',Char.ofNat 12),
          ('b',Char.ofNat 8),('/','/'),('\\','\\'),('"','"')]).lookup e | throw (failMsg fmt)
        acc := acc.push d
    else
      if fmt == "JSON" && c.toNat < 32 then throw (failMsg fmt)
      acc := acc.push c
  throw (failMsg fmt)

def put (fs : Fields) (k : String) (v : Val) : Fields :=
  if (fs.lookup k).isSome then fs.map (fun p => if p.1 == k then (k,v) else p)
  else fs ++ [(k,v)]

def atom (fmt s : String) : Result := do
  let t := if fmt == "YAML" then s.toLower else s
  if t == "true" || t == "false" then return .bool (t == "true")
  if (t == "null" && fmt != "TOML") || (fmt == "YAML" && (t == "~" || t == "")) then return .nil
  let mut num := s
  if fmt != "JSON" then
    num := num.replace "_" ""
    if num.startsWith "+" then num := (num.drop 1).toString
    for (p,b) in [("0x",16), ("0o",8), ("0b",2)] do
      if num.startsWith p then
        if let some n := baseNat b (num.toList.drop 2) then return .int n
  else
    let ds := if s.startsWith "-" then s.toList.drop 1 else s.toList
    let ds' := ds.dropWhile Char.isDigit
    if !(ds.headD ' ').isDigit || (ds.head? == some '0' && ((ds.drop 1).headD ' ').isDigit) then
      throw (failMsg fmt)
    let mut es := ds'
    if let '.' :: rest := es then
      if !(rest.headD ' ').isDigit then throw (failMsg fmt)
      es := rest.dropWhile Char.isDigit
    if let c :: cs := es then
      let digits := if "+-".toList.contains (cs.headD ' ') then cs.drop 1 else cs
      if c.toLower != 'e' || digits.isEmpty || !digits.all Char.isDigit then throw (failMsg fmt)
  if let some v := decimal num then return v
  if fmt == "JSON" then throw (failMsg fmt)
  return .str s

def fieldKey (fmt : String) (cs : CS) (sep : Char) : E (String × CS) := do
  if let c :: rest := cs then
    if c == '"' || (c == '\'' && fmt != "JSON") then return ← quoted c rest fmt
  if fmt == "JSON" then throw (failMsg fmt)
  let key := cs.takeWhile (· != sep)
  return (trim (String.ofList key),cs.drop key.length)

def flow (fmt : String) : Nat → CS → E (Val × CS)
  | 0, _ => throw (failMsg fmt)
  | fuel+1, raw => do
    let cs := ws raw
    let c :: rest := cs | throw (failMsg fmt)
    if c == '"' || (c == '\'' && fmt != "JSON") then
      let (s,r) ← quoted c rest fmt
      return (.str s,r)
    if c == '[' || c == '{' then
      let obj := c == '{'
      let sep := if fmt == "TOML" then '=' else ':'
      let close := if obj then '}' else ']'
      let mut rem := ws rest
      let mut arr := []
      let mut fs := []
      for _ in [:rest.length+1] do
        if rem.head? == some close then
          return (if obj then .dict fs else .arr arr.reverse,rem.drop 1)
        let mut key := ""
        if obj then
          let (k,t) ← fieldKey fmt rem sep
          let x :: tail := ws t | throw (failMsg fmt)
          if x != sep then throw (failMsg fmt)
          key := k
          rem := tail
        let (v,t) ← flow fmt fuel rem
        if obj then fs := put fs key v else arr := v :: arr
        let x :: tail := ws t | throw (failMsg fmt)
        if x == close then return (if obj then .dict fs else .arr arr.reverse, tail)
        if x != ',' then throw (failMsg fmt)
        rem := ws tail
        if fmt == "JSON" && rem.head? == some close then throw (failMsg fmt)
      throw (failMsg fmt)
    let token := cs.takeWhile (fun d => d != ',' && d != ']' && d != '}')
    return (← atom fmt (trim (String.ofList token)),cs.drop token.length)

def parse (fmt s : String) : Result := do
  if fmt == "YAML" && !"['\"{".toList.contains (s.toList.headD ' ') then return ← atom fmt s
  let (v,r) ← flow fmt (s.length+1) s.toList
  if !(ws r).isEmpty then throw (failMsg fmt)
  return v

-- Keep delimiters inside quoted strings when finding a comment or block separator.
def before (s : String) (mark : Char) : String := Id.run do
  let mut q := ' '
  let mut acc := ""
  let mut esc := false
  let mut prev := ' '
  for c in s.toList, n in (s.toList.drop 1 ++ [' ']) do
    if q == ' ' then
      if c == mark && (c != ':' || n.isWhitespace) && (c != '#' || prev.isWhitespace) then break
      if c == '"' || c == '\'' then q := c
    else if esc then esc := false
    else if c == q then q := ' '
    else if c == '\\' && q == '"' then esc := true
    acc := acc.push c
    prev := c
  return acc

def unkey (s : String) : String :=
  match parse "YAML" s with
  | .ok (.str x) => x
  | _ => s

abbrev Lines := List (Nat × String)
def dash (s : String) := s == "-" || s.startsWith "- "

def yamlNode : Nat → Lines → Result
  | 0, _ => throw (failMsg "YAML")
  | n+1, lines => do
    let (d,head) :: _ := lines | return .nil
    let seq := dash head
    let mut xs := []
    let mut fs := []
    let mut rest := lines
    for _ in [:lines.length] do
      let (i,s) :: tail := rest | break
      if i != d || seq != dash s then throw (failMsg "YAML")
      let key := before s ':'
      if !seq && (key == s || s.startsWith "{" || s.startsWith "[") then
        return ← parse "YAML" s
      let sub := tail.takeWhile fun (j,t) => j > d || (!seq && j == d && dash t)
      rest := tail.drop sub.length
      let inline := trim (s.drop (if seq then 1 else key.length + 1)).toString
      let mut v := Val.nil
      if inline == "" then
        if !sub.isEmpty then v ← yamlNode n sub
      else if inline == "|" || inline == "|-" || inline == ">" || inline == ">-" then
        v := .str (String.intercalate (if inline.startsWith "|" then "\n" else " ") (sub.map Prod.snd)
                ++ if inline.endsWith "-" then "" else "\n")
      else if seq && (dash inline || before inline ':' != inline) then
        v ← yamlNode n ((d+2,inline)::sub)
      else v ← parse "YAML" inline
      if seq then xs := v :: xs else fs := put fs (unkey (trim key)) v
    return if seq then .arr xs.reverse else .dict fs

def parseYaml (s : String) : Result :=
  let ls := (s.splitOn "\n").filterMap fun line =>
    let body := trim (before line '#')
    if ["","---","..."].contains body then none
    else some ((line.toList.takeWhile (· == ' ')).length, body)
  yamlNode (s.length+1) ls

-- Table paths descend through the last element of an array of tables.
def assign (v : Val) (appendTable : Bool) : List String → Val → Val
  | [], old => if appendTable then .arr (old.list ++ [v]) else v
  | k :: ks, old =>
    let fs := old.fields
    let x := old.get k
    let upd := match x with
      | .arr vs => .arr (vs.dropLast ++ [assign v appendTable ks (vs.getLast?.getD .nil)])
      | _ => assign v appendTable ks x
    .dict (put fs k upd)

def keys (s : String) : List String := Id.run do
  let mut rem := trim s
  let mut acc := []
  for _ in [:s.length+1] do
    if rem.isEmpty then break
    let k := before rem '.'
    acc := unkey (trim k) :: acc
    rem := (rem.drop (k.length+1)).toString
  return acc.reverse

def parseToml (s : String) : Result := do
  let mut obj := Val.dict []
  let mut path := []
  let mut buf := ""
  for ln in s.splitOn "\n" do
    let line := trim (before ln '#')
    if line.isEmpty then continue
    if buf.isEmpty && line.startsWith "[" then
      let multi := line.startsWith "[["
      let k := if multi then 2 else 1
      if !(line.endsWith "]") then throw (failMsg "TOML")
      path := keys (((line.drop k).dropEnd k).toString)
      obj := assign (.dict []) multi path obj
    else
      buf := buf ++ line
      let key := before buf '='
      if key == buf then throw (failMsg "TOML")
      let val := trim (buf.drop (key.length+1)).toString
      if val.startsWith "[" && !val.endsWith "]" then continue
      obj := assign (← parse "TOML" val) false (path ++ keys key) obj
      buf := ""
  if buf != "" then throw (failMsg "TOML")
  return obj

abbrev Json := Bool → Val → String

def tomlKey (json : Json) (s : String) : String :=
  if !s.isEmpty && s.toList.all (fun c => c.isAlphanum || c == '-' || c == '_') then s
  else json false (.str s)

def inlineToml (json : Json) : Nat → Val → E String
  | 0, _ => throw "too deeply nested"
  | n+1, v => do
    match v with
    | .nil => throw "failed to encode TOML (unsupported none value)"
    | .arr xs =>
      return "[" ++ String.intercalate ", " (← xs.mapM (inlineToml json n)) ++ "]"
    | .dict fs =>
      let pairs ← fs.mapM fun (k,x) => do
        return tomlKey json k ++ " = " ++ (← inlineToml json n x)
      return "{ " ++ String.intercalate ", " pairs ++ " }"
    | _ => return json false v

def tomlTables (json : Json) (pretty : Bool) : Nat → List String → Fields → E String
  | 0, _, _ => throw "too deeply nested"
  | n+1, path, fs => do
    let mut body := ""
    let mut tables := ""
    for (k,v) in fs do
      let key := tomlKey json k
      let p := path ++ [key]
      let multi := !v.list.isEmpty && v.list.all (·.kind == "dictionary")
      if multi || v.kind == "dictionary" then
        for x in (if multi then v.list else [v]) do
          let hdr := (if multi then "[[" else "[") ++ String.intercalate "." p ++
            (if multi then "]]\n" else "]\n")
          tables := tables ++ (if tables == "" then "" else "\n") ++ hdr ++
            (← tomlTables json pretty n p x.fields)
      else
        let mut val ← inlineToml json n v
        if pretty && v.list.length > 1 then
          val := "[\n    " ++ String.intercalate ",\n    " (← v.list.mapM (inlineToml json n)) ++ ",\n]"
        body := body ++ key ++ " = " ++ val ++ "\n"
    return body ++ (if tables == "" || body == "" then "" else "\n") ++ tables

def entityText (s : CS) : E String := do
  let mut acc := ""
  let mut ent := ""
  let mut inside := false
  for c in s do
    if inside then
      if c != ';' then ent := ent.push c
      else
        let some u := (match ent with
          | "amp" => some 38 | "lt" => some 60 | "gt" => some 62
          | "quot" => some 34 | "apos" => some 39
          | _ => if ent.startsWith "#x" then baseNat 16 (ent.toList.drop 2)
                 else if ent.startsWith "#" then baseNat 10 (ent.toList.drop 1) else none)
          | throw (failMsg "XML")
        acc := acc.push (← scalarChar u)
        ent := ""
        inside := false
    else if c == '&' then inside := true
    else acc := acc.push c
  if inside then throw (failMsg "XML")
  return acc

def xmlName (cs : CS) := cs.takeWhile fun c => !c.isWhitespace && !"/>=".toList.contains c

def xmlElem (tag : String) (attrs : Fields) (kids : List Val) : Val :=
  .dict [("tag",.str ((tag.splitOn ":").getLast?.getD tag)), ("attrs",.dict attrs), ("children",.arr kids.reverse)]

def parseXml (s : String) : Result := do
  let err := failMsg "XML"
  let mut stack : List (String × Fields × List Val) := []
  let mut nodes := []
  let mut rem := s.toList
  for _ in [:s.length+1] do
    if rem.isEmpty then break
    if rem.head? != some '<' then
      let t := rem.takeWhile (· != '<')
      rem := rem.drop t.length
      let txt ← entityText t
      if stack.isEmpty then
        if trim txt != "" then throw err
      else nodes := Val.str txt :: nodes
    else if rem.take 2 == "<?".toList || rem.take 2 == "<!".toList then
      let data := rem.take 9 == "<![CDATA[".toList
      let comment := rem.take 4 == "<!--".toList
      let stop := (if data then "]]>" else if comment then "-->" else ">").toList
      rem := rem.drop (if data then 9 else if comment then 4 else 2)
      let mut acc := ""
      for _ in [:rem.length+1] do
        if rem.take stop.length == stop then break
        let c :: cs := rem | throw err
        if data then acc := acc.push c
        rem := cs
      if data then nodes := Val.str acc :: nodes
      rem := rem.drop stop.length
    else if rem.take 2 == "</".toList then
      let (tag,attrs,kids) :: rest := stack | throw err
      stack := rest
      let t := xmlName (rem.drop 2)
      let '>' :: cs := ws (rem.drop (2+t.length)) | throw err
      if tag != String.ofList t then throw err
      nodes := xmlElem tag attrs nodes :: kids
      rem := cs
    else
      let t := xmlName (rem.drop 1)
      if t.isEmpty then throw err
      let tag := String.ofList t
      rem := ws (rem.drop (t.length+1))
      let mut attrs := []
      for _ in [:rem.length+1] do
        if let '/' :: '>' :: cs := rem then
          rem := cs
          nodes := xmlElem tag attrs [] :: nodes
          break
        if let '>' :: cs := rem then
          rem := cs
          stack := (tag,attrs,nodes) :: stack
          nodes := []
          break
        let k := xmlName rem
        let '=' :: vs := ws (rem.drop k.length) | throw err
        let q :: val := ws vs | throw err
        if q != '"' && q != '\'' then throw err
        let raw := val.takeWhile (· != q)
        attrs := put attrs (String.ofList k) (.str (← entityText raw))
        rem := ws (val.drop (raw.length+1))
  if !stack.isEmpty || nodes.length != 1 then throw err
  return .arr nodes

def bigEndian (n count : Nat) : BS :=
  (List.range count).reverse.map fun i => (n >>> (8*i)).toUInt8

def cHead (major n : Nat) : BS :=
  let b := major * 32
  if n < 24 then [(b+n).toUInt8] else
  let w := if n < 256 then 0 else if n < 65536 then 1 else if n < 4294967296 then 2 else 3
  (b+24+w).toUInt8 :: bigEndian n (2^w)

def encodeCbor : Nat → Val → E BS
  | 0, _ => throw "too deeply nested"
  | n+1, v => do
    match v with
    | .nil => return [246]
    | .bool b => return [if b then 245 else 244]
    | .int i => return if i < 0 then cHead 1 (i.natAbs-1) else cHead 0 i.toNat
    | .float f => return 251 :: bigEndian f.toBits.toNat 8
    | .obj "bytes" .. =>
      let bs ← asBytes v
      return cHead 2 bs.length ++ bs
    | .arr xs => return cHead 4 xs.length ++ (← xs.mapM (encodeCbor n)).flatten
    | .dict fs =>
      let pairs ← fs.mapM fun (k,x) => do
        return (← encodeCbor n (.str k)) ++ (← encodeCbor n x)
      return cHead 5 fs.length ++ pairs.flatten
    | _ =>
      let bs := utf v.string
      return cHead 3 bs.length ++ bs

def decodeCbor : Nat → BS → E (Val × BS)
  | 0, _ => throw (failMsg "CBOR")
  | n+1, bs => do
    let err := failMsg "CBOR"
    let h :: t := bs | throw err
    let major := h.toNat / 32
    let ai := h.toNat % 32
    let w := if ai < 24 || ai == 31 then 0 else 2^(ai-24)
    if w > 8 || (t.take w).length != w then throw err
    let m := if w == 0 then ai else (t.take w).foldl (fun a b => a * 256 + b.toNat) 0
    let mut rest := t.drop w
    match major with
    | 0 => return (.int m,rest)
    | 1 => return (.int (-1 - (m : Int)),rest)
    | 2 | 3 =>
      let raw := rest.take m
      if raw.length != m then throw err
      if major == 2 then return (bytes raw, rest.drop m)
      return (.str (← fromUtf raw),rest.drop m)
    | 4 | 5 =>
      let mut xs := []
      let mut fs := []
      for _ in [:(if ai == 31 then rest.length+1 else m)] do
        if ai == 31 && rest.head? == some 255 then
          rest := rest.drop 1
          break
        let (x,r) ← decodeCbor n rest
        if major == 4 then
          xs := x :: xs
          rest := r
        else
          let (y,r') ← decodeCbor n r
          fs := (x.string,y) :: fs
          rest := r'
      return (if major == 4 then .arr xs.reverse else .dict fs.reverse,rest)
    | 6 => decodeCbor n rest
    | _ =>
      match ai with
      | 20 | 21 => return (.bool (ai == 21),rest)
      | 22 | 23 => return (.nil,rest)
      | 25 =>
        let exp := m / 1024 % 32
        let f := Float.ofNat (m % 1024 + if exp == 0 then 0 else 1024) *
          Float.ofNat (2^((max exp 1)-1)) / 16777216
        return (.float (if m >= 32768 then -f else f),rest)
      | 26 => return (.float (Float32.ofBits m.toUInt32).toFloat,rest)
      | 27 => return (.float (Float.ofBits m.toUInt64),rest)
      | _ => throw err

def csvWrite (v : Val) (opts : Val) : String := Id.run do
  let sep := (opts.get "delimiter" (.str ",")).string
  let emit := fun (xs : List String) => String.intercalate sep (xs.map (fun s =>
    if s.contains sep || s.contains '"' || s.contains '\n' || s.contains '\r' then
      "\"" ++ s.replace "\"" "\"\"" ++ "\"" else s)) ++ "\n"
  let keys := (v.list.headD .nil).fields.map Prod.fst
  let mut out := if keys.isEmpty then "" else emit keys
  for x in v.list do
    out := out ++ emit (if keys.isEmpty then x.list.map Val.string else keys.map (fun k => (x.get k).string))
  return out

def escapeXml (s : String) :=
  (((s.replace "&" "&amp;").replace "<" "&lt;").replace ">" "&gt;").replace "\"" "&quot;"

def xmlWrite : Nat → Val → E String
  | 0, _ => throw "too deeply nested"
  | n+1, v => do
    match v with
    | .arr xs => return String.join (← xs.mapM (xmlWrite n))
    | .dict _ =>
      let tag := (v.get "tag").string
      let attrs := String.join ((v.get "attrs").fields.map fun (k,x) =>
        " " ++ k ++ "=\"" ++ escapeXml x.string ++ "\"")
      let kids ← xmlWrite n (v.get "children" (.arr []))
      return "<" ++ tag ++ attrs ++ ">" ++ kids ++ "</" ++ tag ++ ">"
    | _ => return escapeXml v.string

def source (ctx : Context) (v : Val) (decode : Bool) : E BS := do
  if !decode then
    if let .str path := v then return utf (← file ctx path)
  asBytes v

def jsonError (s : String) : String := Id.run do
  let cs := s.toList
  let significant := ws cs
  let mut offset := cs.length - significant.length
  let mut msg := "expected value"
  if let c :: rest := significant then
    if c == '{' || c == '[' then
      let more := ws rest
      offset := cs.length - more.length
      if more.isEmpty then
        msg := if c == '{' then "EOF while parsing an object" else "EOF while parsing a list"
        offset := offset-1
      else if c == '{' && more.head? != some '"' then msg := "key must be a string"
      else if (trim s).endsWith ",}" || (trim s).endsWith ",]" then
        msg := "trailing comma"
        offset := (trim s).length-1
      else if let some after := (s.splitOn ":")[1]? then
        offset := cs.length - (ws after.toList).length
    else if "ntf".toList.contains c then
      let word := if c == 't' then "true" else if c == 'n' then "null" else "false"
      let matching := ((word.toList.zip significant).takeWhile fun (a,b) => a == b).length
      offset := offset + matching
      msg := "expected ident"
  else msg := "EOF while parsing a value"
  let lines := (String.ofList (cs.take offset)).splitOn "\n"
  let line := toString lines.length
  let col := toString ((lines.getLast?.getD "").length + if offset < cs.length then 1 else 0)
  return "failed to parse JSON (" ++ msg ++ " at line " ++ line ++ " column " ++ col ++ " at " ++ line ++ ":" ++ col ++ ")"

def loadData (ctx : Context) (fmt : String) (v : Val) (named : Fields) (decode : Bool) : Result := do
  let bs ← source ctx v decode
  if fmt == "cbor" then
    let (x,_) ← decodeCbor (bs.length+1) bs
    return x
  let s := unbom (← fromUtf bs)
  match fmt with
  | "json" => match parse "JSON" s with
    | .ok x => return x
    | .error _ => throw (jsonError s)
  | "yaml" => parseYaml s
  | "toml" => parseToml s
  | "xml" => parseXml s
  | _ => csv s named

def builtin (ctx : Context) (name : String) (args : List Val) (named : Fields)
    (json : Bool → Val → String) (yaml : Val → String) : Option Result :=
  let opts := Val.dict named
  let v := args.headD (opts.get "source" (opts.get "value" (opts.get "path")))
  let pretty := (opts.get "pretty" (.bool true)).string != "false"
  match name with
  | "json.encode" => some (.ok (.str (json pretty v)))
  | "yaml.encode" => some (.ok (.str (yaml v)))
  | "csv.encode" => some (.ok (.str (csvWrite v opts)))
  | "toml.encode" => some do
    if v.kind != "dictionary" then throw "failed to encode TOML (expected dictionary)"
    return .str (← tomlTables json pretty 256 [] v.fields)
  | "cbor.encode" => some do return bytes (← encodeCbor 256 v)
  | "xml.encode" => some do return .str (← xmlWrite 256 v)
  | "read" => some do
    let s ← file ctx v.string
    match opts.get "encoding" (.str "utf8") with
    | .nil => return bytes (utf s)
    | .str "utf8" | .str "utf-8" => return .str (unbom s)
    | _ => throw "unknown encoding"
  | "bytes" | "str.encode" => some do return bytes (← asBytes v)
  | "str.decode" | "bytes.decode" => some do return .str (← fromUtf (← asBytes v))
  | "str" => if v.kind == "bytes" then some do return .str (← fromUtf (← asBytes v)) else none
  | "str.from-unicode" => some do
    let .int i := v | throw "expected integer"
    if i < 0 then throw "invalid Unicode scalar value"
    return .str (String.singleton (← scalarChar i.toNat))
  | "str.to-unicode" => some do
    let [c] := v.string.toList | throw "expected a single character"
    return .int c.toNat
  | _ =>
    let fmt := (name.splitOn ".").headD ""
    if ["json","yaml","csv","toml","xml","cbor"].contains fmt &&
        (name == fmt || name == fmt ++ ".decode") then
      some (loadData ctx fmt v named (name != fmt))
    else none

end Ty.Formats


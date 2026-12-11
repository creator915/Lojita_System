import Mill.Types
import Mill.Color
namespace Mill.Table
open Mill.Color
open Mill.Types

-- Input and output format options are independent. The caller has already
-- decoded named and escaped separators.
private def anyOpt (c : Cmd) (ls : List String) : Bool :=
  ls.any c.has

private def toggle (c : Cmd) (on off : List String) (d := false) : Bool :=
  c.opts.foldl (fun b kv =>
    if on.contains kv.1 then true else if off.contains kv.1 then false else b) d

private def implicitHeader (c : Cmd) : Bool :=
  toggle c ["-N", "--implicit-csv-header", "--implicit-tsv-header",
    "--implicit-csvlite-header", "--implicit-header"] ["--no-implicit-csv-header",
    "--no-implicit-tsv-header", "--explicit-csv-header"]

private def headerless (c : Cmd) : Bool :=
  toggle c ["-N", "-H", "--headerless-csv-output", "--headerless-tsv-output",
    "--headerless-csvlite-output", "--headerless-output", "--headerless-pprint-output"]
    ["--no-headerless-csv-output", "--no-headerless-tsv-output"]

private def ragged (c : Cmd) : Bool :=
  toggle c ["--allow-ragged-csv-input", "--allow-ragged-tsv-input", "--ragged",
    "--allow-ragged-csvlite-input"] ["--no-allow-ragged-csv-input", "--no-allow-ragged-tsv-input"]

private def defaultFS : String → String
  | "nidx" | "pprint" => " "
  | "xtab" => "\n"
  | "tsv" => "\t"
  | _ => ","

private def repeatFS (c : Cmd) : Bool :=
  toggle c ["--repifs", "--repfs"] ["--no-repifs", "--no-repfs"] (c.name == "pprint")

private def value (c : Cmd) (s : String) : V :=
  let mode := c.opts.foldl (fun m p =>
    match p.1 with
    | "-S" | "--infer-none" | "--strings-only" => "str"
    | "-F" | "--infer-int-as-float" | "--infer-float" => "float"
    | "-A" | "--infer-all" | "--infer-int" => "all"
    | _ => m) "all"
  if mode == "str" then str s else
    let v := infer s
    if mode == "float" && v.k == "int" then .atom "float" v.s
    else if c.has "--infer-octal" && s.startsWith "0" && s.length > 1 && s.toList.all Char.isDigit then .atom "int" s
    else v

-- Retain occurrence order. With deduplication off, a later occurrence
-- replaces the value in the original position.
private def addField (c : Cmd) (r : Row) (key s : String) : Row := Id.run do
  let v := value c s
  if !(r.fs.lookup key).isSome || c.has "--no-dedupe-field-names" then
    return r.set key v
  for n in [2:r.fs.length+2] do
    let k := key ++ "_" ++ toString n
    if (r.fs.lookup k).isNone then return r.set k v
  return r

private def splitLiteral (s sep : String) : List String :=
  if sep.isEmpty then s.toList.map String.singleton else s.splitOn sep

-- A final terminator ends a record rather than starting a new one.
private def records (s sep : String) : List String :=
  if s.isEmpty then [] else
    let xs := splitLiteral s sep
    if !sep.isEmpty && s.endsWith sep then xs.dropLast else xs

private def whitespace (ch : Char) : Bool :=
  ch.isWhitespace || ch == '\x0b' || ch == '\x0c'

private def splitFields (s sep : String) (collapse : Bool) : List String :=
  if ["\\s+", "[[:space:]]+", "[ \t]+", "[ \\t]+"].contains sep then
    ((s.map fun ch => if whitespace ch then ' ' else ch).splitOn " ").filter (!·.isEmpty)
  else
    let xs := splitLiteral s sep
    if collapse then xs.filter (!·.isEmpty) else xs

-- Only the first pair separator (or separator run) is structural.
private def splitPair (s sep : String) (collapse : Bool) : Option (String × String) :=
  if sep.isEmpty then none else
    match s.splitOn sep with
    | k :: v :: vs =>
      let parts := if collapse then (v :: vs).dropWhile String.isEmpty else v :: vs
      some (k, String.intercalate sep parts)
    | _ => none

private def parseSimple (c : Cmd) (s : String) : Rows := Id.run do
  let fs := c.opt "--ifs" (defaultFS c.name)
  let ps := c.opt "--ips" "="
  let rs := c.opt "--irs" "\n"
  let collapse := repeatFS c
  let mut out := #[]
  for line in records s rs do
    let mut row : Row := {}
    let mut i := 0
    let parts := if line.isEmpty then [] else if c.name == "nidx" && !c.has "--ifs" then Id.run do
        let mut words := #[]
        let mut w := ""
        let mut space := false
        for ch in line.toList do
          if ch.isWhitespace then
            if !space then words := words.push w; w := ""
            space := true
          else
            w := w.push ch
            space := false
        return (words.push w).toList
      else splitFields line fs collapse
    for entry in parts do
      i := i + 1
      if entry.isEmpty && c.name == "dkvp" then continue
      let pair := if c.name == "nidx" then none else splitPair entry ps (c.has "--repips")
      let (k, v) := pair.getD (toString i, entry)
      row := addField c row k v
    out := out.push row
  return out.toList

private def parseXtab (c : Cmd) (s : String) : Rows := Id.run do
  let fs := c.opt "--ifs" "\n"
  let ps := c.opt "--ips" " "
  let rs := c.opt "--irs" ""
  let collapse := toggle c ["--repips"] ["--no-repips"] true
  let lines := if rs.isEmpty || rs == fs then records s fs else
    (records s rs).flatMap (fun x => records x fs ++ [""])
  let mut out := #[]
  let mut row : Row := {}
  for line in lines do
    if line.isEmpty then
      if !row.fs.isEmpty then out := out.push row
      row := {}
    else
      let (k, v) := if !c.has "--ips" && collapse then
          let chars := line.toList
          (String.ofList (chars.takeWhile (!whitespace ·)),
           String.ofList ((chars.dropWhile (!whitespace ·)).dropWhile whitespace))
        else (splitPair line ps collapse).getD (line, "")
      row := addField c row k v
  if !row.fs.isEmpty then out := out.push row
  return out.toList

-- TSV uses backslash escapes, not CSV quotes. Consume each escape once
-- so that a literal backslash followed by 'n' survives round-tripping.
private def unescapeTSV (s : String) : String := Id.run do
  let mut b := ""
  let mut esc := false
  for x in s.toList do
    if esc then
      b := match x with
        | 'n' => b.push '\n'
        | 'r' => b.push '\r'
        | 't' => b.push '\t'
        | '\\' => b.push '\\'
        | _ => (b.push '\\').push x
      esc := false
    else if x == '\\' then esc := true
    else b := b.push x
  if esc then b := b.push '\\'
  return b

private def escapeTSV (s : String) : String := Id.run do
  let mut b := ""
  for x in s.toList do
    b := match x with
      | '\n' => b ++ "\\n"
      | '\r' => b ++ "\\r"
      | '\t' => b ++ "\\t"
      | '\\' => b ++ "\\\\"
      | _ => b.push x
  return b

private inductive CSVMode where
  | start | bare | quoted | close
  deriving BEq

private structure Scanned where
  data : Array (List String) := #[]
  error : String := ""

private def csvError (first line col : Nat) (msg : String) : String :=
  (if first == line then "parse error on line " ++ toString line
   else "record on line " ++ toString first ++ "; parse error on line " ++ toString line) ++
  ", column " ++ toString col ++ ": " ++ msg

-- A record separator inside quotes is data. Delay committing a closing
-- quote by one character to distinguish doubled quotes and lazy quotes.
private def scanCsv (c : Cmd) (s : String) : Scanned := Id.run do
  let fs := (c.opt "--ifs" ",").toList
  let rs := (c.opt "--irs" "\n").toList
  let relaxed := anyOpt c ["--lazy-quotes", "--csv-lazy-quotes"]
  let trim := anyOpt c ["--csv-trim-leading-space", "--trim-leading-space"]
  let collapse := false
  let mut mode := CSVMode.start
  let mut field := ""
  let mut fields : Array String := #[]
  let mut rows : Array (List String) := #[]
  let mut line := 1
  let mut first := 1
  let mut col := 1
  let mut skip := 0
  let mut active := false
  let chars := s.toList
  let mut rest := chars
  for x in chars do
    let here := rest
    rest := rest.drop 1
    let l := line
    let pos := col
    if x == '\n' then
      line := line + 1
      col := 1
    else col := col + x.utf8Size
    if skip > 0 then
      skip := skip - 1
      continue
    if mode == .quoted then
      if x == '"' then mode := .close
      else field := field.push x
      continue
    if !rs.isEmpty && rs.isPrefixOf here then
      if active then
        if !collapse || mode != .start then fields := fields.push field
        rows := rows.push fields.toList
      else rows := rows.push [""]
      field := ""
      fields := #[]
      mode := .start
      active := false
      skip := rs.length - 1
      first := line
      continue
    active := true
    if !fs.isEmpty && fs.isPrefixOf here then
      if !collapse || mode != .start then fields := fields.push field
      field := ""
      mode := .start
      skip := fs.length - 1
      continue
    if mode == .close then
      if x == '"' then
        field := field.push x
        mode := .quoted
      else if relaxed then
        field := (field.push '"').push x
        mode := .quoted
      else
        return ⟨(if fields.isEmpty then rows else rows.push fields.toList), csvError first l (pos-1) "extraneous or missing \" in quoted-field"⟩
    else if x == '"' && mode == .start then mode := .quoted
    else if x == '"' && !relaxed then
      return ⟨(if fields.isEmpty then rows else rows.push fields.toList), csvError first l pos "bare \" in non-quoted-field"⟩
    else if !(trim && mode == .start && whitespace x) then
      mode := .bare
      field := field.push x
  if mode == .quoted && !relaxed then
    return ⟨(if fields.isEmpty then rows else rows.push fields.toList), csvError first line col "extraneous or missing \" in quoted-field"⟩
  if active then
    if !collapse || mode != .start then fields := fields.push field
    rows := rows.push fields.toList
  return {data := rows}

-- Empty lists mark schema boundaries for the line-oriented table readers.
private def scanLines (c : Cmd) (s : String) : Scanned := Id.run do
  let fs := c.opt "--ifs" (defaultFS c.name)
  let rs := c.opt "--irs" "\n"
  let collapse := repeatFS c
  let mut rows := #[]
  for line in records s rs do
    if line.isEmpty then
      rows := rows.push []
      continue
    let values := splitFields line fs collapse
    rows := rows.push (if c.name == "tsv" then values.map unescapeTSV else values)
  return {data := rows}

private def numbered (n : Nat) : List String :=
  (List.range n).map (fun i => toString (i+1))

private def parseHeadered (c : Cmd) (s file : String) : Result := Id.run do
  let data := if c.name == "csv" then scanCsv c s else scanLines c s
  let auto := implicitHeader c
  let flexible := ragged c
  let mut head : List String := []
  let mut rows : Array Row := #[]
  let mut n := 0
  for values in data.data do
    n := n + 1
    if values.isEmpty then
      head := []
      continue
    if head.isEmpty then
      if auto then head := numbered values.length
      else
        head := values
        continue
    if !flexible && head.length != values.length then
      let fmt := if c.name == "tsv" then "TSV" else "CSV"
      let msg := fmt ++ " header/data length mismatch " ++ toString head.length ++
        " != " ++ toString values.length ++ " at filename " ++ file ++ (if c.name == "csv" then " row " else " line ") ++ toString n
      return {failMsg msg with rows := rows.toList}
    let mut row : Row := {}
    let mut vs := values
    for k in head do
      if vs.isEmpty && c.name == "csv" then break
      let v := vs.headD ""
      row := addField c row k (if c.name == "pprint" && v == "-" then "" else v)
      vs := vs.drop 1
    let mut idx := head.length
    for v in vs do
      idx := idx + 1
      row := addField c row (toString idx) v
    rows := rows.push row
  if !data.error.isEmpty && !flexible then return {failMsg data.error with rows := rows.toList}
  return ok rows.toList

def parse (c : Cmd) (s file : String) : Result :=
  match c.name with
  | "nidx" | "dkvp" => ok (parseSimple c s)
  | "xtab" => ok (parseXtab c s)
  | "csv" | "csvlite" | "pprint" | "tsv" =>
    let body := if s.startsWith "\uFEFF" then (s.drop 1).toString else s
    parseHeadered c body file
  | _ => failMsg ("unsupported input format: " ++ c.name)

private def renderSimple (c : Cmd) (rows : Rows) : Result := Id.run do
  let fs := c.opt "--ofs" (defaultFS c.name)
  let ps := c.opt "--ops" "="
  let rs := c.opt "--ors" "\n"
  let mut out := ""
  for row in rows do
    let parts := row.fs.map fun (k,v) =>
      if c.name == "nidx" then paint c false v.s else paint c true k ++ ps ++ paint c false v.s
    out := out ++ String.intercalate fs parts ++ rs
  return {out}

private def pad (right : Bool) (width : Nat) (s : String) : String :=
  let spaces := rep (width-s.length) ' '
  if right then spaces ++ s else s ++ spaces

private def justifyRight (c : Cmd) : Bool :=
  toggle c ["--right", "--right-justify"] ["--left", "--left-justify"]

private def renderXtab (c : Cmd) (rows : Rows) : Result := Id.run do
  let fs := c.opt "--ofs" "\n"
  let ps := c.opt "--ops" " "
  let rs := c.opt "--ors" (fs ++ fs)
  let right := justifyRight c
  let mut out := ""
  let mut first := true
  for row in rows do
    if !first then out := out ++ (if row.fs.isEmpty then fs else rs)
    if first && row.fs.isEmpty then out := out ++ fs; continue
    first := false
    let kw := row.fs.foldl (fun n p => max n p.1.length) 0
    let vw := row.fs.foldl (fun n p => max n p.2.s.length) 0
    let lines := row.fs.map fun (k,v) =>
      paint c true k ++ rep (kw-k.length) ' ' ++ ps ++ (if right then rep (vw-v.s.length) ' ' else "") ++ paint c false v.s
    out := out ++ String.intercalate fs lines
  if !first then out := out ++ fs
  return {out}

private def quoteCSV (c : Cmd) (fs rs s : String) : String :=
  let needs := (!fs.isEmpty && s.contains fs) || s.contains '"' || s.contains '\n' || s.contains '\r'
  if c.has "--quote-all" || needs then
    "\"" ++ (s.replace "\"" "\"\"") ++ "\""
  else s

private def renderFixed (c : Cmd) (rows : Rows) : Result := Id.run do
  let first :: _ := rows | return {}
  let fs := c.opt "--ofs" (defaultFS c.name)
  let rs := c.opt "--ors" "\n"
  let tsv := c.name == "tsv"
  let encode := if tsv then escapeTSV else quoteCSV c fs rs
  let line := fun (xs : List String) => String.intercalate fs (xs.map fun v => paint c false (encode v)) ++ rs
  let header := first.keys
  let mut out := if headerless c then "" else String.intercalate fs (header.map fun k => paint c true (encode k)) ++ rs
  for row in rows do
    let ks := row.keys
    if header.isPrefixOf ks then
      out := out ++ line (row.fs.map (·.2.s))
    else if !ks.isPrefixOf header then
      let err := "mlr: " ++ (if tsv then "TSV" else "CSV") ++ " schema change: first keys \"" ++
        String.intercalate fs header ++ "\"; current keys \"" ++ String.intercalate fs ks ++
        "\"\nmlr: exiting due to data error\n"
      return {out, err, code := 1}
    else
      out := out ++ line (header.map fun k => (row.get k).s)
  return {out}

private def renderLite (c : Cmd) (rows : Rows) : Result := Id.run do
  let fs := c.opt "--ofs" ","
  let rs := c.opt "--ors" "\n"
  let noHeader := headerless c
  let mut prev : Option (List String) := none
  let mut out := ""
  for row in rows do
    let ks := row.keys
    if ks.isEmpty then
      if prev.isSome then out := out ++ rs
      prev := none
      continue
    if !noHeader && prev != some ks then
      if prev.isSome then out := out ++ rs
      out := out ++ String.intercalate fs ks ++ rs
    prev := some ks
    out := out ++ String.intercalate fs (row.fs.map (·.2.s)) ++ rs
  return {out}

private def prettyLine (c : Cmd) (isKey : Bool) (widths : List Nat) (xs : List String)
    (right barred : Bool) (sep : String) : String := Id.run do
  let mut out := if barred then "| " else ""
  let mut i := xs.length
  for x in xs, w in widths do
    i := i - 1
    -- Avoid padding the right edge in bare left-aligned output.
    let y := paint c isKey x
    out := out ++ (if !right && !barred && i == 0 then y else pad right (w + y.length - x.length) y)
    if i > 0 then out := out ++ (if barred then " | " else sep)
  if barred then out := out ++ " |"
  return out

-- Each contiguous run of identical keys gets its own column widths.
private def prettyBlock (c : Cmd) (ks : List String) (rows : Array (List String)) : String := Id.run do
  let fs := c.opt "--ofs" " "
  let rs := c.opt "--ors" "\n"
  let barred := toggle c ["--barred"] ["--no-barred"]
  let right := justifyRight c
  let noHeader := headerless c
  let mut widths := ks.map (fun k => if noHeader then 0 else k.length)
  for line in rows do
    widths := List.zipWith (fun n (x : String) => max n x.length) widths line
  let rule := if barred then
      "+" ++ String.intercalate "+" (widths.map (fun w => rep (w+2) '-')) ++ "+" ++ rs
    else ""
  let mut out := rule
  if !noHeader then
    out := out ++ prettyLine c true widths ks right barred fs ++ rs ++ rule
  for line in rows do
    out := out ++ prettyLine c false widths line right barred fs ++ rs
  return out ++ rule

private def renderPretty (c : Cmd) (rows : Rows) : Result := Id.run do
  let rs := c.opt "--ors" "\n"
  let mut group : Array (List String) := #[]
  let mut head := []
  let mut out := ""
  for row in rows do
    let ks := row.keys
    if !group.isEmpty && head != ks then
      out := out ++ prettyBlock c head group ++ rs
      group := #[]
    head := ks
    if ks.isEmpty then continue
    group := group.push (row.fs.map fun p => if p.2.s.isEmpty && !c.has "--barred" then "-" else p.2.s)
  if !group.isEmpty then out := out ++ prettyBlock c head group
  return {out}

def render (c : Cmd) (rs : Rows) : Result :=
  match c.name with
  | "nidx" | "dkvp" => renderSimple c rs
  | "csv" | "tsv" => renderFixed c rs
  | "pprint" => renderPretty c rs
  | "csvlite" => renderLite c rs
  | "xtab" => renderXtab c rs
  | _ => failMsg ("unsupported output format: " ++ c.name)

end Mill.Table


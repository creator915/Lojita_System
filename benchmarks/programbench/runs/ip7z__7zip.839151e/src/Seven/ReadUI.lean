import Seven.Types
import Std.Data.HashMap.Basic
namespace Seven.ReadUI
open Seven.Types

private abbrev Fields := List (String × String)

private def field? (fs : Fields) (key : String) : Option String :=
  (fs.find? fun p => p.1 == key).map Prod.snd

private def getField (fs : Fields) (key fallback : String) : String :=
  (field? fs key).getD fallback

private def fillFields (fs ordered : Fields) : Fields :=
  ordered.map fun p => (p.1, getField fs p.1 p.2)

private def fieldLines (fs : Fields) : String :=
  String.join (fs.map fun p => p.1 ++ " = " ++ p.2 ++ "\n")

-- Accept either parser convention for switches: "slt" or "-slt".
private def normalized (o : Options) : Options :=
  { o with cmd := o.cmd.toLower, switches := o.switches.map fun s =>
      if s.startsWith "-" then (s.drop 1).toString else s }

private def enabled (o : Options) (key : String) : Bool :=
  match o.val? key with
  | some v => v == "" || v == "+"
  | none => false

private def formatName (ar : Archive) (o : Options) : String :=
  let ext := (o.arc.splitOn ".").getLast?.getD ""
  let s := if ar.format.isEmpty then (o.val? "t").getD ext else ar.format
  match s.toLower with
  | "gz" | "tgz" => "gzip"
  | "bz2" | "tbz2" => "bzip2"
  | f => f

private def pad (c : Char) (width : Nat) (s : String) : String :=
  String.ofList (List.replicate (width - s.length) c) ++ s

private def dec (width n : Nat) := pad '0' width (toString n)

-- Civil date in UTC. Count days from March 1 in a Gregorian 400-year era so
-- February's leap day is at the *end* of the year used in the division.
private def calendar (sec : Nat) : String := Id.run do
  let days := sec / 86400 + 719468
  let d := days % 146097
  let y := (d - d/1460 + d/36524 - d/146096) / 365
  let ordinal := d - (365*y + y/4 - y/100)
  let m := (5*ordinal + 2) / 153
  let day := ordinal - (153*m + 2)/5 + 1
  let month := if m < 10 then m+3 else m-9
  let year := days/146097*400 + y + (if month ≤ 2 then 1 else 0)
  return dec 4 year ++ "-" ++ dec 2 month ++ "-" ++ dec 2 day ++ " " ++
    dec 2 (sec/3600%24) ++ ":" ++ dec 2 (sec/60%60) ++ ":" ++ dec 2 (sec%60)

private def modified (fmt : String) (e : Entry) : String :=
  match field? e.props "Modified" with
  | some s => s
  | none =>
    if e.mtimeNs == 0 && fmt != "tar" then "" else
    let seconds := calendar (e.mtimeNs / 1000000000)
    let ntfs := ((getField e.props "Characteristics" "NTFS").splitOn " ").contains "NTFS"
    if fmt == "7z" || (fmt == "zip" && (ntfs || e.mtimeNs % 1000000000 != 0)) then
      seconds ++ "." ++ dec 7 (e.mtimeNs % 1000000000 / 100)
    else seconds

private def modeBit (m b : Nat) : Bool := (m &&& b) != 0

private def perm3 (m r w x special : Nat) (on off : String) : String :=
  (if modeBit m r then "r" else "-") ++ (if modeBit m w then "w" else "-") ++
  (if modeBit m special then (if modeBit m x then on else off)
   else if modeBit m x then "x" else "-")

private def unixMode (e : Entry) : String :=
  let k := if e.isDir then "d" else
    match e.mode / 4096 % 16 with
    | 1 => "p" | 2 => "c" | 4 => "d" | 6 => "b" | 10 => "l" | 12 => "s" | _ => "-"
  k ++ perm3 e.mode 0o400 0o200 0o100 0o4000 "s" "S" ++
       perm3 e.mode 0o040 0o020 0o010 0o2000 "s" "S" ++
       perm3 e.mode 0o004 0o002 0o001 0o1000 "t" "T"

private def attributes (fmt : String) (e : Entry) : String :=
  let flags := if e.isDir then "D" else if fmt == "7z" then "A" else ""
  let mode := getField e.props "Mode" (if e.mode == 0 then "" else unixMode e)
  getField e.props "Attributes" (if mode.isEmpty then flags else flags ++ " " ++ mode)

private def shortAttr (fmt : String) (e : Entry) : String :=
  let flags := ((attributes fmt e).splitOn " ").headD ""
  let chars := ['D', 'R', 'H', 'S', 'A'].map fun c =>
    if (c == 'D' && e.isDir) || flags.toList.contains c then c else '.'
  getField e.props "Attr" (String.ofList chars)

private def noDirSlash (name : String) (isDir : Bool) : String :=
  if isDir && name.endsWith "/" then (name.take (name.length-1)).toString else name

private def storedName (e : Entry) :=
  noDirSlash (getField e.props "Path" e.name) e.isDir

private def streamStem (arc : String) : String :=
  let b := (arc.splitOn "/").getLast?.getD arc
  let parts := b.splitOn "."
  let ext := parts.getLast?.getD ""
  let stem := String.intercalate "." parts.dropLast
  if ["tgz", "tbz", "tbz2", "txz"].contains ext.toLower then stem ++ ".tar"
  else if stem.isEmpty then b else stem

private def displayName (fmt : String) (e : Entry) (o : Options) : String :=
  let s := storedName e
  if s.isEmpty && (["xz", "bzip2", "gzip"].contains fmt) then
    if e.name.isEmpty then streamStem o.arc else e.name
  else s

private def sizeText (fmt : String) (e : Entry) : String :=
  getField e.props "Size" (if fmt == "bzip2" then "" else toString e.size)

private def packedGuess (ar : Archive) (fmt : String) (e : Entry) : Option Nat :=
  if fmt == "bzip2" then none else
  e.packed <|> (match fmt with
    | "zip" => if e.isDir || e.method.isEmpty || e.method == "Store" then some e.size else none
    | "7z" => if e.isDir || e.size == 0 then some 0 else none
    | "tar" => some ((e.size + 511) / 512 * 512)
    | "xz" | "gzip" => some ar.size
    | _ => none)

private def packedText (ar : Archive) (fmt : String) (e : Entry) : String :=
  getField e.props "Packed Size" (((packedGuess ar fmt e).map toString).getD "")

private def crcLabel (fmt : String) (e : Entry) : String :=
  match field? e.props "CRC" with
  | some s => s
  | none =>
    if e.isDir || (fmt == "7z" && e.size == 0) then "" else
    match e.crc with
    | some n => hexN 8 n
    | none =>
      if (fmt == "zip" || fmt == "gzip") && e.error.isEmpty && e.data.length == e.size then
        hexN 8 (crc32 e.data)
      else ""

-- One pass over the *archive*, not the selection. An item keeps its offset
-- and block number even when the previous items aren't displayed.
private structure Catalog where
  slot : Std.HashMap String Nat := {}
  next : Nat := 0
  packed : Nat := 0
  streamsWithData : Nat := 0
  firstMethod : String := ""
  hasCreated : Bool := false
  hasAccessed : Bool := false
  hasAnti : Bool := false

private def catalog (ar : Archive) (fmt : String) : Catalog :=
  ar.entries.foldl (init := {}) fun c e => Id.run do
    let packed := (packedText ar fmt e).toNat?
    let hasData := !e.isDir && e.size != 0
    let c := { c with packed := c.packed + packed.getD 0,
                      streamsWithData := c.streamsWithData + (if hasData then 1 else 0),
                      firstMethod := if c.firstMethod.isEmpty then getField e.props "Method" e.method else c.firstMethod,
                      hasCreated := c.hasCreated || (field? e.props "Created").isSome,
                      hasAnti := c.hasAnti || e.props.lookup "Anti" == some "+",
                      hasAccessed := c.hasAccessed || (field? e.props "Accessed").isSome }
    if fmt == "zip" then
      let n := ((field? e.props "Offset").bind String.toNat?).getD c.next
      let name := storedName e ++ (if e.isDir then "/" else "")
      return { c with slot := c.slot.insert e.name n, next := n + 30 + name.toUTF8.size + packed.getD 0 }
    if fmt == "7z" && hasData then
      let n := ((field? e.props "Block").bind String.toNat?).getD
        (if packed.isSome then c.next else c.next-1)
      return { c with slot := c.slot.insert e.name n, next := max c.next (n+1) }
    return c

private def archiveFields (ar : Archive) (fmt : String) (c : Catalog) (path : String) : Fields := Id.run do
  let sized := [("Physical Size", toString ar.size)]
  let headers := ("Headers Size", toString (ar.size - c.packed))
  let method := ("Method", c.firstMethod)
  let rest := match fmt with
    | "7z" =>
      sized ++ [headers] ++
      (if (field? ar.props "Method").isSome || !c.firstMethod.isEmpty then [method] else []) ++
      [("Solid", if c.streamsWithData > c.next then "+" else "-"), ("Blocks", toString c.next)]
    | "tar" => sized ++ [headers, ("Code Page", "UTF-8"), ("Characteristics", "GNU ASCII")]
    | "gzip" =>
      let name := (ar.entries.head?.map storedName).getD ""
      [("Headers Size", toString (10 + (if name.isEmpty then 0 else name.toUTF8.size + 1)))]
    | "xz" => sized ++ [method, ("Streams", "1"), ("Blocks", "1")]
    | "bzip2" => []
    | _ => sized
  let ordered := [("Path", path), ("Type", fmt)] ++ rest
  -- Preserve other archive-level properties in the producer's order.
  return fillFields ar.props ordered ++ ar.props.filter (fun p =>
    !p.1.startsWith "_" && !(ordered.any fun q => p.1 == q.1))

private def entryFields (ar : Archive) (fmt : String) (c : Catalog) (e : Entry) : Fields := Id.run do
  let path := ("Path", storedName e)
  let folder := ("Folder", if e.isDir then "+" else "-")
  let sizes := [("Size", sizeText fmt e), ("Packed Size", packedText ar fmt e)]
  let mtime := ("Modified", modified fmt e)
  let ctime := ("Created", "")
  let atime := ("Accessed", "")
  let attr := ("Attributes", attributes fmt e)
  let crypt := ("Encrypted", "-")
  let crc := ("CRC", crcLabel fmt e)
  let compression := if e.method.isEmpty then getField ar.props "Method" c.firstMethod else e.method
  let fields := match fmt with
    | "7z" =>
      let hasData := !e.isDir && e.size != 0
      [path] ++ sizes ++ [mtime] ++ (if c.hasCreated then [ctime] else []) ++
      (if c.hasAccessed then [atime] else []) ++ (if c.hasAnti then [("Anti","-")] else []) ++
        (if ar.props.lookup "_noAttrs" == some "+" then [] else [attr]) ++ [crc, crypt,
        ("Method", if hasData then compression else ""),
        ("Block", if hasData then toString (c.slot[e.name]?.getD 0) else "")]
    | "zip" =>
      let method := getField e.props "Method" (if e.method.isEmpty then "Store" else e.method)
      [path, folder] ++ sizes ++ [mtime, ctime, atime, attr, crypt, ("Comment", ""), crc,
        ("Method", method), ("Characteristics", "NTFS"), ("Host OS", "Unix"),
        ("Version", if !e.isDir && method == "Store" then "10" else "20"),
        ("Volume Index", "0"), ("Offset", toString (c.slot[e.name]?.getD 0))]
    | "tar" =>
      let flavor := getField ar.props "Characteristics" "GNU ASCII"
      [path, folder] ++ sizes ++ [mtime, ctime, atime, ("Mode", unixMode e), ("User", ""), ("Group", ""),
        ("User ID", "0"), ("Group ID", "0"), ("Symbolic Link", ""), ("Hard Link", ""),
        ("Characteristics", (if e.isDir then "5 " else "0 ") ++ flavor),
        ("Comment", ""), ("Device Major", ""), ("Device Minor", "")]
    | "gzip" => [path] ++ sizes ++ [mtime, ("Host OS", "Unix"), crc]
    | "xz" => sizes ++ [("Method", compression)]
    | "cab" => [path,("Size", sizeText fmt e),mtime,attr,("Method",e.method),("Block","0")]
    | "zstd" | "bzip2" => sizes
    | _ => [path, folder] ++ sizes ++ [mtime]
  if fmt == "#" then return [path, ("Size",toString e.size),mtime] ++ e.props
  if fmt == "hash" then return e.props
  if fmt == "split" then return [path,("Size",toString e.size)]
  if fmt == "lzma" || fmt == "lzma86" then return fillFields e.props (sizes ++ [("Method", compression)])
  return fillFields e.props fields


private def columnHead :=
  "   Date      Time    Attr         Size   Compressed  Name\n"

private def rule :=
  "------------------- ----- ------------ ------------  ------------------------\n"

private def columns (date attr size packed name : String) : String :=
  pad ' ' 19 date ++ " " ++ attr ++ " " ++ pad ' ' 12 size ++ " " ++ pad ' ' 12 packed ++ "  " ++ name ++ "\n"

private def table (ar : Archive) (fmt : String) (selected : List Entry) (o : Options) (bare : Bool) : String := Id.run do
  let mut lines : Array String := #[]
  let mut latest := ""
  let mut total := 0
  let mut packedTotal := 0
  let mut nd := 0
  for e in selected do
    let date := ((modified fmt e).take 19).toString
    let size := sizeText fmt e
    let packed := packedText ar fmt e
    lines := lines.push (columns date (shortAttr fmt e) size packed (displayName fmt e o))
    if !bare then
      if latest < date then latest := date
      total := total + size.toNat?.getD 0
      packedTotal := packedTotal + packed.toNat?.getD 0
      if e.isDir then nd := nd + 1
  let body := String.join lines.toList
  if bare then return body
  let counts := toString (selected.length - nd) ++ " files" ++
    (if nd == 0 then "" else ", " ++ toString nd ++ " folders")
  let unknownSize := !selected.isEmpty && selected.any (fun e => (sizeText fmt e).isEmpty)
  let unknownPack := !selected.isEmpty && selected.all (fun e => (packedText ar fmt e).isEmpty)
  return columnHead ++ rule ++ body ++ rule ++ columns latest "     " (if unknownSize then "" else toString total) (if unknownPack then toString ar.size else toString packedTotal) counts

private def technical (ar : Archive) (fmt : String) (c : Catalog) (selected : List Entry) :=
  String.join (selected.map fun e => fieldLines (entryFields ar fmt c e) ++ "\n")

private def level (o : Options) : Nat :=
  match o.val? "bb" with
  | none => 0
  | some s => s.toNat?.getD 1

private def status (fmt : String) (ar : Archive) (selected : List Entry) (o : Options) : String := Id.run do
  let verb := if o.cmd == "t" then "T " else "- "
  let log := if level o == 0 then "" else String.join (selected.map fun e =>
    verb ++ displayName fmt e o ++ (if e.isDir then "/\n" else "\n"))
  let errors := (selected.filter fun e => !e.error.isEmpty).length
  if errors != 0 then
    let n := toString errors
    return log ++ "Sub items Errors: " ++ n ++ "\n\nArchives with Errors: 1\n\nSub items Errors: " ++ n ++ "\n"
  let nd := dirs selected
  let nf := selected.length - nd
  let noneMsg := if selected.isEmpty then "\nNo files to process\n" else ""
  let dirCount := if nd == 0 then "" else "Folders: " ++ toString nd ++ "\n"
  let fileCount := if nf == 1 && nd == 0 then "" else "Files: " ++ toString nf ++ "\n"
  return log ++ noneMsg ++ "Everything is Ok\n\n" ++ dirCount ++ fileCount ++
    "Size:       " ++ toString (totalSize selected) ++ "\nCompressed: " ++ toString ar.size ++ "\n"

private def stdoutLog (o : Options) : Bool :=
  match o.val? "bso" with
  | some "0" => false
  | some "1" | some "2" => true
  | _ => !((o.cmd == "e" || o.cmd == "x") && enabled o "so")

private def unlistableStdin (fmt : String) (o : Options) : Bool :=
  o.cmd == "l" && (o.val? "si").isSome && fmt == "7z"

/-- Human-readable normal output after the title. No banner or file payload
    is part of this string. With `-bso2` the caller routes it to stderr. -/
def render (ar : Archive) (selected : List Entry) (o : Options) : String := Id.run do
  let o := normalized o
  if !stdoutLog o then return ""
  if !(["l", "t", "x", "e"].contains o.cmd) then return ""
  let fmt := formatName ar o
  let bare := enabled o "ba"
  let slt := enabled o "slt"
  let listing := o.cmd == "l"
  let stdin := (o.val? "si").isSome
  if unlistableStdin fmt o then
    return (if bare then "" else "\nListing archive: \n\n") ++ "\nErrors: 1\n"
  if listing && bare && !slt then return table ar fmt selected o true
  let c := catalog ar fmt
  if listing && bare then return technical ar fmt c selected
  let scan := if bare || stdin then "" else
    "Scanning the drive for archives:\n1 file, " ++ humanSize ar.size ++ "\n"
  let path := if stdin then "" else o.arc
  let action := if listing then "Listing" else if o.cmd == "t" then "Testing" else "Extracting"
  let lead := scan ++ "\n" ++ action ++ " archive: " ++ path ++ (if listing then "\n\n" else "\n") ++
    "--\n" ++ fieldLines (archiveFields ar fmt c path) ++ "\n"
  if listing then
    if slt then return lead ++ "----------\n" ++ technical ar fmt c selected
    return lead ++ table ar fmt selected o false
  return lead ++ status fmt ar selected o

/-- Separate diagnostics; these are not normal log text, including when the
    log destination is overridden. No terminal or filesystem effects. -/
def diagnostics (ar : Archive) (selected : List Entry) (o : Options) : String :=
  let o := normalized o
  let fmt := formatName ar o
  if o.val? "bse" == some "0" then ""
  else if unlistableStdin fmt o then
    "\nERROR:  : opening : E_NOTIMPL : Not implemented\n\n\nSystem ERROR:\nE_NOTIMPL : Not implemented\n"
  else if ["t", "e", "x"].contains o.cmd then
    String.join (selected.filterMap fun e =>
      if e.error.isEmpty then none else some ("ERROR: " ++ e.error ++ " : " ++ displayName fmt e o ++ "\n"))
  else ""

def entriesText (ar : Archive) (selected : List Entry) (o : Options) : String :=
  let o := normalized o
  let fmt := formatName ar o
  let bare := enabled o "ba"
  if enabled o "slt" then
    (if bare then "" else "----------\n") ++ technical ar fmt (catalog ar fmt) selected
  else table ar fmt selected o bare

def totalRow (latest : String) (unpacked packed nf nd : Nat) :=
  rule ++ columns latest "     " (toString unpacked) (toString packed)
    (toString nf ++ " files" ++ (if nd == 0 then "" else ", " ++ toString nd ++ " folders"))

end Seven.ReadUI

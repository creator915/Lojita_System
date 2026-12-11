import Std.Data.HashSet.Basic
namespace Scc.Types

structure Config where
  opts : List (String × String) := []
  paths : List String := []
  deriving Inhabited

def Config.get (c : Config) (key : String) (fallback : String := "") : String :=
  ((c.opts.find? (fun p => p.1 == key)).map Prod.snd).getD fallback

def Config.flag (c : Config) (key : String) : Bool := c.get key == "true"

def parseCsvRow (value : String) : Except String (List String) := Id.run do
  if value.isEmpty then return .ok []
  let msg (l pos : Nat) (why : String) := "parse error on line " ++ toString l ++ ", column " ++ toString pos ++ ": " ++ why
  let bad := "extraneous or missing \" in quoted-field"
  let mut s := value.replace "\r\n" "\n"
  if s.endsWith "\r" then s := (s.dropEnd 1).toString
  let mut fields : Array String := #[]
  let mut field := ""
  let mut quoted := false
  let mut afterQuote := false
  let mut started := false
  let mut lineno := 1
  let mut col := 1
  let mut qcol := 0
  for ch in s.toList do
    if afterQuote then
      if ch == '"' then
        afterQuote := false
        quoted := true
        field := field.push '"'
      else if ch == ',' then
        fields := fields.push field
        field := ""
        afterQuote := false
      else if ch == '\n' then return .ok (fields.push field).toList
      else return .error (msg lineno qcol bad)
    else if quoted then
      if ch == '"' then
        quoted := false
        afterQuote := true
        qcol := col
      else field := field.push ch
    else if ch == '\n' then
      if started then return .ok (fields.push field).toList
    else if ch == ',' then
      fields := fields.push field
      field := ""
      started := true
    else if ch == '"' then
      if !field.isEmpty then return .error (msg lineno col "bare \" in non-quoted-field")
      quoted := true
      started := true
    else
      field := field.push ch
      started := true
    if ch == '\n' then
      lineno := lineno+1
      col := 1
    else col := col + ch.utf8Size
  if quoted then
    let pos := if col == 1 then (s.splitOn "\n").dropLast.getLast?.getD "" else ""
    return .error (msg (if col == 1 then lineno-1 else lineno) (if col == 1 then pos.utf8ByteSize + 2 else col) bad)
  if !started then return .error "EOF"
  return .ok (fields.push field).toList

def Config.items (c : Config) (key : String) (fallback : List String := []) : List String :=
  let vals := (c.opts.filter (fun p => p.1 == key)).reverse.map Prod.snd
  if vals.isEmpty then fallback else if key == "not-match" then vals else vals.flatMap fun s => (parseCsvRow s).toOption.getD []

def Config.num (c : Config) (key : String) (fallback : Nat) : Nat :=
  (c.get key).toNat?.getD fallback

def fname (path : String) : String := ((path.splitOn "/").getLast?).getD path

structure RawFile where
  path : String := ""
  symlink : String := ""
  data : List UInt8 := []
  deriving Inhabited

structure Counts where
  bytes : Nat := 0
  lines : Nat := 0
  code : Nat := 0
  comment : Nat := 0
  blank : Nat := 0
  complexity : Nat := 0
  deriving Inhabited, Repr

def Counts.plus (a b : Counts) : Counts :=
  ⟨a.bytes+b.bytes, a.lines+b.lines, a.code+b.code, a.comment+b.comment, a.blank+b.blank,
    a.complexity+b.complexity⟩

structure FileStat extends Counts where
  lang : String := ""
  possible : List String := []
  filename : String := ""
  ext : String := ""
  location : String := ""
  symlocation : String := ""
  binary : Bool := false
  minified : Bool := false
  generated : Bool := false
  uniqueLines : List String := []
  lengths : List Nat := []
  signature : List UInt8 := []
  traceLines : List String := []
  deriving Inhabited, Repr

structure Group extends Counts where
  name : String := ""
  files : List FileStat := []
  uloc : Nat := 0
  deriving Inhabited, Repr

def distinctCount (ls : List String) : Nat := (Std.HashSet.ofList ls).size

def Group.ofFiles (name : String) (files : List FileStat) : Group :=
  { files.foldl (fun (a : Counts) f => a.plus f.toCounts) {} with
    name := name
    files := files
    uloc := distinctCount (files.flatMap (·.uniqueLines)) }

def weight (key : String) (s : Counts) (n : Nat) : Nat :=
  match key.toLower with
  | "line" | "lines" => s.lines
  | "blank" | "blanks" => s.blank
  | "code" => s.code
  | "comment" | "comments" => s.comment
  | "complexity" => s.complexity
  | "byte" | "bytes" => s.bytes
  | "name" | "names" | "lang" | "language" | "languages" => 0
  | _ => n

def groups (cfg : Config) (files : List FileStat) : List Group :=
  let key := cfg.get "sort" "files"
  let gs := (files.map (·.lang)).eraseDups.map fun lang =>
    Group.ofFiles lang (files.filter (fun f => f.lang == lang))
  gs.mergeSort fun a b =>
    let wa := weight key a.toCounts a.files.length
    let wb := weight key b.toCounts b.files.length
    wa > wb || (wa == wb && a.name <= b.name)

end Scc.Types

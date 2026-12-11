import Ztool.Types
namespace Ztool.Listing

open Ztool.Types

private structure Header where
  -- Width of the variable fields following the five-byte prefix.
  fields : Nat
  dictID : Nat
  window : Nat
  content : Option Nat
  hasCheck : Bool

private structure Info where
  frames : Nat := 0
  skips : Nat := 0
  packed : Nat := 0
  unpacked : Option Nat := some 0
  window : Nat := 0
  dictID : Nat := 0
  warnings : String := ""
  checked : Bool := false
  digest : Option Nat := none

private def addSizes (x y : Option Nat) : Option Nat := do
  return (← x) + (← y)

private def incomplete := "Error: reached end of file with incomplete frame \n"
private def missingSum := "Error: could not read checksum \n"
private def missingBlock := "Error while reading block header \n"

private def readHeader (src : Data) (pos : Nat) : Except String Header := do
  if pos + 5 > src.size then throw incomplete
  let fd := getLE src (pos + 4) 1
  if fd &&& 8 != 0 then throw "Error: could not decode frame header \n"
  let single := fd &&& 32 != 0
  let winBytes := if single then 0 else 1
  let dictBytes := match fd % 4 with
    | 3 => 4
    | n => n
  let sizeBytes := match fd / 64 with
    | 0 => if single then 1 else 0
    | 1 => 2
    | 2 => 4
    | _ => 8
  let fields := winBytes + dictBytes + sizeBytes
  if pos + 5 + fields > src.size then throw "Error: could not decode frame header \n"
  let dictPos := pos + 5 + winBytes
  let dictID := getLE src dictPos dictBytes
  let sz := getLE src (dictPos + dictBytes) sizeBytes + (if sizeBytes == 2 then 256 else 0)
  let content := if sizeBytes == 0 then none else some sz
  let window := if single then sz else
    let wd := getLE src (pos + 5) 1
    let base := 1 <<< (10 + wd / 8)
    base + (base / 8) * (wd % 8)
  return { fields, dictID, window, content, hasCheck := fd &&& 4 != 0 }

private def startFrame (s : Info) (h : Header) : Info :=
  let mismatch := s.dictID != 0 && s.dictID != h.dictID
  { s with unpacked := addSizes s.unpacked h.content, window := h.window,
           dictID := if mismatch then 0 else h.dictID, warnings := s.warnings ++ (if mismatch then "WARNING: File contains multiple frames with different dictionary IDs. Showing dictID 0 instead\n" else ""),
           digest := none }

private inductive Phase where
  | frame
  | block (hasCheck : Bool)

private inductive Scan where
  | notZstd (diagnostic : String)
  | truncated (pos : Nat)
  | listing (info : Info) (problem : Option String)

/-- Move only over headers, block lengths, and optional trailers. The decreasing
    measure is unread bytes, not the (possibly very large) declared content size. -/
private def walk (src : Data) (pos : Nat) (phase : Phase) (s : Info) : Scan :=
  if h : pos < src.size then
    let advance := fun (afterFirst : Nat) (ph : Phase) (info : Info) =>
      walk src (pos + 1 + afterFirst) ph info
    match phase with
    | .frame =>
      if pos + 6 > src.size then .notZstd incomplete else
      let magic := getLE src pos 4
      if magic == 0xFD2FB528 then
        match readHeader src pos with
        | .error e => .listing {s with unpacked := none} (some e)
        | .ok hd => advance (4 + hd.fields) (.block hd.hasCheck) (startFrame s hd)
      else if magic &&& 0xFFFFFFF0 == 0x184D2A50 then
        if pos + 8 > src.size then .listing s (some incomplete) else
        let len := getLE src (pos + 4) 4
        if pos + 8 + len > src.size then .truncated (pos + 8 + len)
        else advance (7 + len) .frame {s with skips := s.skips + 1}
      else .notZstd ""
    | .block hasCheck =>
      if pos + 3 > src.size then .listing s (some missingBlock) else
      let hdr := getLE src pos 3
      let kind := (hdr / 2) % 4
      let last := hdr % 2 == 1
      let len := if kind == 1 then 1 else hdr / 8
      let trailer := pos + 3 + len
      if kind == 3 then .listing s (some "Error: unsupported block type \n")
      else if last && hasCheck then
        if trailer + 4 > src.size then .listing {s with checked := true} (some missingSum)
        else advance (2 + len + 4) .frame
          {s with frames := s.frames + 1, checked := true, digest := some (getLE src trailer 4)}
      else if trailer > src.size then .truncated trailer
      else if last then advance (2 + len) .frame {s with frames := s.frames + 1}
      else advance (2 + len) (.block hasCheck) s
  else
    match phase with
    | .block _ => .listing s (some missingBlock)
    | .frame =>
      if s.frames + s.skips == 0 then .notZstd incomplete else .listing s none
termination_by src.size - pos
decreasing_by omega

private def inspect (src : Data) : Scan :=
  walk src 0 .frame { packed := src.size }

private def fill (n : Nat) (c : Char) := String.ofList (List.replicate n c)

private def pad (width : Nat) (s : String) (c : Char := ' ') :=
  fill (width - s.length) c ++ s

/-- Fixed-point rendering, including leading/trailing zeroes and even ties. -/
private def fixed (num den places : Nat) : String := Id.run do
  let d := max 1 den
  let scale := 10 ^ places
  let scaled := num * scale
  let q := scaled / d
  let twice := 2 * (scaled % d)
  let rounded := if twice > d || (twice == d && q % 2 == 1) then q+1 else q
  if places == 0 then return toString rounded
  return toString (rounded / scale) ++ "." ++ pad places (toString (rounded % scale)) '0'

private def pickUnit (n d : Nat) (u : String) : List String → Nat × String
  | [] => (d, u)
  | v :: vs =>
    if d * 1024 ≤ n then pickUnit n (d * 1024) v vs else (d, u)

private def humanSize (n : Nat) : String × String :=
  let (d, u) := pickUnit n 1 "B" ["KiB", "MiB", "GiB", "TiB", "PiB", "EiB"]
  let places := if d == 1 || n ≥ 100*d then 0 else if n ≥ 10*d then 1 else if n == d then 3 else 2
  (fixed n d places, u)

private def sizeCol (width n : Nat) : String :=
  let (v, u) := humanSize n
  pad width v ++ " " ++ pad 3 u

private def sizeDetail (n : Nat) : String :=
  let (v, u) := humanSize n
  v ++ " " ++ u ++ " (" ++ toString n ++ " B)"

private def hex8 (n : Nat) : String :=
  String.ofList ((List.range 8).reverse.map fun j =>
    let x := (n >>> (4*j)) % 16
    Char.ofNat (if x < 10 then 48 + x else 87 + x))

private def checkName (i : Info) := if i.checked then "XXH64" else "None"

private def columns := "Frames  Skips  Compressed  Uncompressed  Ratio  Check  Filename\n"
private def rule := "----------------------------------------------------------------- \n"

private def tableRow (i : Info) (check tail : String) : String :=
  let unpackedAndRatio := match i.unpacked with
    | none => fill 19 ' '
    | some n => sizeCol 8 n ++ "  " ++ pad 5 (fixed n i.packed 3)
  pad 6 (toString (i.frames + i.skips)) ++ "  " ++ pad 5 (toString i.skips) ++ "  " ++
    sizeCol 6 i.packed ++ "  " ++ unpackedAndRatio ++ "  " ++ pad 5 check ++ "  " ++ tail ++ "\n"

private def detail (name : String) (i : Info) : String :=
  let skips := if i.skips == 0 then "" else "# Skippable Frames: " ++ toString i.skips ++ "\n"
  let decomp := match i.unpacked with
    | none => ""
    | some n => "Decompressed Size: " ++ sizeDetail n ++ "\nRatio: " ++ fixed n i.packed 4 ++ "\n"
  let checksum := match i.digest with
    | some x => if i.frames == 1 && i.checked then " " ++ hex8 x else ""
    | none => ""
  name ++ " \n# Zstandard Frames: " ++ toString i.frames ++ "\n" ++ skips ++
    "DictID: " ++ toString i.dictID ++ "\nWindow Size: " ++ sizeDetail i.window ++
    "\nCompressed Size: " ++ sizeDetail i.packed ++ "\n" ++ decomp ++
    "Check: " ++ checkName i ++ checksum ++ "\n\n"

private structure Totals where
  count : Nat := 0
  checked : Nat := 0
  sizes : Info := {}

private def accumulate (t : Totals) (i : Info) : Totals :=
  { count := t.count + 1, checked := t.checked + (if i.checked then 1 else 0),
    sizes := { frames := t.sizes.frames + i.frames, skips := t.sizes.skips + i.skips,
               packed := t.sizes.packed + i.packed, unpacked := addSizes t.sizes.unpacked i.unpacked } }

private def totalRow (t : Totals) : String :=
  let check := if t.checked == t.count then "XXH64" else ""
  rule ++ tableRow t.sizes check (toString t.count ++ " files")

/-- List frame metadata for the supplied file reads. The caller owns option
    parsing, path expansion, and banner output; no payload decoding is needed. -/
def run (o : Options) (files : List (String × Except String Data)) : Message := Id.run do
  let verbose := o.verbosity > 2
  let diagnostic := fun (s : String) => s
  if files.isEmpty || files.any (fun f => f.1 == "-") || o.files.contains "-" then
    let implicitInput := o.files.isEmpty && files.all (fun f => f.1 == "-") && !o.args.contains "-"
    let extra := if implicitInput then "No files given \n" else ""
    return { code := 1, err := diagnostic ("zstd: --list does not support reading from standard input \n" ++ extra) }
  let mut m : Message := { out := if verbose then "" else columns }
  let mut totals : Totals := {}
  for (name, file) in files do
    match file with
    | .error _ =>
      m := { m with code := 1, out := m.out ++ (if verbose then "\n" else ""), err := m.err ++ diagnostic ("Error : " ++ name ++ " is not a file \n") }
    | .ok data =>
      match inspect data with
      | .truncated pos =>
        m := { code := 1, err := m.err ++ "Error: seeked to position " ++ toString pos ++ ", which is beyond file size of " ++ toString data.size ++ "\n \n",
               out := m.out ++ "File \"" ++ name ++ "\" is truncated \n" ++ (if verbose then "\n" else "") }
      | .notZstd msg =>
        m := { code := 1, err := m.err ++ diagnostic msg,
               out := m.out ++ "File \"" ++ name ++ "\" not compressed by zstd \n" ++ (if verbose then "\n" else "") }
      | .listing i problem =>
        let row := if verbose then detail name i else tableRow i (checkName i) name
        m := {m with err := m.err ++ i.warnings, out := m.out ++ row}
        if let some msg := problem then
          m := {m with code := 1, err := m.err ++ diagnostic (msg ++ "Error while parsing \"" ++ name ++ "\" \n")}
        totals := accumulate totals i
  if !verbose && files.length > 1 then
    m := {m with out := m.out ++ totalRow totals}
  return m

end Ztool.Listing

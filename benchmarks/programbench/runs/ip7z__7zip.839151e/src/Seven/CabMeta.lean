import LojitaCtx.Posix.Types
import Seven.Types
namespace Seven.CabMeta
open LojitaCtx.Posix Seven.Types

-- CFHEADER, CFFOLDER and CFFILE are metadata. None of these parsers
-- depends on a codec or needs to visit the contents of a CFDATA record.
structure Folder where
  start : Nat
  count : Nat
  compression : Nat
  deriving Inhabited

structure FileRec where
  size : Nat
  offset : Nat
  folder : Nat
  date : Nat
  time : Nat
  attrs : Nat
  name : String
  deriving Inhabited

structure Volume where
  cabinet : String
  disk : String
  deriving Inhabited

structure Cabinet where
  size : Nat
  id : Nat
  volumeIndex : Nat
  previous : Option Volume
  next : Option Volume
  dataReserve : Nat
  tableEnd : Nat
  folders : Array Folder
  files : Array FileRec

def headersError := "Headers Error"
def shortInput := "Unexpected end of archive"

def byteAt (a : Array UInt8) (i : Nat) : Nat := (a[i]?.getD 0).toNat
def u16 (a : Array UInt8) (p : Nat) : Nat := byteAt a p ||| (byteAt a (p+1) <<< 8)
def u32 (a : Array UInt8) (p : Nat) : Nat := u16 a p ||| (u16 a (p+2) <<< 16)

private def readZ (a : Array UInt8) (p stop : Nat) : Except String (Bytes × Nat) := do
  for i in [p:stop] do
    if byteAt a i == 0 then return ((a.extract p i).toList, i+1)
  throw headersError

private def volumeAt (a : Array UInt8) (present : Bool) (p stop : Nat) :
    Except String (Option Volume × Nat) := do
  if !present then return (none, p)
  let (name, q) ← readZ a p stop
  let (disk, r) ← readZ a q stop
  return (some ⟨str name, str disk⟩, r)

def parse (a : Array UInt8) : Except String Cabinet := do
  if a.size < 4 || u32 a 0 != 0x4643534d then throw "Is not archive"
  if a.size < 36 then throw shortInput
  let size := u32 a 8
  let filePos := u32 a 16
  let nFolders := u16 a 26
  let nFiles := u16 a 28
  let flags := u16 a 30
  if size < 36 || filePos > size || filePos < 36 || u16 a 24 != 0x0103 ||
      u32 a 4 != 0 || u32 a 12 != 0 || u32 a 20 != 0 then throw headersError
  let bound := min a.size size
  if filePos > bound then throw shortInput
  let reserved := flags &&& 4 != 0
  if reserved && filePos < 40 then throw headersError
  let vPos := if reserved then 40 + u16 a 36 else 36
  let folderReserve := if reserved then byteAt a 38 else 0
  let dataReserve := if reserved then byteAt a 39 else 0
  let (prev, p) ← volumeAt a (flags &&& 1 != 0) vPos filePos
  let (next, q) ← volumeAt a (flags &&& 2 != 0) p filePos
  let stride := 8 + folderReserve
  if q + nFolders * stride > filePos then throw headersError
  let mut folders := #[]
  let mut fileEnd := bound
  for i in [0:nFolders] do
    let pos := q + i * stride
    let f : Folder := ⟨u32 a pos, u16 a (pos+4), u16 a (pos+6)⟩
    folders := folders.push f
    if f.count != 0 && f.start ≥ filePos then fileEnd := min fileEnd f.start
  let mut pos := filePos
  let mut files := #[]
  for _ in [0:nFiles] do
    if pos + 17 > fileEnd then throw headersError
    let folder := u16 a (pos+8)
    if folder ≥ nFolders && folder < 0xfffd then throw headersError
    let attrs := u16 a (pos+14)
    let (raw, endPos) ← readZ a (pos+16) fileEnd
    let name ← if attrs &&& 0x80 != 0 then
      match String.fromUTF8? raw.toByteArray with
      | some s => pure s
      | none => throw headersError
    else pure (str raw)
    files := files.push ⟨u32 a pos, u32 a (pos+4), folder, u16 a (pos+10),
      u16 a (pos+12), attrs, name.replace "\\" "/"⟩
    pos := endPos
  return ⟨size, u16 a 32, u16 a 34, prev, next, dataReserve, pos, folders, files⟩

def methodName (c : Nat) : String :=
  match c &&& 15 with
  | 0 => "None"
  | 1 => "MSZip"
  | 2 => "Quantum:" ++ toString ((c >>> 8) &&& 31)
  | 3 => "LZX:" ++ toString ((c >>> 8) &&& 31)
  | k => toString k

def folderIndex (folder count : Nat) : Nat :=
  if folder == 0xfffd || folder == 0xffff then 0
  else if folder == 0xfffe then count - 1
  else folder

private def daysBefore (year : Nat) :=
  let y := year - 1
  y * 365 + y / 4 - y / 100 + y / 400

-- DOS timestamps carry a local wall-clock value, not a timezone. Like the
-- other pure readers we represent that civil date on the UTC time line.
def dosMtime (date time : Nat) : Nat := Id.run do
  let y := 1980 + (date >>> 9)
  let m := (date >>> 5) &&& 15
  let d := date &&& 31
  let h := time >>> 11
  let minute := (time >>> 5) &&& 63
  let sec := (time &&& 31) * 2
  let leap := y % 4 == 0 && (y % 100 != 0 || y % 400 == 0)
  let months := #[31, if leap then 29 else 28, 31,30,31,30,31,31,30,31,30,31]
  if m < 1 || m > 12 || d < 1 || d > months[m-1]?.getD 0 ||
      h ≥ 24 || minute ≥ 60 || sec ≥ 60 then return 0
  let mut days := daysBefore y - daysBefore 1970 + d - 1
  for i in [0:m-1] do days := days + months[i]?.getD 0
  return (((days * 24 + h) * 60 + minute) * 60 + sec) * 1000000000

def attrString (a : Nat) : String :=
  (if a &&& 1 == 0 then "" else "R") ++ (if a &&& 2 == 0 then "" else "H") ++
  (if a &&& 4 == 0 then "" else "S") ++ (if a &&& 16 == 0 then "" else "D") ++
  (if a &&& 32 == 0 then "" else "A")

def fileEntry (c : Cabinet) (f : FileRec) : Entry := Id.run do
  let idx := folderIndex f.folder c.folders.size
  let meth := (c.folders[idx]?.map fun d => methodName d.compression).getD ""
  return {
    name := f.name
    size := f.size
    isDir := f.attrs &&& 16 != 0
    mtimeNs := dosMtime f.date f.time
    method := meth
    props := [("Attributes", attrString f.attrs), ("Block", toString idx)] }

private def volumeProp (key : String) : Option Volume → List (String × String)
  | none => []
  | some v => [(key, v.cabinet)]

def archiveProps (c : Cabinet) : List (String × String) := Id.run do
  let mut methods : List String := []
  for f in c.folders do
    let meth := methodName f.compression
    if !methods.contains meth then methods := meth :: methods
  return [("Method", String.intercalate " " methods.reverse),
    ("Blocks", toString c.folders.size), ("Volumes", "1"),
    ("Volume Index", toString c.volumeIndex), ("ID", toString c.id)] ++
    volumeProp "Previous Volume" c.previous ++ volumeProp "Next Volume" c.next

end Seven.CabMeta

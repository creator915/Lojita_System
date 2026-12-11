import LojitaCtx.Posix.Types
import Seven.Types
import Seven.ZipTime
namespace Seven.ZipMeta
open LojitaCtx.Posix Seven.Types Seven.ZipTime

abbrev Extras := List (Nat × Array UInt8)
abbrev Props := List (String × String)

-- Extra fields and NTFS attribute tags have the same size-prefixed grammar.
def fields (a : Array UInt8) (start : Nat := 0) : Extras := Id.run do
  let mut p := start
  let mut acc := []
  for _ in [:((a.size-start)/4)] do
    if p+4 > a.size then break
    let tag := getLE a p 2
    let n := getLE a (p+2) 2
    if p+4+n > a.size then break
    acc := (tag,a.extract (p+4) (p+4+n)) :: acc
    p := p+4+n
  return acc.reverse

def extra (xs : Extras) (i : Nat) : Array UInt8 := ((xs.lookup i)).getD #[]

structure Times where
  modif : Option Stamp := none
  access : Option Stamp := none
  create : Option Stamp := none
  deriving Inhabited

def mergeTimes (a b : Times) : Times :=
  ⟨a.modif <|> b.modif, a.access <|> b.access, a.create <|> b.create⟩

def ntfsTimes (xs : Extras) : Times := Id.run do
  let sub := extra (fields (extra xs 10) 4) 1
  if sub.size < 24 then return {}
  return ⟨fromFileTime (getLE sub 0 8), fromFileTime (getLE sub 8 8), fromFileTime (getLE sub 16 8)⟩

def unixSeconds (n : Nat) : Stamp :=
  let s := if n < 0x80000000 then firstDay 1970*86400+n else firstDay 1970*86400-(0x100000000-n)
  ⟨s/86400,(s%86400)*1000000000,0⟩

def extTimes (xs : Extras) : Times := Id.run do
  let a := extra xs 0x5455
  let bits := getLE a 0 1
  let mut times : Times := {}
  let mut p := 1
  for j in [:3] do
    if bits &&& (1 <<< j) != 0 then
      if p+4 > a.size then break
      let t := some (unixSeconds (getLE a p 4))
      if j == 0 then times := {times with modif := t}
      else if j == 1 then times := {times with access := t}
      else times := {times with create := t}
      p := p+4
  let old := ((xs.lookup 0x000d) <|> (xs.lookup 0x5855)).getD #[]
  if old.size >= 8 then
    return mergeTimes times ⟨some (unixSeconds (getLE old 4 4)), some (unixSeconds (getLE old 0 4)), none⟩
  return times

def readTimes (central loc : Extras) (dt : Nat) : Times :=
  mergeTimes (mergeTimes (ntfsTimes central) (ntfsTimes loc))
    (mergeTimes (mergeTimes (extTimes central) (extTimes loc)) {modif := dosStamp dt})

def oemHigh : Array Char :=
  ("ÇüéâäàåçêëèïîìÄÅ" ++ "ÉæÆôöòûùÿÖÜ¢£¥₧ƒ" ++
   "áíóúñÑªº¿⌐¬½¼¡«»" ++ "░▒▓│┤╡╢╖╕╣║╗╝╜╛┐" ++
   "└┴┬├─┼╞╟╚╔╩╦╠═╬╧" ++ "╨╤╥╙╘╒╓╫╪┘┌█▄▌▐▀" ++
   "αßΓπΣσµτΦΘΩδ∞φε∩" ++ "≡±≥≤⌠⌡÷≈°∙·√ⁿ²■ ").toList.toArray

def readOEM (a : Array UInt8) : String :=
  String.ofList (a.toList.map (fun (x : UInt8) => if x < 128 then Char.ofNat x.toNat else oemHigh[x.toNat-128]!))

-- The archive comment has no EFS flag, so accept UTF-8 there when valid.
def readText (a : Array UInt8) : String :=
  match String.fromUTF8? ⟨a⟩ with
  | some s => s
  | none => readOEM a

def unicodeText (a : Array UInt8) (xs : Extras) (tag : Nat) (efs : Bool) : String := Id.run do
  if efs then return readText a
  let u := extra xs tag
  if u.size >= 5 && u[0]! == 1 && getLE u 1 4 == crc32 a.toList then
    if let some s := String.fromUTF8? ⟨u.extract 5 u.size⟩ then return s
  return readOEM a

def unixLike (host : Nat) := host == 3 || host == 19

def osName (i : Nat) : String :=
  (#["FAT","Amiga","VMS","Unix","VM/CMS","Atari","HPFS","Macintosh","Z-System","CP/M","NTFS",
     "MVS","VSE","Acorn","VFAT","MVS","BeOS","Tandem","OS/400","OS X"][i]?).getD (toString i)

def methodName : Nat → String
  | 0 => "Store" | 1 => "Shrink" | 2 => "Reduce1" | 3 => "Reduce2" | 4 => "Reduce3" | 5 => "Reduce4"
  | 6 => "Implode" | 8 => "Deflate" | 9 => "Deflate64" | 10 => "PKImplode" | 12 => "BZip2"
  | 14 => "LZMA" | 20 => "ZSTD" | 93 => "ZSTD" | 94 => "MP3" | 95 => "XZ" | 96 => "JPEG"
  | 97 => "WavPack" | 98 => "PPMd" | 99 => "AES" | n => toString n

def methodLabel (meth flags : Nat) : String := Id.run do
  let mut label := methodName meth
  let mut level := (flags >>> 1) &&& 3
  if level == 0 then return label
  if meth == 8 then return label ++ ":" ++ (#["Normal","Maximum","Fast","Fastest"][level]!)
  if meth == 14 && level &&& 1 != 0 then
    label := label ++ ":eos"
    level := level &&& 2
  return if level == 0 then label else label ++ ":v" ++ toString level

def methodText (meth flags : Nat) (xs : Extras) : String := Id.run do
  let aes := extra xs 0x9901
  if meth == 99 && aes.size == 7 && getLE aes 2 2 == 0x4541 then
    let key := getLE aes 4 1
    return "AES-" ++ toString (64*(key+1)) ++ " " ++ methodLabel (getLE aes 5 2) flags
  let enc := if flags &&& 1 == 0 then "" else if flags &&& 64 != 0 then "StrongCrypto " else "ZipCrypto "
  return enc ++ methodLabel meth flags

def bitOn (n bit : Nat) : Bool := n &&& (1 <<< bit) != 0

def modeText (mode : Nat) : String := Id.run do
  let kind := match (mode >>> 12) &&& 15 with
    | 1 => 'p' | 2 => 'c' | 4 => 'd' | 6 => 'b' | 10 => 'l' | 12 => 's' | _ => '-'
  let mut cs := #[kind]
  for j in [:3] do
    let i := 3*(2-j)
    cs := cs.push (if bitOn mode (i+2) then 'r' else '-')
    cs := cs.push (if bitOn mode (i+1) then 'w' else '-')
    let x := bitOn mode i
    cs := cs.push (if bitOn mode (11-j) then
      if j == 2 then (if x then 't' else 'T') else (if x then 's' else 'S')
      else if x then 'x' else '-')
  return String.ofList cs.toList

def attribText (ext host : Nat) (dir : Bool) : String := Id.run do
  let mode := ext >>> 16
  let mut s := if dir then "D" else ""
  if bitOn ext 0 then s := s ++ "R"
  if bitOn ext 1 then s := s ++ "H"
  if bitOn ext 2 then s := s ++ "S"
  if bitOn ext 5 && !unixLike host then s := s ++ "A"
  if unixLike host && mode != 0 then s := s ++ " " ++ modeText mode
  return s

def extraName : Nat → String
  | 1 => "Zip64" | 10 => "NTFS" | 13 => "Unix" | 0x5455 => "UT" | 0x5855 => "UX"
  | 0x7855 => "Ux" | 0x7875 => "ux" | 0x7075 => "up" | 0x6375 => "uc"
  | 0x9901 => "WzAES" | n => hexN 4 n

def characteristics (xs : Extras) (flags : Nat) : String := Id.run do
  let es := xs.map fun x => extraName x.1
  let mut fs := #[]
  for (i,label) in ([(0,"Encrypt"),(3,"Descriptor"),(6,"StrongCrypto"),(11,"UTF8"),(14,"Alt")] : List (Nat × String)) do
    if bitOn flags i then fs := fs.push label
  let sep := if es.isEmpty || fs.isEmpty then [] else [":"]
  return String.intercalate " " (es ++ sep ++ fs.toList)

def prop (e : Entry) (key : String) := (e.props.lookup key).getD ""

-- Preordered rows for consumers implementing l -slt. Format-specific values
-- are also available by key in Entry.props, independent of CLI layout.
def slt (e : Entry) : Props :=
  [("Path", e.name), ("Folder", if e.isDir then "+" else "-"), ("Size", toString e.size),
   ("Packed Size", (e.packed.map toString).getD "")] ++
  (["Modified","Created","Accessed","Attributes","Encrypted","Comment"].map (fun k => (k,prop e k))) ++
  [("CRC",(e.crc.map (hexN 8)).getD ""),("Method",e.method)] ++
  (["Characteristics","Host OS","Version","Volume Index","Offset"].map (fun k => (k,prop e k)))

end Seven.ZipMeta

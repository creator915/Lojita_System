import LojitaCtx.Posix.Types
import Seven.Types
import Seven.ZipCodecs
import Seven.ZipProtection
import Seven.ZipTime
import Seven.ZipMeta
import Seven.ZipDirectory
namespace Seven.ZipRead
open LojitaCtx.Posix Seven.Types Seven.ZipTime Seven.ZipMeta Seven.ZipDirectory Seven.ZipProtection

structure LocalInfo where
  start : Nat
  extras : Extras
  dt : Nat
  aes : Option AesField

def descriptorAt (a : Array UInt8) (p stop : Nat) (c : Central) (w : Nat) : Bool :=
  p+4+2*w <= stop && getLE a p 4 == c.crc && getLE a (p+4) w == c.packed &&
    getLE a (p+4+w) w == c.size

-- Interpret the AES wrapper exactly once. Conflicting local/central policy
-- must not silently select a different cipher, CRC rule, or inner method.
def memberAes (c : Central) (xs : Extras) : Except String (Option AesField) := do
  let tagged := fun (es : Extras) => es.filter fun p => p.1 == 0x9901
  let cen := tagged c.extras
  let loc := tagged xs
  if c.method != 99 then
    if !cen.isEmpty || !loc.isEmpty then throw "Headers Error"
    return none
  if !bitOn c.flags 0 || cen.length != 1 || loc != cen then throw "Headers Error"
  some <$> parseAes (extra cen 0x9901)

def readLocal (a : Array UInt8) (d : Directory) (c : Central) : Except String LocalInfo := do
  if c.disk != 0 then throw "Unsupported multi-volume archive"
  let p := d.base+c.offset
  if p+30 > d.start || !sigAt a p localSig then throw "Headers Error"
  let g := fun k w => getLE a (p+k) w
  if g 8 2 != c.method || ((g 6 2 ^^^ c.flags) &&& 0x206f != 0) then throw "Headers Error"
  let mid := p+30+g 26 2
  let start := mid+g 28 2
  let tail := start+c.packed
  if tail > d.start then throw "Unexpected end of archive"
  let xs := fields (a.extract mid start)
  if bitOn c.flags 3 then
    let wide := g 18 4 == 0xffffffff || g 22 4 == 0xffffffff || (xs.lookup 1).isSome ||
      c.size >= 0xffffffff || c.packed >= 0xffffffff
    let ok := fun i => descriptorAt a i d.start c (if wide then 8 else 4)
    if !ok tail && !(sigAt a tail 0x08074b50 && ok (tail+4)) then throw "Headers Error"
  else
    let z := extra xs 1
    let (size,k) ← expand z 0 (g 22 4) 0xffffffff 8
    let (packed,_) ← expand z k (g 18 4) 0xffffffff 8
    if size != c.size || packed != c.packed || g 14 4 != c.crc then throw "Headers Error"
  return ⟨start,xs,g 10 4,← memberAes c xs⟩

def finishPayload (c : Central) (aes : Option AesField) (packed : Bytes) : Except String Bytes := do
  let method := (aes.map fun a => a.method).getD c.method
  let data ← Seven.ZipCodecs.decompress method packed c.size
  if (aes.map (·.version)).getD 1 == 1 && crc32 data != c.crc then throw "CRC Failed"
  return data

def unpack (a : Array UInt8) (c : Central) (loc : LocalInfo) (o : Options) : Except String Bytes := do
  if bitOn c.flags 6 || bitOn c.flags 5 || bitOn c.flags 13 then throw "Unsupported Method"
  let cipher ← (do
    if !bitOn c.flags 0 then return Cipher.clear
    let some pass := o.val? "-p" | throw "Wrong password"
    match loc.aes with
    | none => return Cipher.legacy pass
    | some aes => return Cipher.aes pass aes.strength : Except String Cipher)
  let body := (a.extract loc.start (loc.start+c.packed)).toList
  let src ← openPayload cipher body (checkByte c.crc loc.dt (bitOn c.flags 3))
  finishPayload c loc.aes src

def readEntry (a : Array UInt8) (d : Directory) (c : Central) (o : Options) : Entry := Id.run do
  let loc := readLocal a d c
  let ts := readTimes c.extras (match loc with | .ok l => l.extras | .error _ => []) c.dt
  let unix := unixLike c.host
  let nm := if unix then c.name else c.name.replace "\\" "/"
  let mode := if unix then c.ext >>> 16 else 0
  let isDir := nm.endsWith "/" || mode &&& 0xf000 == 0x4000 || bitOn c.ext 4
  let name := if nm.endsWith "/" then (nm.dropEnd 1).toString else nm
  -- Listing needs no plaintext. In all other modes payload errors are attached
  -- to this member, allowing valid siblings to remain accessible.
  let content := loc.bind fun l => if o.cmd == "l" then .ok [] else unpack a c l o
  let (data,err) := match content with | .ok xs => (xs,"") | .error msg => ([],memberError (bitOn c.flags 0) msg)
  let props := [("Modified",renderOpt ts.modif),("Created",renderOpt ts.create),("Accessed",renderOpt ts.access),
    ("Attributes",attribText c.ext c.host isDir),("Encrypted",if bitOn c.flags 0 then "+" else "-"),
    ("Comment",c.comment),("Characteristics",characteristics c.extras c.flags),("Host OS",osName c.host),
    ("Version",toString c.needed),("Volume Index",toString c.disk),("Offset",toString c.offset)]
  let ae2 := c.method == 99 && getLE (extra c.extras 0x9901) 0 2 == 2
  return {
    name := name, data := data, size := c.size, isDir := isDir, mtimeNs := (ts.modif.map unixNs).getD 0,
    mode := mode, packed := some c.packed, crc := if (isDir && c.size == 0) || ae2 then none else some c.crc,
    method := methodText c.method c.flags c.extras, props := props, error := err}

def decode (_name : String) (bs : Bytes) (o : Options) : Except String Archive := do
  let a := bs.toArray
  let dir ← readDirectory a
  let mut es := #[]
  let mut first := dir.start-dir.base
  let mut p := dir.start
  for _ in [:dir.count] do
    let (c,next) ← readCentral a p dir.stop
    first := min first c.offset
    es := es.push (readEntry a dir c o)
    p := next
  -- The optional central-directory digital signature follows the entries.
  if p != dir.stop && !(sigAt a p 0x05054b50 && p+6+getLE a (p+4) 2 == dir.stop) then
    throw "Headers Error"
  let mut props : Array (String × String) := #[]
  if dir.base > 0 then props := props.push ("Offset",toString dir.base)
  if first > 0 && !es.isEmpty then props := props.push ("Embedded Stub Size",toString first)
  if dir.archiveEnd < a.size then props := props.push ("Tail Size",toString (a.size-dir.archiveEnd))
  if !dir.comment.isEmpty then props := props.push ("Comment",dir.comment)
  if dir.is64 then props := props.push ("64-bit","+")
  return { format := "zip", size := dir.archiveEnd-dir.base, props := props.toList, entries := es.toList }

end Seven.ZipRead

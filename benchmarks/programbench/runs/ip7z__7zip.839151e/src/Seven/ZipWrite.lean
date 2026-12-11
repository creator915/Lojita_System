import LojitaCtx.Posix.Types
import Seven.Types
import Seven.ZipProtection
import Seven.ZipCodecs
import Seven.ZipTime
import Seven.ZipMeta
import Seven.ZipDirectory
namespace Seven.ZipWrite
open LojitaCtx.Posix Seven.Types Seven.ZipTime Seven.ZipMeta Seven.ZipDirectory Seven.ZipProtection Seven.ZipCodecs

-- Fixed fields are declared in wire order (width in bytes, unsigned value).
def wire (xs : List (Nat × Nat)) : Bytes := xs.flatMap fun (w,n) => le w n

def tlv (tag : Nat) (v : Bytes) : Bytes := wire [(2,tag),(2,v.length)] ++ v

def msTime (t : Option Stamp) : Nat := (t.map fileTime).getD 0

def ntfs (m a c : Option Stamp) : Bytes :=
  tlv 10 (le 4 0 ++ tlv 1 (wire [(8,msTime m),(8,msTime a),(8,msTime c)]))

structure Config where
  level : Nat
  method : Nat
  modified : Bool
  access : Bool
  create : Bool
  ntfsField : Bool
  forceUTF8 : Bool
  forceOEM : Bool
  cipher : Cipher
  stdinName : Option String
  stdout : Bool

def arg (o : Options) (key : String) : Option String :=
  (o.val? key).map fun v => if v.startsWith "=" then (v.drop 1).toString.toLower else v.toLower

def setting (o : Options) (key : String) (d : Bool) : Bool :=
  match arg o key with
  | none => d
  | some s => !(s == "-" || s == "off" || s == "0")

def config (o : Options) : Except String Config := do
  let cipher ← choose o
  let lv := (arg o "-mx").getD "5"
  let some n := (if lv == "" then some 9 else lv.toNat?) | throw "Invalid compression level"
  if n > 9 then throw "Invalid compression level"
  let method := ((arg o "-mm=") <|> (arg o "-m0")).getD (if n == 0 then "store" else "deflate")
  let code ← (match (method.splitOn ":").head?.getD "" with
    | "copy" | "store" | "0" => pure 0
    | "deflate" | "8" => pure 8
    | "deflate64" | "9" => pure 9
    | "bzip2" | "12" => pure 12
    | "lzma" | "14" => pure 14
    | "xz" | "95" => pure 95
    | _ => throw "Unsupported Method" : Except String Nat)
  return ⟨n,code,setting o "-mtm" true,setting o "-mta" true,setting o "-mtc" true,
    true,setting o "-mcu" false,setting o "-mcl" false,
    cipher,o.val? "-si",o.has "-so"⟩

def inOEM (s : String) : Except String Bytes := do
  let mut out := #[]
  for ch in s.toList do
    if ch.toNat < 128 then out := out.push ch.toNat.toUInt8
    else
      let some i := oemHigh.toList.idxOf? ch | throw "Name is not representable in the ZIP OEM character set"
      out := out.push ((128+i).toUInt8)
  return out.toList

def modeFor (e : Entry) : Nat :=
  let m := e.mode &&& 0xffff
  if m == 0 then if e.isDir then 0o40755 else 0o100644
  else if e.isDir then (m &&& 0xfff) ||| 0o40000
  else if m &&& 0xf000 == 0 then m ||| 0o100000 else m

-- Compression precedes protection. Keep decisions needed for the local
-- record, central record and optional descriptor in a single plan.
structure Plan where
  name : Bytes
  comment : Bytes
  times : Bytes
  cipher : Cipher
  payload : Packed
  size : Nat
  crc : Nat
  dt : Nat
  utf : Bool
  fromStdin : Bool
  descriptor : Bool
  dir : Bool
  externalAttr : Nat

def prepare (e : Entry) (cfg : Config) : Except String Plan := do
  if !e.error.isEmpty then throw e.error
  if (e.isDir && !e.data.isEmpty) || (e.size != 0 && e.size != e.data.length) then throw "Data Error"
  -- Existing entries in an update have offsets. Only a new stdin item uses
  -- the -si suffix as its name and gets the pipe attributes.
  let fromStdin := cfg.stdinName.isSome && !e.isDir && (e.props.lookup "Offset").isNone
  let nm := if fromStdin then cfg.stdinName.getD "" else
    if e.isDir && !e.name.endsWith "/" then e.name ++ "/" else e.name
  let com := prop e "Comment"
  let name ← if cfg.forceOEM then inOEM nm else pure (b nm)
  let comment ← if cfg.forceOEM then inOEM com else pure (b com)
  if (!fromStdin && name.isEmpty) || name.contains 0 then throw "Invalid ZIP entry name"
  if name.length > 65535 || comment.length > 65535 then throw "ZIP field is too long"
  let utf := !cfg.forceOEM && (cfg.forceUTF8 || name.any (· >= 128) || comment.any (· >= 128))
  let cipher := if e.isDir then Cipher.clear else cfg.cipher
  let descriptor := !e.isDir && (cfg.stdout || (fromStdin && cipher.legacyHeader))
  let packed ← compress e.data (if e.isDir then 0 else cfg.method) cfg.level (fromStdin || cfg.stdout)
  -- AE-2 uses its authentication footer instead of an unencrypted CRC.
  let crc := if cipher.aesStrength.isSome then 0 else crc32 e.data
  let mt := if cfg.modified then some (fromUnix e.mtimeNs) else none
  let atime := if cfg.access then parse (prop e "Accessed") else none
  let ct := if cfg.create then parse (prop e "Created") else none
  let times := if cfg.ntfsField && (mt.isSome || atime.isSome || ct.isSome) then ntfs mt atime ct else []
  let dt := if cfg.modified then dosTime (e.mtimeNs/100*100) else 0
  let mode := modeFor e
  let ext := if fromStdin then 0x11808020 else
    (mode <<< 16) ||| 0x8000 ||| (if e.isDir then 16 else 32) ||| (if mode &&& 0o222 == 0 then 1 else 0)
  return ⟨name,comment,times,cipher,packed,e.data.length,crc,dt,utf,fromStdin,descriptor,e.isDir,ext⟩

structure Member where
  header : Bytes
  body : Bytes
  descriptor : Bytes
  central : Bytes

-- The packed size covers the complete encryption envelope, not the
-- descriptor. Forced local ZIP64 does not promote the central record/EOCD.
def frame (p : Plan) (offset : Nat) (body : Bytes) : Member := Id.run do
  let size := p.size
  let csize := body.length
  let bigSize := size >= 0xffffffff
  let bigComp := csize >= 0xffffffff
  let bigOffset := offset >= 0xffffffff
  let bigLocal := p.fromStdin || bigSize || bigComp
  let bigCentral := bigSize || bigComp || bigOffset
  let k := p.cipher.aesStrength
  let aes := (k.map fun n => aesExtra n p.payload.method).getD []
  let method := if k.isSome then 99 else p.payload.method
  let flags := p.payload.methodFlags ||| (if p.utf then 0x800 else 0) ||| (if p.descriptor then 8 else 0) |||
    (if p.cipher.encrypted then 1 else 0)
  let version := max (versionNeeded p.payload.method p.dir) (if k.isSome then 51 else if p.cipher.encrypted then 20 else 0)
  let common := fun (big : Bool) => wire [(2,max version (if big then 45 else 0)),(2,flags),(2,method),(4,p.dt)]
  let ln := if p.descriptor then 0 else size
  let lc := if p.descriptor then 0 else csize
  let xloc := (if bigLocal then tlv 1 (wire [(8,ln),(8,lc)]) else []) ++ aes
  let zl := (if bigSize then le 8 size else []) ++ (if bigComp then le 8 csize else []) ++
    (if bigOffset then le 8 offset else [])
  let xcd := (if bigCentral then tlv 1 zl else []) ++ p.times ++ aes
  let hdr := le 4 localSig ++ common bigLocal ++ wire [
    (4,if p.descriptor then 0 else p.crc),(4,if bigLocal then 0xffffffff else lc),
    (4,if bigLocal then 0xffffffff else ln),(2,p.name.length),(2,xloc.length)] ++ p.name ++ xloc
  let dw := if bigLocal then 8 else 4
  let descriptor := if p.descriptor then wire [(4,0x08074b50),(4,p.crc),(dw,csize),(dw,size)] else []
  let cen := wire [(4,centralSig),(2,0x033f)] ++ common bigCentral ++ wire [
    (4,p.crc),(4,min csize 0xffffffff),(4,min size 0xffffffff),(2,p.name.length),(2,xcd.length),
    (2,p.comment.length),(2,0),(2,0),(4,p.externalAttr),(4,min offset 0xffffffff)] ++ p.name ++ xcd ++ p.comment
  return ⟨hdr,body,descriptor,cen⟩

def pack (e : Entry) (offset : Nat) (cfg : Config) (random : Bytes := []) : Except String Member := do
  let p ← prepare e cfg
  let body ← encryptPayload p.cipher random p.payload.data (checkByte p.crc p.dt p.descriptor)
  return frame p offset body

private def assemble (es : List Entry) (o : Options) (cfg : Config) (random : Bytes) : Except String Bytes := do
  let mut bodies : Array UInt8 := #[]
  let mut central : Array UInt8 := #[]
  let mut entropy := random
  let ordered := if o.cmd == "a" && es.all (fun e => (e.props.lookup "Offset").isNone) then
    es.mergeSort (fun a b => a.name <= b.name) else es
  for e in ordered do
    let m ← pack e bodies.size cfg (entropy.take 32)
    entropy := entropy.drop 32
    bodies := bodies ++ m.header.toArray ++ m.body.toArray ++ m.descriptor.toArray
    central := central ++ m.central.toArray
  let pos := bodies.size
  let len := central.size
  let n := es.length
  let mut a := bodies ++ central
  if pos >= 0xffffffff || len >= 0xffffffff || n >= 0xffff then
    let where64 := a.size
    a := a ++ (wire [(4,z64Sig),(8,44),(2,45),(2,45),(4,0),(4,0),(8,n),(8,n),(8,len),(8,pos),
                     (4,locatorSig),(4,0),(8,where64),(4,1)]).toArray
  a := a ++ (wire [(4,endSig),(2,0),(2,0),(2,min n 0xffff),(2,min n 0xffff),
                   (4,min len 0xffffffff),(4,min pos 0xffffffff),(2,0)]).toArray
  return a.toList

-- Fixed, disjoint 32-byte slots in archive order, including directory slots.
-- Reject a short final slot before any member is compressed or encrypted.
def encodeSecure (es : List Entry) (o : Options) (random : Bytes) : Except String Bytes := do
  let cfg ← config o
  if random.length < 32*es.length then throw entropyError
  assemble es o cfg random

def encode (es : List Entry) (o : Options) : Except String Bytes := do
  let cfg ← config o
  if cfg.cipher.encrypted then throw entropyError
  assemble es o cfg []

end Seven.ZipWrite

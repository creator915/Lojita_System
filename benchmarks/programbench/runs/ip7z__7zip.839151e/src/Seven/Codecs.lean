import LojitaCtx.Posix.Types
import Seven.Types
import Seven.Cli
import Seven.Signature
import Seven.Xz
import Seven.Match
import Seven.ArcBase
import Seven.Digests
import Seven.Stream
import Seven.Lz
import Seven.SevenZ
import Seven.Flate
import Seven.Deflate
import Seven.Cab
import Seven.ZstdArchive
import Seven.Bzip
import Seven.Tar
import Seven.Zip
namespace Seven.Codecs
open LojitaCtx.Posix Seven.Types Seven.Match Seven.Cli

def detect (name : String) (bs : Bytes) : String :=
  if bs.take 6 == [55,122,188,175,39,28] then "7z"
  else if bs.take 2 == [80,75] then "zip"
  else if bs.take 3 == [31,139,8] then "gzip"
  else if bs.take 6 == Seven.Stream.xzSig then "xz"
  else if bs.take 3 == b "BZh" then "bzip2"
  else if bs.take 4 == b "MSCF" then "cab"
  else if bs.take 4 == [40,181,47,253] || getLE (bs.take 4).toArray 0 4 >>> 4 == 0x184d2a5 then "zstd"
  else if (bs.drop 257).take 5 == b "ustar" then "tar"
  else byExt (ext name)

def bzipDecode (name : String) (bs : Bytes) (o : Options) : Except String Archive := do
  if bs.take 3 != b "BZh" || (bs[3]?.getD 0) < 49 || (bs[3]?.getD 0) > 57 then throw "Is not archive"
  let res := if o.cmd == "l" then .ok [] else Seven.Bzip.decodeData bs
  let data := res.toOption.getD []
  return {format:="bzip2", size:=bs.length,entries:=[{name:=Seven.Stream.defaultName name,data,size:=data.length,props:=[("Size",""),("Packed Size","")],error:=if res.isOk then "" else "Data Error"}]}

def decodeFmt (fmt name : String) (bs : Bytes) (o : Options) : Except String Archive :=
  match fmt with
  | "7z" => Seven.SevenZ.decode name bs o
  | "zip" => Seven.Zip.decode name bs o
  | "tar" => Seven.Tar.decode name bs o
  | "xz" => Seven.Xz.decode name bs o
  | "gzip" => Seven.Stream.gzipDecode name bs o
  | "bzip2" => bzipDecode name bs o
  | "lzma86" => Seven.Stream.lzmaDecode name bs o true
  | "lzma" => Seven.Stream.lzmaDecode name bs o
  | "zstd" => Seven.ZstdArchive.decode name bs o
  | "cab" => Seven.Cab.decode name bs o
  | "hash" => Seven.Digests.manifestDecode name bs
  | _ => .error "Is not archive"
def unpack (name : String) (bs : Bytes) (o : Options) : Except String Archive := do
  let t := forced o
  if t == "#" && !(Seven.Signature.tags o).contains "a" then return ← Seven.Signature.parsePieces decodeFmt name bs o
  let explicit := t != "" && t != "*" && t != "#"
  let fmt := if explicit then t else detect name bs
  let r := if !explicit && Seven.Signature.excluded o fmt then .error "Is not archive" else decodeFmt fmt name bs o
  match r with
  | .ok ar =>
    let ar := Seven.Signature.extra ar 0 bs.length
    if (((ar.props.lookup "Offset").bind String.toNat?).getD 0) > Seven.Signature.searchLimit o then throw "Is not archive"
    return ar
  | .error msg =>
    if msg.contains "password" || msg.contains "Password" || (o.val? "-si").isSome then throw msg
    match Seven.Signature.find decodeFmt name bs (if explicit then fmt else "") o with
    | .ok ar => return ar
    | .error err => throw (if err == "Is not archive" then msg else err)

def recordLinks (es : List Entry) : List Entry := Id.run do
  let mut known : List ((String × String) × String) := []
  let mut entries := #[]
  for e in es do
    let key := ((e.props.lookup "_dev").getD "",(e.props.lookup "_ino").getD "")
    if ((e.props.lookup "_nlink").bind String.toNat?).getD 0 > 1 && e.mode/4096 == 8 && !key.2.isEmpty then
      if let some path := known.lookup key then
        entries := entries.push {e with props:=("Hard Link",path)::e.props}
      else
        known := (key,e.name)::known
        entries := entries.push e
    else entries := entries.push e
  return entries.toList

def pack (fmt : String) (es : List Entry) (o : Options) (random : Bytes) : Except String Bytes := do
  match fmt with
  | "7z" => (Seven.SevenZ.encodeSecure es o random).mapError (fun m => if m == "Unsupported Method" then invalidArg else m)
  | "zip" => (if (o.val? "-p").isSome then Seven.Zip.encodeSecure es o random else Seven.Zip.encode es o).mapError (fun _ => notImpl)
  | "tar" => (Seven.Tar.encode (if o.has "-snh" then recordLinks es else es) o).mapError (fun _ => invalidArg)
  | "hash" => Seven.Digests.manifestEncode es o
  | "gzip" | "xz" | "bzip2" =>
    let [e] := es | throw invalidArg
    if e.isDir then throw invalidArg
    if fmt == "gzip" then return Seven.Stream.gzipEncode (fun x l => Seven.Deflate.compress x l) e o
    if fmt == "xz" then return Seven.Xz.encode e o
    let level := ((o.val? "-mx").bind String.toNat?).getD 5
    let block := if level < 3 then 1 else if level < 5 then 5 else 9
    return Seven.Bzip.encodeLevel block e.data
  | _ => throw notImpl

def codecs : Seven.ArcBase.Codecs := ⟨pack,unpack⟩

end Seven.Codecs

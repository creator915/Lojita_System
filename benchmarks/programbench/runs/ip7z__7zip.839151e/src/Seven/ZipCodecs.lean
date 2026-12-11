import LojitaCtx.Posix.Types
import Seven.Types
import Seven.Deflate
import Seven.LZ
import Seven.Inflate
import Seven.Bzip
import Seven.Lz
import Seven.Stream
import Seven.Xz
import Seven.Zstd
namespace Seven.ZipCodecs
open LojitaCtx.Posix Seven.Types

structure Packed where
  method : Nat
  data : Bytes
  methodFlags : Nat := 0

-- A sequential stream cannot be rewound to retry with ZIP Store. At the
-- ordinary one-pass levels compare a dynamic DEFLATE block to stored blocks;
-- at the multipass levels fixed Huffman blocks are also candidates.
def streamDeflate (data : Bytes) (level : Nat) (wide : Bool) : Bytes := Id.run do
  if level >= 7 then return Seven.Deflate.compress data level wide
  let a := data.toArray
  if level != 0 then
    let ts := Seven.LZ.tokenize a level
    let ts := if wide then ts.map Seven.Deflate.wideToken else ts
    if let some p := Seven.Deflate.dynamic ts then
      if p.bits < 8*(a.size + 5*(max 1 ((a.size+65534)/65535))) then
        return (Seven.Deflate.emitPlan ts p).toList
  return (Seven.Deflate.stored a).toList

def compress (data : Bytes) (method level : Nat) (stream : Bool) : Except String Packed := do
  if method == 0 then return ⟨0,data,0⟩
  let z ← (do
    if method == 8 || method == 9 then
      if stream then return streamDeflate data level (method == 9)
      return Seven.Deflate.compress data level (method == 9)
    if method == 12 then
      let cs := Seven.Bzip.encodeData data
      if cs.take 3 != b "BZh" then throw "Unsupported Method"
      return cs
    if method == 14 then
      let p := ((List.range 41).find? fun k => Seven.Stream.dictSize k >= data.length).getD 40
      return [26,0,5,0,93] ++ le 4 (Seven.Stream.dictSize p) ++ Seven.Lz.encode data false
    if method == 95 then return Seven.Stream.xzEncode {data, size:=data.length} {}
    throw "Unsupported Method" : Except String Bytes)
  if !stream && z.length >= data.length then return ⟨0,data,if method == 14 then 2 else 0⟩
  return ⟨method,z,if method == 14 then 2 else 0⟩

def decompress (method : Nat) (src : Bytes) (size : Nat) : Except String Bytes := do
  let bs ← (do
    if method == 0 then return src
    if method == 8 || method == 9 then
      match Seven.Inflate.runArray src.toArray (some size) (method == 9) with
      | .ok (out,k) => if k == src.length then return out else throw "Data Error"
      | .error _ => throw "Data Error"
    if method == 14 then
      if src.length < 9 || src[2]? != some 5 || src[3]? != some 0 then throw "Unsupported Method"
      return ← (Seven.Lz.decode (src.drop 9) ((src.drop 4).take 5) size false).mapError (fun _ => "Data Error")
    if method == 95 then
      let a ← Seven.Xz.decode "data.xz" src {cmd:="t"}
      let e := a.entries.head!
      if e.error != "" then throw e.error
      return e.data
    if method == 93 || method == 20 then
      let a ← Seven.Zstd.unpack src.toArray (min size (2^28))
      return a.data.toList
    if method == 12 then
      match Seven.Bzip.decodeData src with
      | .ok out => return out
      | .error "Unsupported Method" => throw "Unsupported Method"
      | .error _ => throw "Data Error"
    throw "Unsupported Method" : Except String Bytes)
  if bs.length != size then throw "Data Error"
  return bs

def versionNeeded (method : Nat) (dir : Bool) : Nat :=
  if dir then 20 else match method with
    | 0 => 10 | 9 => 21 | 12 => 46 | 14 | 95 => 63 | _ => 20

end Seven.ZipCodecs

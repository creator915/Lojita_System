import Caesium.Types
import Caesium.Cli
import Caesium.Gif
import Caesium.Jpeg
import Caesium.Photo
import Caesium.Webp
import Caesium.PngRead
import Caesium.PngWrite
import Caesium.Resize
import Caesium.Runner
namespace Caesium.Main
open Caesium.Types

def decode (o : Options) (kind : String) (src : ByteArray) : DecodeResult := do
  match kind with
  | "png" => Caesium.PngRead.decode o src
  | "jpeg" =>
    match Caesium.Photo.decode src with
    | .ok im => return im
    | .error _ =>
      if o.format != "original" then
        throw "Format error decoding Jpeg: I/O errors Generic I/O error: Cannot satisfy read\n [10403]"
      let marker := read8 src 3
      let err := if marker == 219 then "11" else if marker < 192 && marker > 1 then "68" else "51"
      throw ("Internal JPEG error: " ++ err ++ " [20104]")
  | "gif" =>
    match Caesium.Gif.decodeGif src with
    | .ok im => return im
    | .error msg =>
      if o.format == "original" then throw "Found no usable frames to encode [20409] [20411]"
      if u16le src 6 * u16le src 8 > 134217728 then throw "Memory limit exceeded [10403]"
      throw msg
  | "webp" =>
    match Caesium.Webp.decode src with
    | .ok im => return im
    | .error _ => throw (if o.format == "original" then "null_decoder [20304]" else "failed to fill whole buffer [10403]")
  | _ => throw "Unsupported format"

def encode (o : Options) (kind dest : String) (src : ByteArray) (im : Image) : EncodeResult :=
  match dest with
  | "png" => Caesium.PngWrite.encode o im (if kind == "png" then src else ByteArray.empty)
  | "webp" => Caesium.Webp.encode o im
  | "jpeg" => if kind == "jpeg" then Caesium.Jpeg.compress o src im else Caesium.Jpeg.encode o im
  | "gif" => Caesium.Gif.encodeGif o im
  | "tiff" => Caesium.Gif.encodeTiff o im
  | _ => .error "Unsupported format"

def fit (o : Options) (kind dest : String) (src : ByteArray) (im : Image) (limit : Nat) :
    EncodeResult := do
  let run := fun q => encode {o with quality := q} kind dest src im
  let high ← run 100
  if high.size <= limit || dest == "gif" || dest == "tiff" then return high
  let mut lo := 1
  let mut hi := 99
  let mut best := ByteArray.empty
  for _ in [:7] do
    if lo > hi then break
    let q := (lo+hi)/2
    let data ← run q
    if data.size <= limit then
      best := data
      lo := q+1
    else
      hi := q-1
    if q == 1 && best.size == 0 then return data
  if best.size == 0 then return ← run 1
  return best

def compress (o : Options) (kind : String) (src : ByteArray) : EncodeResult := do
  if kind == o.format then throw "Cannot convert to the same format [10407]"
  let dest := if o.format == "original" then kind else o.format
  if kind == "gif" && dest == "gif" then
    let anim := Caesium.Gif.isAnimated src
    if anim then
      if let .ok data := Caesium.Gif.compressGif o src then return data
  let decoded ← decode o kind src
  let im ← if dest == "gif" then pure decoded else Caesium.Resize.resize o decoded
  match o.maxSize with
  | some limit => fit o kind dest src im limit
  | none => encode o kind dest src im

def app := Caesium.Runner.command Caesium.Cli.parse compress
end Caesium.Main

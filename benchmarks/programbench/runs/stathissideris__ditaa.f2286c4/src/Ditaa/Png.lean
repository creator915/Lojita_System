import LojitaCtx.Posix.Types
import Ditaa.Types
import Ditaa.Raster
import Ditaa.Deflate
namespace Ditaa.Png
open Ditaa.Types LojitaCtx.Posix

def word (a : Array UInt8) (n : Nat) :=
  #[24,16,8,0].foldl (fun buf s => buf.push (UInt8.ofNat (n >>> s))) a

def crcTable : Array Nat := (Array.range 256).map fun x =>
  (Array.range 8).foldl (fun c _ => (c >>> 1) ^^^ (if c%2 == 1 then 0xedb88320 else 0)) x

def update (c : Nat) (b : UInt8) : Nat := (c >>> 8) ^^^ crcTable[(c ^^^ b.toNat) % 256]?.getD 0

def chunk (out : Array UInt8) (name : String) (payload : Array UInt8) : Array UInt8 :=
  let name := name.toUTF8.data
  let crc := payload.foldl update (name.foldl update 0xffffffff)
  word (word out payload.size ++ name ++ payload) (crc ^^^ 0xffffffff)

def encode (w h : Nat) (alpha : Bool) (pixels : Raster.Bitmap) : Array UInt8 := Id.run do
  let header := word (word #[] w) h ++ #[8,if alpha then 6 else 2,0,0,0]
  let mut out := chunk #[137,80,78,71,13,10,26,10] "IHDR" header
  let mut scan : Array UInt8 := Array.emptyWithCapacity (h*(1+w*4))
  for c in pixels, i in [:pixels.size] do
    if i%w == 0 then scan := scan.push 0
    scan := ((scan.push c.r.toUInt8).push c.g.toUInt8).push c.b.toUInt8
    if alpha then scan := scan.push c.a.toUInt8
  let data := Deflate.compress scan
  for i in [0:data.size:32768] do
    out := chunk out "IDAT" (data.extract i (i+32768))
  return chunk out "IEND" #[]

def render (cfg : Config) (d : Drawing) : Bytes :=
  (encode (d.grid.cw*d.grid.width) (d.grid.ch*d.grid.height) (cfg.alpha < 255) (Raster.render cfg d)).toList

end Ditaa.Png

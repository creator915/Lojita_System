import Pix.Types
import Pix.Inflate
namespace Pix.Png
open Pix.Types

private def bad (why : String) := "png: invalid format: " ++ why
private def unsupported (why : String) := "png: unsupported feature: " ++ why
private def order := bad "chunk out of order"
private def eof := "unexpected EOF"

structure Header where
  w : Nat
  h : Nat
  depth : Nat
  kind : Nat
  bits : Nat
  interlace : Bool
  palette : ByteArray := ByteArray.empty
  alpha : ByteArray := ByteArray.empty

private def header (bs : ByteArray) : Except String Header := do
  if bs.size < 16 then throw eof
  if be32 bs 12 != 0x49484452 then throw order
  if be32 bs 8 != 13 then throw (bad "bad IHDR length")
  if bs.size < 29 then throw eof
  let w := be32 bs 16
  let h := be32 bs 20
  let depth := byte bs 24
  let kind := byte bs 25
  if byte bs 26 != 0 then throw (unsupported "compression method")
  if byte bs 27 != 0 then throw (unsupported "filter method")
  if byte bs 28 > 1 then throw (bad "invalid interlace method")
  if w == 0 || h == 0 || w > 2147483647 || h > 2147483647 then
    throw (bad "non-positive dimension")
  if !validSize w h then throw (unsupported "dimension overflow")
  let count := (#[1,0,3,1,2,0,4][kind]?).getD 0
  if count == 0 || !([1,2,4,8,16].contains depth) ||
      (depth < 8 && kind != 0 && kind != 3) || (depth == 16 && kind == 3) then
    throw (unsupported ("bit depth " ++ toString depth ++ ", color type " ++ toString kind))
  if bs.size < 33 then throw eof
  if Inflate.crc bs 12 29 != be32 bs 29 then throw (bad "invalid checksum")
  return { w, h, depth, kind, bits := depth * count, interlace := byte bs 28 == 1 }

-- The palette and transparency chunks are kept in source precision until
-- matching the transparency key. This matters for sub-byte and 16-bit data.
private def unpack (hd : Header) (row : ByteArray) (x : Nat) : Pixel :=
  let d := hd.depth
  let i := x * hd.bits / 8
  let stride := if d == 16 then 2 else 1
  let key (p t : Nat) := (if d == 16 then be16 row p else byte row p) == be16 hd.alpha t
  match hd.kind with
  | 2 | 6 =>
    let a := if hd.kind == 6 then byte row (i+3*stride)
      else if hd.alpha.size == 6 && key i 0 && key (i+stride) 2 && key (i+2*stride) 4 then 0
      else 255
    rgb (byte row i) (byte row (i+stride)) (byte row (i+2*stride)) a
  | 4 => rgb (byte row i) (byte row i) (byte row i) (byte row (i+stride))
  | _ =>
    let raw := if d == 16 then be16 row i
               else (byte row i >>> (8 - x*d%8 - d)) &&& ((1 <<< d) - 1)
    if hd.kind == 3 then
      rgb (byte hd.palette (3*raw)) (byte hd.palette (3*raw+1)) (byte hd.palette (3*raw+2))
        (if raw < hd.alpha.size then byte hd.alpha raw else 255)
    else
      let g := if d == 16 then raw / 256 else raw * 255 / ((1 <<< d) - 1)
      rgb g g g (if hd.alpha.size == 2 && raw == be16 hd.alpha 0 then 0 else 255)

private def distance (a b : Nat) := a-b + (b-a)
private def paeth (a b c : Nat) : Nat :=
  let da := distance b c
  let db := distance a c
  let dc := distance (a+b) (2*c)
  if da ≤ db && da ≤ dc then a else if db ≤ dc then b else c

private def scanline (raw above : ByteArray) (pos len stride : Nat) : Except String ByteArray := do
  let kind := byte raw pos
  if kind > 4 then throw (bad "bad filter type")
  if kind == 0 then return raw.extract (pos+1) (pos+1+len)
  let mut row := ByteArray.emptyWithCapacity len
  for i in [:len] do
    let a := if i < stride then 0 else byte row (i-stride)
    let b := byte above i
    let c := if i < stride then 0 else byte above (i-stride)
    let predictor := match kind with
      | 1 => a
      | 2 => b
      | 3 => (a+b)/2
      | _ => paeth a b c
    row := row.push (byte raw (pos+1+i) + predictor).toUInt8
  return row

private structure Pass where
  x0 : Nat
  y0 : Nat
  dx : Nat
  dy : Nat

private def adam7 : List Pass :=
  [⟨0,0,8,8⟩, ⟨4,0,8,8⟩, ⟨0,4,4,8⟩, ⟨2,0,4,4⟩, ⟨0,2,2,4⟩, ⟨1,0,2,2⟩, ⟨0,1,1,2⟩]

private def dims (hd : Header) (p : Pass) : Nat × Nat × Nat :=
  let w := (hd.w - p.x0 + p.dx - 1) / p.dx
  let h := (hd.h - p.y0 + p.dy - 1) / p.dy
  (w, if w == 0 then 0 else h, (w*hd.bits+7)/8)

private def pixels (hd : Header) (stream : ByteArray) : Except String Raster := do
  let passes := if hd.interlace then adam7 else [⟨0,0,1,1⟩]
  let n := passes.foldl (fun n p =>
    let (_,h,len) := dims hd p
    n + h*(len+1)) 0
  let raw ← match Inflate.decode stream n with
    | .ok data => pure data
    | .error e =>
      if e == "zlib: output exceeds limit" then throw (bad "too much pixel data")
      if e == "zlib: invalid checksum" then throw (bad e)
      if e == "EOF" then throw eof
      throw e
  if raw.size != n then throw (bad "not enough pixel data")
  let mut pos := 0
  let mut data := Array.replicate (hd.w * hd.h) (rgb 0 0 0)
  for p in passes do
    let (w,h,len) := dims hd p
    let mut row := ByteArray.empty
    for y in [:h] do
      row ← scanline raw row pos len ((hd.bits+7)/8)
      pos := pos + len + 1
      let start := (p.y0 + y*p.dy) * hd.w + p.x0
      for x in [:w] do
        data := data.setIfInBounds (start+x*p.dx) (unpack hd row x)
  return ⟨hd.w,hd.h,data⟩

def decode (bs : ByteArray) : Except String Raster := do
  let mut hd ← header bs
  let mut idat := ByteArray.empty
  let mut haveData := false
  let mut pos := 33
  let mut issue := ""
  for _ in [:bs.size / 12] do
    if pos + 8 > bs.size then throw eof
    let len := be32 bs pos
    let tag := be32 bs (pos+4)
    let i := pos + 8
    let stop := i + len
    if len > 2147483647 then throw (bad "chunk length too large")
    if stop + 4 > bs.size then throw eof
    match tag with
    | 0x49484452 => throw order
    | 0x504c5445 =>
      if haveData || hd.palette.size > 0 then throw order
      if len == 0 || len > 768 || len%3 != 0 || len/3 > 1 <<< hd.depth then
        throw (bad "bad PLTE length")
      hd := { hd with palette := bs.extract i stop }
    | 0x74524e53 =>
      if haveData || hd.alpha.size > 0 || (hd.kind == 3 && hd.palette.size == 0) then throw order
      if (hd.kind == 0 && len != 2) || (hd.kind == 2 && len != 6) || (hd.kind == 3 && len > 256) then
        throw (bad "bad tRNS length")
      if hd.kind > 3 then throw (bad "tRNS, color type mismatch")
      hd := { hd with alpha := bs.extract i stop }
    | 0x49444154 =>
      if hd.kind == 3 && hd.palette.size == 0 then throw order
      haveData := true
      idat := idat ++ bs.extract i stop
    | 0x49454e44 =>
      if !haveData then throw order
      let img ← pixels hd idat
      if !issue.isEmpty then throw issue
      if len != 0 then throw (bad "bad IEND length")
      if Inflate.crc bs (pos+4) stop != be32 bs stop then throw (bad "invalid checksum")
      return img
    | _ => pure ()
    if Inflate.crc bs (pos+4) stop != be32 bs stop then
      if !haveData then throw (bad "invalid checksum")
      issue := bad "invalid checksum"
    pos := stop + 4
  throw eof

end Pix.Png

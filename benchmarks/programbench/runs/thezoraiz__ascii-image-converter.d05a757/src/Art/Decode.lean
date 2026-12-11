import Art.Base
import Art.Png
import Art.Gif
import Art.Bmp
import Art.Jpeg
import Art.Webp
namespace Art.Decode
open Art.Base

def hexDigit (x : Nat) : Char := Char.ofNat (if x%16 < 10 then 48+x%16 else 87+x%16)

def quoted (bs : ByteArray) : String := Id.run do
  let mut s := "\""
  for x in bs.data do
    let b := x.toNat
    s := s ++ match b with
    | 10 => "\\n" | 13 => "\\r" | 9 => "\\t" | 34 => "\\\"" | 92 => "\\\\"
    | n => if n >= 32 && n < 127 then String.singleton (Char.ofNat n)
           else ("\\x".push (hexDigit (n/16))).push (hexDigit n)
  return s ++ "\""

def isGif (bs : ByteArray) := matchesAt bs 0 "GIF87a" || matchesAt bs 0 "GIF89a"
def gifMagic (bs : ByteArray) := matchesAt bs 0 "GIF8" && byte bs 5 == 97
def animated (path : String) (bs : ByteArray) : Bool :=
  path.endsWith ".gif" || (path == "-" && isGif bs)

def single (bs : ByteArray) : Except String Image :=
  if be32 bs 0 == 0x89504e47 && be32 bs 4 == 0x0d0a1a0a then Art.Png.decode bs
  else if be16 bs 0 == 0xffd8 then Art.Jpeg.decode bs
  else if matchesAt bs 0 "BM" && bs.size >= 10 && le32 bs 6 == 0 then Art.Bmp.decode bs
  else if be32 bs 0 == 0x49492a00 || be32 bs 0 == 0x4d4d002a then
    let off := if byte bs 0 == 73 then le32 bs 4 else be32 bs 4
    if bs.size >= 8 && (off == 0 || off == bs.size) then .error "EOF"
    else if off > bs.size then .error "unexpected EOF"
    else Art.Bmp.tiffWith (fun b => Art.Png.inflate b 268435456 false) bs
  else if matchesAt bs 0 "RIFF" && matchesAt bs 8 "WEBPVP8" then
    if le32 bs 4 < 4 then .error "riff: short chunk data"
    else if bs.size < 20 then .error "riff: short chunk header"
    else if le32 bs 16+20 > bs.size then
      .error (if matchesAt bs 12 "VP8X" then "webp: invalid format" else "unexpected EOF")
    else Art.Webp.decode bs
  else .error "image: unknown format"

abbrev Frames := List (Image × Nat)

def decode (path : String) (bs : ByteArray) : Except String Frames := do
  if path.endsWith ".gif" || gifMagic bs then
    if bs.size < 13 then throw "gif: reading header: unexpected EOF"
    if !isGif bs then throw ("gif: can't recognize format " ++ quoted (bs.extract 0 6))
    if bs.size == 13 then throw "gif: reading frames: unexpected EOF"
    let frames ← Art.Gif.decode bs
    if frames.isEmpty then throw "gif: missing image data"
    return if animated path bs then frames else frames.take 1
  let im ← single bs
  return [(im,0)]

end Art.Decode

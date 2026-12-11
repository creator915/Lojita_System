import Art.Base
import Std.Data.HashMap.Basic
namespace Art.Gif
open Art.Base

private def palette (bs : ByteArray) (i flags : Nat) : Except String (Array Pixel × Nat) := do
  if flags < 128 then return (#[], i)
  let n := 2 <<< (flags % 8)
  if i + 3*n > bs.size then throw "gif: reading color table: unexpected EOF"
  let mut pal := #[]
  for j in [i:i+3*n:3] do
    pal := pal.push (rgb (byte bs j) (byte bs (j+1)) (byte bs (j+2)))
  return (pal, i + 3*n)

private def blocks (bs : ByteArray) (start : Nat) : Except String (ByteArray × Nat) := do
  let mut i := start
  let mut out := ByteArray.empty
  for _ in [:bs.size] do
    if i >= bs.size then break
    let n := byte bs i
    i := i+1
    if n == 0 then return (out,i)
    if i+n > bs.size then break
    out := bs.copySlice i out out.size n false
    i := i+n
  throw "gif: truncated block"

-- Dictionary strings are reversed so each new string shares its prefix.
private def inflate (bs : ByteArray) (bits count : Nat) : Except String ByteArray := do
  if bits < 2 || bits > 8 then throw "gif: bad LZW size"
  let reset := 1 <<< bits
  let mut dict : Array (List UInt8) := Array.replicate 4096 []
  let mut next := reset + 2
  let mut width := bits + 1
  let mut prev : List UInt8 := []
  let mut first : UInt8 := 0
  let mut pos := 0
  let mut out := ByteArray.empty
  for _ in [:bs.size*8] do
    if pos+width > bs.size*8 then break
    let i := pos/8
    let raw := le16 bs i + 65536 * byte bs (i+2)
    let code := (raw >>> (pos%8)) % (1 <<< width)
    pos := pos + width
    if code == reset then
      next := reset + 2
      width := bits + 1
      prev := []
    else if code == reset+1 then break
    else
      if code > next || (code == next && prev.isEmpty) then throw "gif: bad LZW code"
      let word := if code < reset then [code.toUInt8] else
        if code == next then first :: prev else dict[code]!
      let forward := word.reverse
      first := forward.headD 0
      if !prev.isEmpty && next < 4096 then
        dict := dict.set! next (first :: prev)
        next := next + 1
        if next == 1 <<< width && width < 12 then width := width + 1
      prev := word
      for v in forward do
        out := out.push v
        if out.size == count then return out
  throw "gif: short image"

private def interlaceRow (h y : Nat) : Nat :=
  let a := (h+7)/8
  let b := (h+3)/4
  let c := (h+1)/2
  if y < a then 8*y else if y < b then 8*(y-a)+4 else
  if y < c then 4*(y-b)+2 else 2*(y-c)+1

def decode (bs : ByteArray) : Except String (List (Image × Nat)) := do
  if bs.size < 13 || !(matchesAt bs 0 "GIF87a" || matchesAt bs 0 "GIF89a") then
    throw "gif: bad header"
  let w := le16 bs 6
  let h := le16 bs 8
  if w*h == 0 || w*h > 67108864 then throw "gif: invalid size"
  let (gct, start) ← palette bs 13 (byte bs 10)
  let bg := gct[byte bs 11]?.getD clear
  let mut i := start
  let mut frames : List (Image × Nat) := []
  let mut canvas : Array Pixel := #[]
  let mut delay := 0
  let mut disposal := 0
  let mut transparent := 256
  for _ in [:bs.size] do
    if i >= bs.size then break
    let tag := byte bs i
    i := i+1
    if tag == 59 then break
    else if tag == 33 then
      let kind := byte bs i
      let (ext, j) ← blocks bs (i+1)
      i := j
      if kind == 249 then
        if ext.size != 4 then throw "gif: bad graphics control block"
        let flags := byte ext 0
        disposal := flags / 4 % 8
        delay := le16 ext 1
        transparent := if flags % 2 == 1 then byte ext 3 else 256
    else if tag == 44 then
      let x := le16 bs i
      let y := le16 bs (i+2)
      let fw := le16 bs (i+4)
      let fh := le16 bs (i+6)
      let flags := byte bs (i+8)
      if fw*fh == 0 || fw*fh > 67108864 then throw "gif: invalid frame size"
      let (lct, p) ← palette bs (i+9) flags
      let pal := if lct.isEmpty then gct else lct
      if pal.isEmpty then throw "gif: missing palette"
      let (packed, j) ← blocks bs (p+1)
      i := j
      let indices ← inflate packed (byte bs p) (fw*fh)
      let back := if transparent < 256 then clear else bg
      if canvas.isEmpty then canvas := Array.replicate (w*h) back
      let mut pixels := canvas
      for row in [:fh] do
        let dy := y + (if flags / 64 % 2 == 1 then interlaceRow fh row else row)
        if dy >= h then continue
        for col in [:min fw (w-x)] do
          let k := byte indices (row*fw+col)
          let pos := dy*w+x+col
          if k != transparent then
            if k >= pal.size then throw "gif: invalid color index"
            pixels := pixels.set! pos pal[k]!
          if disposal == 2 then canvas := canvas.set! pos back
      frames := (⟨w,h,pixels⟩, delay) :: frames
      if disposal != 2 && disposal != 3 then canvas := pixels
      delay := 0
      disposal := 0
      transparent := 256
    else
      let digit := fun x => Char.ofNat (if x%16 < 10 then 48+x%16 else 87+x%16)
      throw (("gif: unknown block type: 0x".push (digit (tag/16))).push (digit tag))
  if frames.isEmpty then throw "gif: missing image data"
  return frames.reverse

-- Keep exact local colors whenever possible. If the frame overflows the
-- palette, use a six-level RGB cube and extra neutral shades.
private def color (p : Pixel) (coarse : Bool) : Nat :=
  if p.a < 128 then 16777216
  else if !coarse then 65536*p.r + 256*p.g + p.b
  else if p.r == p.g && p.g == p.b then ((p.r+3)/7)*7*65793
  else (65536*((p.r+25)/51) + 256*((p.g+25)/51) + (p.b+25)/51)*51

private def indexed (im : Image) (w h : Nat) : Array Nat × ByteArray × Nat := Id.run do
  for coarse in [false,true] do
    let mut lookup : Std.HashMap Nat Nat := {}
    let mut pal : Array Nat := #[]
    let mut data := ByteArray.empty
    let mut trans := 256
    for i in [:w*h] do
      let p := if im.w == w then im.pixels[i]?.getD clear else
        if i%w < im.w then im.atXY (i%w) (i/w) else clear
      let key := color p coarse
      if let some k := lookup[key]? then
        data := data.push k.toUInt8
      else
        let k := pal.size
        if k == 256 then break
        if key == 16777216 then trans := k
        lookup := lookup.insert key k
        pal := pal.push key
        data := data.push k.toUInt8
    if data.size == w*h then return (pal,data,trans)
  return (#[], ByteArray.empty, 256)

-- The encoder installs entries one emitted code ahead of the decoder;
-- grow the width only after writing the code that fills the old width.
private def compress (src : ByteArray) (bits : Nat) : ByteArray := Id.run do
  let reset := 1 <<< bits
  let mut dict : Std.HashMap Nat Nat := {}
  let mut width := bits + 1
  let mut next := reset + 2
  let mut buf := reset
  let mut n := width
  let mut out := ByteArray.empty
  let mut prev := byte src 0
  for i in [1:src.size+1] do
    let b := byte src i
    let key := prev*256+b
    if i < src.size then
      if let some code := dict[key]? then
        prev := code
        continue
    buf := buf ||| (prev <<< n)
    n := n + width
    if next == 1 <<< width && width < 12 then width := width + 1
    if i == src.size then
      buf := buf ||| ((reset+1) <<< n)
      n := n + width
    else if next < 4096 then
      dict := dict.insert key next
      next := next + 1
    else
      buf := buf ||| (reset <<< n)
      n := n + width
      width := bits + 1
      next := reset + 2
      dict := {}
    prev := b
    for _ in [:3] do
      if n < 8 then break
      out := out.push buf.toUInt8
      buf := buf >>> 8
      n := n-8
  if n > 0 then out := out.push buf.toUInt8
  return out

private def put16 (bs : ByteArray) (n : Nat) :=
  (bs.push n.toUInt8).push (n/256).toUInt8

def encode (frames : List (Image × Nat)) : ByteArray := Id.run do
  let (first,_) :: rest := frames | return ByteArray.empty
  let w := first.w
  let h := first.h
  if w*h == 0 || w > 65535 || h > 65535 then return ByteArray.empty
  let mut out := put16 (put16 "GIF89a".toUTF8 w) h
  out := out ++ ⟨#[112,0,0]⟩
  if !rest.isEmpty then
    out := out ++ ⟨#[33,255,11]⟩ ++ "NETSCAPE2.0".toUTF8 ++ ⟨#[3,1,0,0,0]⟩
  for (im,delay) in frames do
    let (pal,data,trans) := indexed im w h
    let mut bits := 1
    for _ in [:7] do
      if 1 <<< bits >= pal.size then break
      bits := bits + 1
    out := out ++ ⟨#[33,249,4,if trans < 256 then 9 else 8]⟩
    out := (put16 out (min 65535 delay)).push trans.toUInt8
    out := out ++ ⟨#[0,44,0,0,0,0]⟩
    out := (put16 (put16 out w) h).push (127+bits).toUInt8
    for j in [:(1 <<< bits)] do
      let k := pal[j]?.getD 0
      out := ((out.push (k/65536).toUInt8).push (k/256).toUInt8).push k.toUInt8
    let size := max 2 bits
    out := out.push size.toUInt8
    let packed := compress data size
    for j in [0:packed.size:255] do
      let n := min 255 (packed.size-j)
      out := out.push n.toUInt8
      out := packed.copySlice j out out.size n false
    out := out.push 0
  return out.push 59

end Art.Gif

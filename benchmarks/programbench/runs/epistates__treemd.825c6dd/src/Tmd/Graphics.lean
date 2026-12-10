import Std
import Tmd.ScreenInk
namespace Tmd.Graphics

open Tmd.ScreenInk

structure Tile where
  w : Nat
  h : Nat
  data : String
  cleanup : String := ""
  deriving Inhabited

private def alphabet := "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/".toList.toArray

private def enc (src : ByteArray) : String := Id.run do
  let mut s := ""
  let mut i := 0
  for _ in [:(src.size+2)/3] do
    let a := src[i]!.toNat
    let b := (src[i+1]?.getD 0).toNat
    let c := (src[i+2]?.getD 0).toNat
    s := (s.push alphabet[a/4]!).push alphabet[a%4*16+b/16]!
    s := s.push (if i+1 < src.size then alphabet[b%16*4+c/64]! else '=')
    s := s.push (if i+2 < src.size then alphabet[c%64]! else '=')
    i := i+3
  return s

private def byteAt (b : ByteArray) (i : Nat) := (b[i]?.getD 0).toNat
private def u16 (b : ByteArray) (i : Nat) := byteAt b i*256+byteAt b (i+1)
private def u32 (b : ByteArray) (i : Nat) := u16 b i*65536+u16 b (i+2)
private def magic (b : ByteArray) (xs : List Nat) := xs.zipIdx.all fun (x,i) => byteAt b i == x

private def jpegSize (b : ByteArray) : Option (Nat × Nat) := Id.run do
  if !magic b [255,216,255] then return none
  let mut i := 2
  for _ in [:min 8192 b.size] do
    if i+3 >= b.size || byteAt b i != 255 then return none
    let tag := byteAt b (i+1)
    if tag == 255 then i := i+1; continue
    let n := u16 b (i+2)
    if tag == 217 || tag == 218 || n < 2 || i+2+n > b.size then return none
    if [192,193,194,195,197,198,199,201,202,203,205,206,207].contains tag then
      if n < 8 then return none
      return some (u16 b (i+7), u16 b (i+5))
    i := i+n+2
  return none

private def fmt (b : ByteArray) : Option (String × Nat × Nat) := do
  if b.size < 10 || b.size > 786432 then none else
  let (t,w,h) ← if b.size >= 33 && magic b [137,80,78,71,13,10,26,10,0,0,0,13,73,72,68,82] then
    some ("png",u32 b 16,u32 b 20)
    else if magic b [71,73,70,56] then
      some ("gif",byteAt b 6 + byteAt b 7 * 256, byteAt b 8 + byteAt b 9 * 256)
    else if let some (w,h) := jpegSize b then some ("jpeg",w,h) else none
  if w*h == 0 || w*h > 2000000 then none else return (t,w,h)

private def dims (w h maxW maxH : Nat) : Nat × Nat :=
  let a := min maxW (max 1 ((w+7)/8))
  let b := min maxH (max 1 ((h+15)/16))
  (max 1 (min a ((2*b*w+h-1)/h)),max 1 (min b ((a*h+2*w-1)/(2*w))))

private def esc := "\x1b"
private def endCtl := esc ++ "\\"
private def kcmd (s : String) := esc ++ "_G" ++ s ++ endCtl

private def kitty (id first : String) (b : ByteArray) (w h : Nat) : Tile := Id.run do
  let chunks := (enc b).toUTF8
  let mut fields := "a=T,q=2,C=1,i=" ++ id ++ ",c=" ++ toString w ++ ",r=" ++ toString h ++ "," ++ first
  let mut out := ""
  for j in [:(chunks.size+4095)/4096] do
    let off := 4096*j
    let data := (String.fromUTF8? (chunks.extract off (off+4096))).getD ""
    out := out ++ kcmd (fields ++ (if off+4096 < chunks.size then "m=1;" else "m=0;") ++ data)
    fields := ""
  return ⟨w,h,out,kcmd ("a=d,d=I,i=" ++ id ++ ",q=2;")⟩

private def bytes3 (out : ByteArray) (c : Nat) :=
  ((out.push (c/65536).toUInt8).push (c/256).toUInt8).push c.toUInt8

private def rawRgb (pic : Thumb) : ByteArray := Id.run do
  let mut buf := ByteArray.empty
  for line in pic do
    for (t,_) in line do buf := bytes3 buf t
    for (_,b) in line do buf := bytes3 buf b
  return buf

private def index64 (rgb : Nat) :=
  rgb/4194304%4*16 + rgb/16384%4*4 + rgb/64%4

-- Sixel bands are six pixels tall. The 4x4x4 palette bounds both the DCS
-- size and the number of palette-select commands independently of file size.
private def sixel (pic : Thumb) (w h : Nat) : Tile := Id.run do
  let mut out := esc ++ "P0;1q\"1;1;" ++ toString (6*w) ++ ";" ++ toString (12*h)
  let rows := pic.flatMap fun r => #[r.map (fun p => index64 p.1),r.map (fun p => index64 p.2)]
  let mut bands : Array String := #[]
  for y in [:rows.size] do
    let mut reps : Array String := #[]
    for k in [:64] do
      let mut line := ""
      let mut need := false
      for x in [:w] do
        let set := (rows[y]?.bind (·[x]?)) == some k
        if set then need := true
        line := line ++ (if set then "!6~" else "!6?")
      if need then
        let part := fun n => toString (n%4*100/3)
        reps := reps.push ("#" ++ toString k ++ ";2;" ++ part (k/16) ++ ";" ++ part (k/4) ++ ";" ++ part k ++ line)
    bands := bands.push (String.intercalate "$" reps.toList)
  out := out ++ String.intercalate "-" bands.toList ++ endCtl
  return {w,h,data := out}

def native (mode path : String) (b : ByteArray) (pic : Option Thumb) (maxW maxH : Nat) : Option Tile := do
  let id := toString (0xDA000000+(hash path).toNat%0xffffff)
  if let some (t,iw,ih) := fmt b then
    let (w,h) := dims iw ih maxW maxH
    if mode == "kitty" && t == "png" then return kitty id "f=100," b w h
    if mode == "iterm" then
      let data := esc ++ "]1337;File=inline=1;preserveAspectRatio=1;width=" ++
        toString w ++ ";height=" ++ toString h ++ ":" ++ enc b ++ "\x07"
      return {w,h,data}
  let cells ← pic
  let h := cells.size
  let w := (cells[0]?.getD #[]).size
  if w == 0 || h == 0 then none else
    if mode == "kitty" then return kitty id ("f=24,s=" ++ toString w ++ ",v=" ++ toString (2*h) ++ ",") (rawRgb cells) w h
    if mode == "sixel" then return sixel cells w h
    none

end Tmd.Graphics



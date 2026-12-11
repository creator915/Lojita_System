import Fetch.Inflate
import LojitaCtx.Posix.Types
namespace Fetch.Png
open Fetch.Inflate LojitaCtx.Posix

def signature : Bytes := [137,80,78,71,13,10,26,10]

def byte (d : Buffer) (i : Nat) := (d[i]?.getD 0).toNat
def word (d : Buffer) (i : Nat) := byte d i*16777216 + byte d (i+1)*65536 + byte d (i+2)*256 + byte d (i+3)
def be (n : Nat) : Bytes := [n/16777216,n/65536,n/256,n].map UInt8.ofNat

def crcTab : Array Nat := Id.run do
  let mut tab := #[]
  for x in [:256] do
    let mut n := x
    for _ in [:8] do
      n := (n >>> 1) ^^^ (if n%2 == 1 then 3988292384 else 0)
    tab := tab.push n
  return tab

def checksum (data : Buffer) : Nat :=
  let sum := data.foldl (fun c b => (c >>> 8) ^^^ crcTab[(c ^^^ b.toNat)%256]!) 4294967295
  sum ^^^ 4294967295

def hex (n : Nat) := Id.run do
  let digits := "0123456789abcdef".toList.toArray
  let mut s := "0x"
  for k in [:8] do
    let c := digits[(n >>> (28-4*k))%16]!
    if c != '0' || s != "0x" || k == 7 then s := s.push c
  return s

structure Picture where
  width : Nat := 0
  height : Nat := 0
  depth : Nat := 8
  kind : Nat := 6
  palette : Buffer := #[]
  alpha : Buffer := #[]
  data : Buffer := #[]
  deriving Inhabited

def chunks (bytes : Bytes) : Except String Picture := do
  let buf := bytes.toArray
  let mut img : Picture := {}
  let mut atByte := 8
  for _ in [:buf.size/12] do
    if atByte + 12 > buf.size then break
    let len := word buf atByte
    let e := atByte + 8 + len
    if e + 4 > buf.size then break
    let tag := (String.fromUTF8? ⟨buf.extract (atByte+4) (atByte+8)⟩).getD ""
    let crc := checksum (buf.extract (atByte+4) e)
    let expected := word buf e
    if expected != crc && ["IHDR","PLTE","IDAT"].contains tag then
      throw ("CRC error: expected " ++ hex expected ++ " have " ++ hex crc ++
        " while decoding ChunkType { type: " ++ tag ++ ", critical: true, private: false, reserved: false, safecopy: false } chunk.")
    let part := buf.extract (atByte+8) e
    atByte := e+4
    match tag with
    | "IHDR" => img := {img with width := word part 0, height := word part 4, depth := byte part 8, kind := byte part 9}
    | "PLTE" => img := {img with palette := part}
    | "tRNS" => img := {img with alpha := part}
    | "IDAT" => img := {img with data := img.data ++ part}
    | "IEND" => break
    | _ => pure ()
  if img.data.isEmpty then throw "unexpected end of file"
  return img

def channels : Nat → Nat
  | 0 | 3 => 1
  | 4 => 2
  | 2 => 3
  | _ => 4

def paeth (x y z : Nat) : Nat :=
  let diff := fun a b : Nat => a-b + (b-a)
  let a := diff y z
  let b := diff x z
  let c := diff (x+y) (z*2)
  if a <= b && a <= c then x else if b <= c then y else z

def rgba (kind : Nat) (px : Buffer) : Buffer :=
  match kind with
  | 0 => #[px[0]!,px[0]!,px[0]!,255]
  | 2 => px.push 255
  | 4 => #[px[0]!,px[0]!,px[0]!,px[1]!]
  | _ => px

-- Decode PNG scanlines and reduce to a single terminal sample, used
-- when the TTY reports character dimensions but no physical pixel size.
def sample (img : Picture) : Option (Nat × Buffer) := do
  let channels := channels img.kind
  let stride := (img.width*img.depth*channels+7)/8
  let bpp := (img.depth*channels+7)/8
  guard ([1,2,4,8,16].contains img.depth && img.width > 0 && img.height > 0 && img.width*img.height <= 16777216)
  let data ← decompress img.data ((stride+1)*img.height)
  let mut prev := Array.replicate stride (0 : UInt8)
  let mut sums := Array.replicate 4 0
  for y in [:img.height] do
    let start := y*(stride+1)
    let filter := byte data start
    let mut row := #[]
    for x in [:stride] do
      let left := if x >= bpp then byte row (x-bpp) else 0
      let up := byte prev x
      let diag := if x >= bpp then byte prev (x-bpp) else 0
      let pred := match filter with
        | 1 => left
        | 2 => up
        | 3 => (left+up)/2
        | 4 => paeth left up diag
        | _ => 0
      row := row.push (UInt8.ofNat (byte data (start+1+x) + pred))
    prev := row
    for x in [:img.width] do
      if img.kind == 3 || img.depth < 8 then
        let j := x*img.depth
        let i := ((byte row (j/8)) >>> (8-img.depth-j%8)) % (1 <<< img.depth)
        if img.kind == 3 then
          for c in [:3] do sums := sums.set! c (sums[c]! + byte img.palette (3*i+c))
          sums := sums.set! 3 (sums[3]! + (img.alpha[i]?.getD 255).toNat)
        else sums := sums.set! 0 (sums[0]! + i*255 / ((1 <<< img.depth)-1))
      else
        for c in [:channels] do
          let i := (x*channels+c)*(img.depth/8)
          sums := sums.set! c (sums[c]! + byte row i)
  let area := img.width*img.height
  let kind := if img.kind == 3 then (if img.alpha.isEmpty then 2 else 6) else img.kind
  let vals := sums.extract 0 (Fetch.Png.channels kind)
  return (kind, vals.map fun n => UInt8.ofNat ((n+area/2)/area))

def base64 (bytes : Bytes) : String := Id.run do
  let table := "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/".toList.toArray
  let a := bytes.toArray
  let mut s := ""
  for i in [:a.size:3] do
    let n := byte a i * 65536 + byte a (i+1)*256 + byte a (i+2)
    s := s.push table[n/262144]!
    s := s.push table[n/4096%64]!
    s := s.push (if i+1 < a.size then table[n/64%64]! else '=')
    s := s.push (if i+2 < a.size then table[n%64]! else '=')
  return s

def chunk (tag : String) (payload : Bytes) : Bytes :=
  let d := tag.toUTF8.data.toList ++ payload
  be payload.length ++ d ++ be (checksum d.toArray)

def encode (kind : Nat) (pixel : Buffer) : Bytes :=
  let raw := (0 : UInt8) :: pixel.toList
  let (a,b) := raw.foldl (fun (a,b) c => (a+c.toNat,b+a+c.toNat)) (1,0)
  let len := UInt8.ofNat raw.length
  let z := [120,1,1,len,0,255-len,255] ++ raw ++ be (b*65536+a)
  signature ++ chunk "IHDR" (be 1 ++ be 1 ++ [8,UInt8.ofNat kind,0,0,0]) ++ chunk "IDAT" z ++ chunk "IEND" []

def sendImage (proto : String) (img : Picture) : String :=
  let (kind,pix) := (sample img).getD (6,#[0,0,0,255])
  let pixel := rgba kind pix
  if proto == "iterm" then
    "\x1b]1337;File=inline=1:" ++ base64 (encode kind pix) ++ "\x07"
  else if proto == "sixel" then
    let color := String.intercalate ";" ((pixel.toList.take 3).map fun c => toString (c.toNat*100/255))
    "\x1bPq#0;2;" ++ color ++ "#0@\x1b\\"
  else "\x1b_Gf=32,s=1,v=1,m=1,a=T;" ++ base64 pixel.toList ++ "\x1b\\\x1b_Gm=0;\x1b\\"

end Fetch.Png

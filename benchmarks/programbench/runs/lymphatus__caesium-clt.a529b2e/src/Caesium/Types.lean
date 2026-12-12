import LojitaCtx.Posix.Types
namespace Caesium.Types

-- All channels in RGBA order; unassociated alpha, 8 bits per channel.
structure Image where
  w : Nat
  h : Nat
  pixels : ByteArray
  color : String := "Rgba8"
  deriving Inhabited

def chan (im : Image) (x y c : Nat) : Nat :=
  let i := (min y (im.h-1) * im.w + min x (im.w-1)) * 4 + c
  if h : i < im.pixels.size then im.pixels[i].toNat else 0

inductive Savings where
  | bytes (n : Nat)
  | percent (num den : Nat)
  deriving Repr, Inhabited

structure Options where
  files : List String := []
  quality : Nat := 80
  lossless : Bool := false
  maxSize : Option Nat := none
  width : Nat := 0
  height : Nat := 0
  longEdge : Nat := 0
  shortEdge : Nat := 0
  noUpscale : Bool := false
  output : Option String := none
  format : String := "original"
  pngOptLevel : Nat := 3
  chroma : String := "auto"
  baseline : Bool := false
  zopfli : Bool := false
  exif : Bool := false
  keepDates : Bool := false
  stripIcc : Bool := false
  suffix : String := ""
  recursive : Bool := false
  keepStructure : Bool := false
  dryRun : Bool := false
  threads : Nat := 0
  overwrite : String := "all"
  minSavings : Option Savings := none
  verbose : Nat := 1
  deriving Repr, Inhabited

abbrev ParseResult := Except (UInt32 × String) Options
abbrev DecodeResult := Except String Image
abbrev EncodeResult := Except String ByteArray

def read8 (bs : ByteArray) (i : Nat) : Nat :=
  if h : i < bs.size then bs[i].toNat else 0

def byte (n : Nat) : UInt8 := UInt8.ofNat n
def be16 (n : Nat) : ByteArray := ⟨#[byte (n / 256), byte n]⟩
def be32 (n : Nat) : ByteArray := be16 (n / 65536) ++ be16 n
def le16 (n : Nat) : ByteArray := ⟨#[byte n, byte (n / 256)]⟩
def le32 (n : Nat) : ByteArray := le16 n ++ le16 (n / 65536)
def u16be (bs : ByteArray) (i : Nat) : Nat := read8 bs i * 256 + read8 bs (i+1)
def u32be (bs : ByteArray) (i : Nat) : Nat := u16be bs i * 65536 + u16be bs (i+2)
def u16le (bs : ByteArray) (i : Nat) : Nat := read8 bs i + read8 bs (i+1) * 256
def u32le (bs : ByteArray) (i : Nat) : Nat := u16le bs i + u16le bs (i+2) * 65536

end Caesium.Types

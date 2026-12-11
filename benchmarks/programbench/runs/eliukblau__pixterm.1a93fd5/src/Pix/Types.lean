import LojitaCtx.Posix.Types
namespace Pix.Types

-- All decoders supply unassociated, eight-bit RGBA pixels, in scanline order.
structure Pixel where
  r : Nat
  g : Nat
  b : Nat
  a : Nat := 255
  deriving Inhabited, Repr

structure Raster where
  w : Nat
  h : Nat
  data : Array Pixel
  deriving Inhabited, Repr

def rgb (r g b : Nat) (a : Nat := 255) : Pixel := ⟨r,g,b,a⟩

def pixel (im : Raster) (x y : Nat) : Pixel :=
  im.data[y * im.w + x]?.getD (rgb 0 0 0 0)

def byte (bs : ByteArray) (i : Nat) : Nat :=
  (bs[i]?.getD 0).toNat

def le16 (bs : ByteArray) (i : Nat) : Nat :=
  byte bs i + byte bs (i+1) * 256

def le32 (bs : ByteArray) (i : Nat) : Nat :=
  le16 bs i + le16 bs (i+2) * 65536

def be16 (bs : ByteArray) (i : Nat) : Nat :=
  byte bs i * 256 + byte bs (i+1)

def be32 (bs : ByteArray) (i : Nat) : Nat :=
  be16 bs i * 65536 + be16 bs (i+2)

def validSize (w h : Nat) : Bool :=
  w > 0 && h > 0 && w * h ≤ 16777216

structure Config where
  d : Nat := 0
  s : Nat := 0
  cols : Nat := 0
  rows : Nat := 0
  matte : Pixel := rgb 0 0 0
  nobg : Bool := false
  go : Bool := false
  deriving Inhabited, Repr

end Pix.Types

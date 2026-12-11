import LojitaCtx.Posix.Types
namespace Art.Base

-- Straight (unassociated) RGBA channels, in the range 0..255.
structure Pixel where
  r : Nat
  g : Nat
  b : Nat
  a : Nat := 255
  deriving Inhabited

def rgb (r g b : Nat) : Pixel := ⟨r,g,b,255⟩
def gray (n : Nat) : Pixel := rgb n n n
def clear : Pixel := ⟨0,0,0,0⟩

structure Image where
  w : Nat
  h : Nat
  pixels : Array Pixel
  deriving Inhabited

def Image.atXY (im : Image) (x y : Nat) := im.pixels[y*im.w+x]?.getD clear
def byte (bs : ByteArray) (i : Nat) : Nat := (bs[i]?.getD 0).toNat
def le16 (bs : ByteArray) (i : Nat) := byte bs i + 256 * byte bs (i+1)
def le32 (bs : ByteArray) (i : Nat) := le16 bs i + 65536 * le16 bs (i+2)
def be16 (bs : ByteArray) (i : Nat) := 256 * byte bs i + byte bs (i+1)
def be32 (bs : ByteArray) (i : Nat) := 65536 * be16 bs i + be16 bs (i+2)
def matchesAt (bs : ByteArray) (off : Nat) (s : String) : Bool :=
  bs.extract off (off+s.utf8ByteSize) == s.toUTF8

end Art.Base

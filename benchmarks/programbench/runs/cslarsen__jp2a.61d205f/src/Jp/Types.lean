import LojitaCtx.Posix.Types
namespace Jp.Types

inductive Scale where
  | fit | termWidth | termHeight | zoom | width | height | fixed | both
  deriving BEq, Inhabited

structure Options where
  scale : Scale := .fit
  width : Int := 0
  height : Int := 0
  red : Float32 := 0.2989
  green : Float32 := 0.5866
  blue : Float32 := 0.1145
  chars : String := "   ...',;:clodxkO0KXNWM"
  border : Bool := false
  invert : Bool := false
  flipx : Bool := false
  flipy : Bool := false
  clear : Bool := false
  colors : Bool := false
  gray : Bool := false
  fill : Bool := false
  html : Bool := false
  raw : Bool := false
  bold : Bool := true
  fontsize : Int := 8
  title : String := "jp2a converted image"
  verbose : Bool := false
  debug : Bool := false
  output : String := "-"
  files : List String := []
  deriving Inhabited

structure Image where
  width : Nat
  height : Nat
  channels : Nat
  pixels : ByteArray
  deriving Inhabited

-- JPEG coefficient planes are MCU-padded, with blocks stored in raster order.
structure Plane where
  h : Nat := 1
  v : Nat := 1
  id : Nat := 0
  qt : Nat := 0
  stride : Nat := 0
  coeff : Array Int := #[]
  deriving Inhabited

def zigzag : Array Nat := #[
   0, 1, 8,16, 9, 2, 3,10,17,24,32,25,18,11, 4, 5,
  12,19,26,33,40,48,41,34,27,20,13, 6, 7,14,21,28,
  35,42,49,56,57,50,43,36,29,22,15,23,30,37,44,51,
  58,59,52,45,38,31,39,46,53,60,61,54,47,55,62,63]

end Jp.Types

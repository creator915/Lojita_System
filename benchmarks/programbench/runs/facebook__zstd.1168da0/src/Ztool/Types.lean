import LojitaCtx.Posix.Types
namespace Ztool.Types

structure Options where
  mode : String := "compress"
  format : String := "zstd"
  files : List String := []
  output : Option String := none
  stdout : Bool := false
  force : Bool := false
  remove : Bool := false
  verbosity : Int := 2
  recursive : Bool := false
  check : Bool := true
  contentSize : Bool := true
  level : Int := 3
  adaptRange : Option (Int × Int) := none
  ultra : Bool := false
  dict : Option String := none
  patch : Bool := false
  passThrough : Option Bool := none
  outDir : Option String := none
  mirror : Bool := false
  filelists : List String := []
  excludeCompressed : Bool := false
  streamSize : Option Nat := none
  memLimit : Nat := 0
  threads : Nat := 4
  singleThread : Bool := false
  longLog : Option Nat := none
  args : List String := []
  notices : String := ""
  deriving Inhabited

structure Message where
  code : UInt32 := 0
  out : String := ""
  err : String := ""
  deriving Inhabited

abbrev Data := Array UInt8

def getLE (src : Data) (pos count : Nat) : Nat := Id.run do
  let mut result := 0
  for j in [:count] do
    result := result ||| ((src[pos+j]?.getD 0).toNat <<< (8*j))
  return result

def leBytes (x count : Nat) : Data := Id.run do
  let mut out := #[]
  for j in [:count] do out := out.push (UInt8.ofNat (x >>> (j*8)))
  return out

def xp1 : UInt64 := 11400714785074694791
def xp2 : UInt64 := 14029467366897019727
def xp3 : UInt64 := 1609587929392839161
def xp4 : UInt64 := 9650029242287828579
def xp5 : UInt64 := 2870177450012600261

def rotate (x k : UInt64) := (x <<< k) ||| (x >>> (64-k))
def xxRound (a x : UInt64) := rotate (a+x*xp2) 31 * xp1
def xxMerge (a x : UInt64) := (a ^^^ xxRound 0 x) * xp1 + xp4

def xxh64 (src : Data) : UInt64 := Id.run do
  let mut a := xp1 + xp2
  let mut b := xp2
  let mut c := (0 : UInt64)
  let mut d := 0 - xp1
  let mut pos := 0
  let mut hash := xp5
  for _ in [:src.size / 32] do
    a := xxRound a (getLE src pos 8).toUInt64
    b := xxRound b (getLE src (pos+8) 8).toUInt64
    c := xxRound c (getLE src (pos+16) 8).toUInt64
    d := xxRound d (getLE src (pos+24) 8).toUInt64
    pos := pos + 32
  if pos != 0 then
    hash := rotate a 1 + rotate b 7 + rotate c 12 + rotate d 18
    hash := xxMerge (xxMerge (xxMerge (xxMerge hash a) b) c) d
  hash := hash + src.size.toUInt64
  for _ in [:(src.size - pos)/8] do
    hash := rotate (hash ^^^ xxRound 0 (getLE src pos 8).toUInt64) 27 * xp1 + xp4
    pos := pos + 8
  if pos + 4 <= src.size then
    hash := rotate (hash ^^^ ((getLE src pos 4).toUInt64 * xp1)) 23 * xp2 + xp3
    pos := pos + 4
  for i in [pos:src.size] do
    hash := rotate (hash ^^^ ((src[i]?.getD 0).toUInt64 * xp5)) 11 * xp1
  hash := (hash ^^^ (hash >>> 33)) * xp2
  hash := (hash ^^^ (hash >>> 29)) * xp3
  return hash ^^^ (hash >>> 32)

end Ztool.Types

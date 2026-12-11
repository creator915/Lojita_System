import LojitaCtx.Posix.Types
namespace Xz.Types
-- The payload is a packed, reference-counted buffer throughout the pipeline.
abbrev Data := ByteArray
@[inline] def byteOrZero (a : Data) (i : Nat) : UInt8 :=
  if h : i < a.size then a[i] else 0
@[inline] def putByte (a : Data) (i : Nat) (v : UInt8) : Data :=
  if h : i < a.size then a.set i v h else a
def allZero (a : Data) : Bool := Id.run do
  for i in [:a.size] do
    if a[i]! != 0 then return false
  return true

-- Bound the full parser per file, not per block of a large file.
def planLimit : Nat := 8192

abbrev Mode := String
structure Filter where
  name : String
  options : String := ""
  deriving Inhabited, Repr
structure Config where
  mode : Mode := "compress"
  format : String := "auto"
  checkId : Nat := 4
  preset : Nat := 6
  extreme : Bool := false
  threads : Nat := 0
  forceSingle : Bool := false
  flushTimeout : Nat := 0
  noSync : Bool := false
  noSparse : Bool := false
  ignoredBlocks : Bool := false
  -- True for sub-blocks of a large input, including a small final block.
  online : Bool := false
  blockSize : Nat := 0
  blockList : List (Nat × Nat) := []
  filters : List Filter := []
  chains : List (Nat × List Filter) := []
  lc : Nat := 3
  lp : Nat := 0
  pb : Nat := 2
  dictSize : Nat := 0
  stdout : Bool := false
  keep : Bool := false
  force : Bool := false
  singleStream : Bool := false
  ignoreCheck : Bool := false
  verbosity : Int := 0
  noWarn : Bool := false
  robot : Bool := false
  noAdjust : Bool := false
  memComp : Nat := 0
  memDec : Nat := 0
  memMtDec : Nat := 0
  suffix : String := ""
  filesFrom : Option (String × Bool) := none
  files : List String := []
  info : String := ""
  deriving Inhabited, Repr

def presetDict (p : Nat) : Nat := (#[256, 1024, 2048, 4096, 4096, 8192, 8192, 16384, 32768, 65536][p]?.getD 8192) * 1024
def dictionary (c : Config) := if c.dictSize == 0 then presetDict c.preset else c.dictSize
def atN (d : Data) (p : Nat) : Nat := (d[p]?.getD 0).toNat
def little (n len : Nat) : Data := ⟨(List.range len).toArray.map fun i => UInt8.ofNat (n >>> (8*i))⟩
def readLE (d : Data) (p len : Nat) : Nat := (List.range len).foldl (fun a i => a ||| (atN d (p+i) <<< (8*i))) 0
def bytes (s : String) : Data := s.toUTF8
def cleanName (s : String) : String := s.map fun ch =>
  if ch.toNat < 32 || (ch.toNat >= 127 && ch.toNat < 160) then '?' else ch
def renderPath (s : String) := if s == "-" then "(stdin)" else cleanName s
def failure : String := "Compressed data is corrupt"
def eofMsg : String := "Unexpected end of input"
def formatMsg : String := "File format not recognized"
def optionsMsg : String := "Unsupported options"
end Xz.Types

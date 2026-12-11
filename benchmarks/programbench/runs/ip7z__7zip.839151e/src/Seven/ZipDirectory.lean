import LojitaCtx.Posix.Types
import Seven.Types
import Seven.ZipMeta
namespace Seven.ZipDirectory
open LojitaCtx.Posix Seven.Types Seven.ZipMeta

def sigAt (a : Array UInt8) (p sig : Nat) : Bool :=
  a[p]? == some 0x50 && p+4 <= a.size && getLE a p 4 == sig

def localSig : Nat := 0x04034b50
def centralSig : Nat := 0x02014b50
def endSig : Nat := 0x06054b50
def z64Sig : Nat := 0x06064b50
def locatorSig : Nat := 0x07064b50

def findEnd (a : Array UInt8) : Option Nat := Id.run do
  if a.size < 22 then return none
  let mut tail := none
  for k in [:a.size-21] do
    let p := a.size-22-k
    if sigAt a p endSig then
      let z := p+22+getLE a (p+20) 2
      if z == a.size then return some p
      if z < a.size && tail.isNone then tail := some p
  return tail

structure Directory where
  base : Nat
  start : Nat
  stop : Nat
  count : Nat
  archiveEnd : Nat
  comment : String
  is64 : Bool

def valid64 (a : Array UInt8) (p loc : Nat) : Bool :=
  sigAt a p z64Sig && p+56 <= loc && p+12+getLE a (p+4) 8 == loc

def locate64 (a : Array UInt8) (hint loc : Nat) : Option Nat := Id.run do
  if valid64 a hint loc then return some hint
  -- The locator offset can be relative to the start of an embedded archive.
  for k in [:loc-55] do
    let p := loc-56-k
    if valid64 a p loc then return some p
  return none

def readDirectory (a : Array UInt8) : Except String Directory := do
  let some e := findEnd a | throw (if sigAt a 0 localSig then "Unexpected end of archive" else "Is not archive")
  let val := fun k w => getLE a (e+k) w
  let stop := e+22+val 20 2
  let comment := readText (a.extract (e+22) stop)
  let mut disk := val 4 2
  let mut fromDisk := val 6 2
  let mut onDisk := val 8 2
  let mut count := val 10 2
  let mut size := val 12 4
  let mut off := val 16 4
  let mut anchor := e
  let z64 := e >= 20 && sigAt a (e-20) locatorSig
  if z64 then
    let loc := e-20
    if getLE a (loc+4) 4 != 0 || getLE a (loc+16) 4 != 1 then throw "Unsupported multi-volume archive"
    let some z := locate64 a (getLE a (loc+8) 8) loc | throw "Headers Error"
    let g := fun k w => getLE a (z+k) w
    disk := g 16 4
    fromDisk := g 20 4
    onDisk := g 24 8
    count := g 32 8
    size := g 40 8
    off := g 48 8
    anchor := z
  if disk != 0 || fromDisk != 0 || count != onDisk then throw "Unsupported multi-volume archive"
  if count > size/46 || off+size > anchor then throw "Headers Error"
  let inlineStart := anchor-size
  let base ← (do
    if off == inlineStart then return 0
    if count != 0 && sigAt a off centralSig then return 0
    if count == 0 || sigAt a inlineStart centralSig then return inlineStart-off
    throw "Headers Error" : Except String Nat)
  let start := base+off
  return ⟨base,start,start+size,count,stop,comment,z64⟩

structure Central where
  host : Nat
  needed : Nat
  flags : Nat
  method : Nat
  dt : Nat
  crc : Nat
  packed : Nat
  size : Nat
  name : String
  extras : Extras
  comment : String
  disk : Nat
  ext : Nat
  offset : Nat

def expand (z : Array UInt8) (p v sentinel w : Nat) : Except String (Nat × Nat) := do
  if v != sentinel then return (v,p)
  if p+w > z.size then throw "Invalid ZIP64 extra field"
  return (getLE z p w,p+w)

def readCentral (a : Array UInt8) (p stop : Nat) : Except String (Central × Nat) := do
  if p+46 > stop || stop > a.size || !sigAt a p centralSig then throw "Headers Error"
  let g := fun k w => getLE a (p+k) w
  let nameEnd := p+46+g 28 2
  let extraEnd := nameEnd+g 30 2
  let next := extraEnd+g 32 2
  if next > stop then throw "Headers Error"
  let xs := fields (a.extract nameEnd extraEnd)
  let z := extra xs 1
  let (size,k) ← expand z 0 (g 24 4) 0xffffffff 8
  let (packed,k) ← expand z k (g 20 4) 0xffffffff 8
  let (offset,k) ← expand z k (g 42 4) 0xffffffff 8
  let (disk,_) ← expand z k (g 34 2) 0xffff 4
  let efs := bitOn (g 8 2) 11
  let name := unicodeText (a.extract (p+46) nameEnd) xs 0x7075 efs
  let comment := unicodeText (a.extract extraEnd next) xs 0x6375 efs
  return (⟨g 5 1,g 6 1,g 8 2,g 10 2,g 12 4,g 16 4,packed,size,name,xs,comment,disk,g 38 4,offset⟩,next)

end Seven.ZipDirectory

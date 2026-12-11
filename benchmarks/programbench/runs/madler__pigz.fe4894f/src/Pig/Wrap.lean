import Pig.Types
namespace Pig.Wrap

open Pig.Types

-- A table entry is the remainder after advancing eight reflected CRC bits.
private def advanceCRC (v : UInt32) : Nat → UInt32
  | 0 => v
  | n + 1 =>
    let top := if v &&& 1 == 0 then 0 else (0xedb88320 : UInt32)
    advanceCRC ((v >>> 1) ^^^ top) n

private def crcTable : Array UInt32 :=
  Array.ofFn (fun i : Fin 256 => advanceCRC i.val.toUInt32 8)

def crcUpdate (old : Nat) (data : ByteArray) : Nat :=
  let seed : UInt32 := old.toUInt32 ^^^ 0xffffffff
  let crc : UInt32 := data.foldl (fun (c : UInt32) (b : UInt8) =>
    let idx := (c.toUInt8 ^^^ b).toFin
    have bound : idx.val < crcTable.size := by
      simpa only [crcTable, Array.size_ofFn] using idx.isLt
    (c >>> 8) ^^^ crcTable[idx.val]'bound) seed
  (crc ^^^ 0xffffffff).toNat

def crc32 := crcUpdate 0

private def reduceAdler (x : UInt32) : UInt32 :=
  if x >= 65521 then x - 65521 else x

def adlerUpdate (old : Nat) (data : ByteArray) : Nat := Id.run do
  let mut lo : UInt32 := old.toUInt32 &&& 0xffff
  let mut hi : UInt32 := old.toUInt32 >>> 16
  for b in data do
    lo := reduceAdler (lo + b.toUInt32)
    hi := reduceAdler (hi + lo)
  return ((hi <<< 16) ||| lo).toNat

def adler32 := adlerUpdate 1

-- Splitting a standard check vector exercises the accumulator convention on
-- both sides of a pipe boundary (in particular, CRC's final complement).
def splitCheck : Bool :=
    crcUpdate (crc32 ⟨#[49,50,51,52]⟩) ⟨#[53,54,55,56,57]⟩ == 0xcbf43926 &&
    adlerUpdate (adler32 ⟨#[49,50,51,52]⟩) ⟨#[53,54,55,56,57]⟩ == 0x091e01de

-- Disk fields take their low w bytes, independently of the machine word size.
private def writeLE (dst : ByteArray) (value : Nat) : Nat → ByteArray
  | 0 => dst
  | w + 1 => writeLE (dst.push value.toUInt8) (value >>> 8) w

private def fields (xs : List (Nat × Nat)) : ByteArray :=
  xs.foldl (fun a p => writeLE a p.2 p.1) ByteArray.empty

private def frame (head payload tail : ByteArray) : ByteArray :=
  let dst := ByteArray.emptyWithCapacity (head.size + payload.size + tail.size)
  ((dst ++ head) ++ payload) ++ tail

private def appendZString (dst : ByteArray) : Option String → ByteArray
  | none => dst
  | some s => (dst ++ s.toUTF8).push 0

private def gzipHead (cfg : Opts)
    (name : Option String) (stamp : Nat) : ByteArray :=
  let flags := (if name.isSome then 8 else 0) + (if cfg.comment.isSome then 16 else 0)
  let xfl := if cfg.level == 1 then 4 else if cfg.level >= 9 then 2 else 0
  let h := fields [(2, 0x8b1f), (1, 8), (1, flags), (4, stamp), (1, xfl), (1, 3)]
  appendZString (appendZString h name) cfg.comment

private def zlibHead (level : Nat) : ByteArray :=
  let flg := if level == 1 then 0x01 else if level >= 9 then 0xda
             else if level >= 6 then 0x5e else 0x9c
  fields [(1, 0x78), (1, flg)]

private def leap (year : Nat) : Bool :=
  year % 4 == 0 && (year % 100 != 0 || year % 400 == 0)

private def yearDay (year day : Nat) : Nat → Nat × Nat
  | 0 => (year, day)
  | n + 1 =>
    let len := if leap year then 366 else 365
    if day < len then (year, day) else yearDay (year + 1) (day - len) n

private def monthDay (month day : Nat) : List Nat → Nat × Nat
  | [] => (month, day + 1)
  | len :: more => if day < len then (month, day + 1) else monthDay (month + 1) (day - len) more

-- UTC in the cleanroom. DOS has a 7-bit year counting from 1980. The
-- reference rounds an odd second up, including 59, without a minute carry.
def dosTime (stamp : Nat) : Nat :=
  if stamp < 315532800 || stamp >= 4354819200 then 0 else
  let (year, day) := yearDay 1980 ((stamp - 315532800) / 86400) 127
  let feb := if leap year then 29 else 28
  let (month, date) := monthDay 1 day [31, feb, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31]
  let d := ((year - 1980) <<< 9) ||| (month <<< 5) ||| date
  let h := stamp / 3600 % 24
  let m := stamp / 60 % 60
  (d <<< 16) ||| (h <<< 11) ||| (m <<< 5) ||| ((stamp % 60 + 1) / 2)

private def max32 : Nat := 0xffffffff

private def zipLocal (name ut : ByteArray) (dt : Nat) : ByteArray :=
  -- Streaming local record: both sizes unknown, ZIP64 placeholders present.
  let sizes := fields [(2, 1), (2, 16), (8, 0), (8, 0)]
  let h := fields [(4, 0x04034b50), (2, 45), (2, 8), (2, 8), (4, dt),
                   (4, 0), (4, max32), (4, max32), (2, name.size), (2, sizes.size + ut.size)]
  ((h ++ name) ++ sizes) ++ ut

private def zipDescriptor (crc csize usize : Nat) : ByteArray :=
  fields [(4, 0x08074b50), (4, crc), (8, csize), (8, usize)]

private def centralSizes (usize csize : Nat) : ByteArray :=
  let u := if usize >= max32 then fields [(8, usize)] else ByteArray.empty
  let c := if csize >= max32 then fields [(8, csize)] else ByteArray.empty
  let data := u ++ c
  if data.isEmpty then data else (fields [(2, 1), (2, data.size)]) ++ data

private def zipCentral (name comment ut : ByteArray) (dt crc csize usize : Nat) : ByteArray :=
  let extra := centralSizes usize csize ++ ut
  let h := fields [(4, 0x02014b50), (2, 0xff2d), (2, 45), (2, 8), (2, 8),
                   (4, dt), (4, crc), (4, min max32 csize), (4, min max32 usize),
                   (2, name.size), (2, extra.size), (2, comment.size), (2, 0),
                   (2, 0), (4, 0), (4, 0)]
  ((h ++ name) ++ extra) ++ comment

private def zipEnd (dirOff dirSize : Nat) : ByteArray :=
  let legacy := fields [(4, 0x06054b50), (2, 0), (2, 0), (2, 1), (2, 1),
                        (4, min max32 dirSize), (4, min max32 dirOff), (2, 0)]
  if dirOff < max32 && dirSize < max32 then legacy else
  let extended := fields [(4, 0x06064b50), (8, 44), (2, 0xff2d), (2, 45), (4, 0), (4, 0),
                          (8, 1), (8, 1), (8, dirSize), (8, dirOff)]
  let locator := fields [(4, 0x07064b50), (4, 0), (8, dirOff + dirSize), (4, 1)]
  (extended ++ locator) ++ legacy

-- Check both sides of the ZIP64 sentinels without a multi-gigabyte allocation.
private theorem zip64Thresholds :
    (centralSizes (max32 - 1) 23).size = 0 ∧
    centralSizes (max32 + 1) 23 = ⟨#[1, 0, 8, 0, 0, 0, 0, 0, 1, 0, 0, 0]⟩ ∧
    centralSizes 23 max32 = ⟨#[1, 0, 8, 0, 255, 255, 255, 255, 0, 0, 0, 0]⟩ ∧
    (centralSizes max32 max32).size = 20 ∧
    (zipEnd (max32 - 1) 86).size = 22 ∧ (zipEnd max32 86).size = 98 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private def stampOf (cfg : Opts) (mtime : Nat) := if cfg.storeTime.getD true then mtime else 0
private def nameOf (cfg : Opts) (file : Option String) := if cfg.storeName.getD true then file.map baseName else none

def checkSeed (cfg : Opts) : Nat := if cfg.format == .zlib then 1 else 0
def updateCheck (cfg : Opts) := if cfg.format == .zlib then adlerUpdate else crcUpdate

private def zipInfo (clockFace : Nat → Nat) (cfg : Opts) (file : Option String) (mtime now : Nat) :
    ByteArray × ByteArray × Nat :=
  let stamp := stampOf cfg mtime
  let name := ((nameOf cfg file).getD cfg.aliasName).toUTF8
  let ut := fields [(2, 0x5455), (2, 5), (1, 1), (4, stamp)]
  (name,ut,dosTime (clockFace (if stamp == 0 then now else stamp)))

def headAt (clockFace : Nat → Nat) (cfg : Opts) (file : Option String) (mtime now : Nat) : ByteArray :=
  match cfg.format with
  | .gzip => gzipHead cfg (nameOf cfg file) (stampOf cfg mtime)
  | .zlib => zlibHead cfg.level
  | .zip =>
    let (name, ut, dt) := zipInfo clockFace cfg file mtime now
    zipLocal name ut dt

def tailAt (clockFace : Nat → Nat) (cfg : Opts) (file : Option String) (mtime now : Nat)
    (sum csize usize : Nat) : ByteArray :=
  match cfg.format with
  | .gzip => fields [(4, sum), (4, usize)]
  | .zlib => fields [(1, sum >>> 24), (1, sum >>> 16), (1, sum >>> 8), (1, sum)]
  | .zip =>
    let (name, ut, dt) := zipInfo clockFace cfg file mtime now
    let desc := zipDescriptor sum csize usize
    let dir := zipCentral name ((cfg.comment.getD "").toUTF8) ut dt sum csize usize
    let dirOff := (zipLocal name ut dt).size + csize + desc.size
    (desc ++ dir) ++ zipEnd dirOff dir.size

def encodeAt (clockFace : Nat → Nat) (cfg : Opts) (input compressed : ByteArray)
    (file : Option String) (mtime now _mode : Nat) : ByteArray :=
  let s := updateCheck cfg (checkSeed cfg) input
  frame (headAt clockFace cfg file mtime now) compressed
    (tailAt clockFace cfg file mtime now s compressed.size input.size)

def encode := encodeAt id
end Pig.Wrap

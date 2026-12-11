import Zox.Types
import LojitaCtx.Posix.Types
namespace Zox.Database
open Zox.Types LojitaCtx.Posix

private def encodeInt (width n : Nat) : Bytes :=
  (List.range width).map fun i => UInt8.ofNat (n >>> (8*i))

private def encodeEntry (e : Entry) : Bytes :=
  let p := bytes e.path
  encodeInt 8 p.length ++ p ++ encodeInt 8 e.rank.toBits.toNat ++ encodeInt 8 e.time

def encode (db : Db) : Bytes :=
  [3,0,0,0] ++ encodeInt 8 db.length ++ db.flatMap encodeEntry

private def cause (s : String) := "could not deserialize database\n\nCaused by:\n    " ++ s
private def readInt (bs : Bytes) (width : Nat) : Except String (Nat × Bytes) := do
  let (nums, rest) := bs.splitAt width
  if nums.length != width then throw (cause "io error: unexpected end of file")
  return (nums.foldr (fun b a => b.toNat + (a <<< 8)) 0, rest)

-- Report the same maximal valid prefix of a UTF-8 scalar as the wire reader.
private def badUtf8Aux (bs : Bytes) (idx : Nat) : Nat → String
  | 0 => "incomplete utf-8 byte sequence from index " ++ toString idx
  | f+1 =>
    match bs with
    | [] => "incomplete utf-8 byte sequence from index " ++ toString idx
    | lead :: tail =>
      let invalid := fun (n : Nat) =>
        "invalid utf-8 sequence of " ++ toString n ++ " bytes from index " ++ toString idx
      if lead < 0x80 then badUtf8Aux tail (idx+1) f else
      if lead < 0xC2 || lead > 0xF4 then invalid 1 else
      let count := if lead < 0xE0 then 1 else if lead < 0xF0 then 2 else 3
      let seq := tail.take count
      let low : UInt8 := if lead == 0xE0 then 0xA0 else if lead == 0xF0 then 0x90 else 0x80
      let high : UInt8 := if lead == 0xED then 0x9F else if lead == 0xF4 then 0x8F else 0xBF
      if seq.head?.any (fun x => x < low || x > high) then invalid 1 else
      match seq.findIdx? (fun x => x < 0x80 || x > 0xBF) with
      | some i => invalid (i+1)
      | none =>
        if seq.length != count then "incomplete utf-8 byte sequence from index " ++ toString idx
        else badUtf8Aux (tail.drop count) (idx+count+1) f

private def readEntry (bs : Bytes) : Except String (Entry × Bytes) := do
  let (size,bs) ← readInt bs 8
  let (path,bs) := bs.splitAt size
  if path.length != size then throw (cause "io error: ")
  let some p := String.fromUTF8? path.toByteArray
    | throw (cause ("string is not valid utf8: " ++ badUtf8Aux path 0 path.length))
  let (bits,bs) ← readInt bs 8
  let (stamp,bs) ← readInt bs 8
  return (⟨p, Float.ofBits bits.toUInt64, stamp⟩,bs)

private def readEntries (bs : Bytes) (rev : Db) : Nat → Except String Db
  | 0 => if bs.isEmpty then .ok rev.reverse else
      .error (cause "Slice had bytes remaining after deserialization")
  | n+1 => do
    let (e,bs) ← readEntry bs
    readEntries bs (e::rev) n

def decode (bs : Bytes) : Except String Db := do
  let .ok (v,bs) := readInt bs 4 | throw "could not deserialize database: corrupted data"
  if v != 3 then throw ("unsupported version (got " ++ toString v ++ ", supports 3)")
  let (n,bs) ← readInt bs 8
  readEntries bs [] n

end Zox.Database

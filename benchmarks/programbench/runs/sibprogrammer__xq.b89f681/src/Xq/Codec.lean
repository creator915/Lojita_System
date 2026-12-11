import Xq.Multibyte
import Xq.Charset
import Xq.XmlLex
import LojitaCtx.Posix.Types
namespace Xq.Codec
open Xq.XmlLex LojitaCtx.Posix

def utf8slow (bs : Bytes) (marker : Char) : String :=
  let a := bs.toArray
  let byte := fun (k : Nat) => (a[k]?.getD 0).toNat
  let rec go : Nat → Nat → String → String
    | 0, _, s => s
    | f+1, i, s =>
      if i >= a.size then s else
      let b := byte i
      if b < 128 then go f (i+1) (s.push (Char.ofNat b)) else
      let n := if b >= 194 && b < 224 then 2 else if b < 240 && b >= 224 then 3 else if b >= 240 && b <= 244 then 4 else 0
      let ds := (List.range (n-1)).map (fun j => byte (i+j+1))
      let x := ds.foldl (fun acc d => acc*64 + (d%64)) (b % (if n == 2 then 32 else if n == 3 then 16 else 8))
      if n == 0 || i+n > a.size || !ds.all (fun d => d >= 128 && d < 192) || (x >= 0xd800 && x <= 0xdfff) ||
        (n == 3 && x < 2048) || (n == 4 && x < 65536) || x > 0x10ffff then go f (i+1) (s.push marker)
      else go f (i+n) (s.push (Char.ofNat x))
  go a.size 0 ""

def utf8 (bs : Bytes) (marker : Char := '�') : String :=
  match String.fromUTF8? bs.toByteArray with
  | some s => s
  | none => utf8slow bs marker

def latinString (bs : Bytes) := String.ofList (bs.map (fun b => Char.ofNat b.toNat))

def utf16 (bs : Bytes) (big : Bool) : String :=
  let a := bs.toArray
  let unitAt := fun (i : Nat) =>
    let b := (a[i]?.getD 0).toNat
    let c := (a[i+1]?.getD 0).toNat
    if big then b*256+c else c*256+b
  let rec go : Nat → Nat → String → String
    | 0, _, acc => acc
    | f+1, i, acc =>
      if i >= a.size then acc else if i+1 >= a.size then acc.push '�' else
      let u := unitAt i
      if u >= 0xd800 && u <= 0xdbff then
        let lo := unitAt (i+2)
        if i+3 < a.size && lo >= 0xdc00 && lo <= 0xdfff then
          go f (i+4) (acc.push (Char.ofNat (0x10000 + (u-0xd800)*1024 + (lo-0xdc00))))
        else go f (i+2) (acc.push '�')
      else go f (i+2) (acc.push (if u >= 0xdc00 && u <= 0xdfff then '�' else Char.ofNat u))
  go a.size 0 ""

def xmlString (bs : Bytes) (strict : Bool) : String := Id.run do
  let hdr := latinString (bs.take 2048)
  if !hdr.contains "<?xml" || !hdr.contains "?>" then return utf8 bs (Char.ofNat 0xfdd0)
  let before := (hdr.splitOn "<?xml").head!
  let pi := ((hdr.drop (before.length + 5)).toString.splitOn "?>").head!
  let enc := (pseudoAttr pi "encoding").toLower
  let pos := before.length + 5 + pi.length + 2
  let head := utf8 (bs.take pos)
  let rest := bs.drop pos
  let k := Xq.Charset.canonical enc strict
  if let some table := Xq.Charset.characters k strict then
    let a := table.toList.toArray
    return head ++ String.ofList (rest.map fun b => if b < 128 then Char.ofNat b.toNat else a[b.toNat-128]?.getD '�')
  if k == "utf-16" && !strict then return head ++ utf8 rest
  if k == "utf-16" || k == "utf-16le" || k == "utf-16be" then return head ++ utf16 rest (k == "utf-16be")
  if ["big5","iso-2022-jp","euc-jp","shift_jis","gbk","gb18030","euc-kr","hz-gb-2312"].contains k then
    if strict && k == "hz-gb-2312" then return head ++ "�"
    return head ++ Xq.Multibyte.decode k rest
  if k == "x-user-defined" then
    return head ++ String.ofList (rest.map fun b => Char.ofNat (if b < 128 then b.toNat else b.toNat+0xf700))
  return utf8 bs (Char.ofNat 0xfdd0)

end Xq.Codec

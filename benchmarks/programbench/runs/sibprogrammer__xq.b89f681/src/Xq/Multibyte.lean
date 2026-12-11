import LojitaCtx.Posix.Types
import Xq.CharMap
namespace Xq.Multibyte
open LojitaCtx.Posix Xq.CharMap

def byte (a : Array UInt8) (i : Nat) := (a[i]?.getD 0).toNat

def between (x l h : Nat) := l <= x && x <= h

def cAt (a : Array Char) (n : Nat) := a[n]?.getD '�'

def part (tab : Array Char) (idx adv : Nat) : String × Nat :=
  (String.singleton (cAt tab idx),adv)

def gbCode (p : Nat) : Nat :=
  if p >= 189000 then min 0x110000 (65536+p-189000)
  else if p >= 39420 then 0xfffd else Id.run do
    let mut l := 0
    let mut h := gbOffsets.size
    for _ in [:gbOffsets.size.log2+1] do
      let m := (l+h)/2
      if m < h && (gbOffsets[m]?.getD (0,0)).1 <= p then l := m+1 else h := m
    let (off,v) := gbOffsets[l-1]?.getD (0,128)
    return v + p - off

def next (enc : String) (a : Array UInt8) (i : Nat) : String × Nat := Id.run do
  let b := byte a i
  let c := byte a (i+1)
  let d := byte a (i+2)
  let e := byte a (i+3)
  if b < 128 then return (String.singleton (Char.ofNat b),1)
  let bad := ("�",1)
  if enc == "shift_jis" then
    if b == 128 then return (String.singleton (Char.ofNat b),1)
    if between b 161 223 then return (String.singleton (Char.ofNat (0xff61+b-161)),1)
    if !between b 129 159 && !between b 224 252 then return bad
    if !between c 64 126 && !between c 128 252 then return bad
    let lead := if b <= 159 then b-129 else b-193
    let trail := if c <= 126 then c-64 else c-65
    return part sj (lead*188+trail) 2
  if enc == "gbk" || enc == "gb18030" then
    if b == 128 then return ("€",1)
    if b == 255 then return bad
    if enc == "gb18030" && between c 48 57 && between d 129 254 && between e 48 57 then
      let v := gbCode ((((b-129)*10+c-48)*126 + d-129)*10+e-48)
      return (String.singleton (if v <= 0x10ffff then Char.ofNat v else '�'),4)
    if !between c 64 126 && !between c 128 254 then return bad
    let trail := if c < 127 then c-64 else c-65
    return part gb ((b-129)*190+trail) 2
  if enc == "big5" then
    if !between b 129 254 || (!between c 64 126 && !between c 161 254) then return bad
    let idx := (b-129)*157 + (if c < 127 then c-64 else c-98)
    let (s,k) := part big idx 2
    if [1133,1164].contains idx then return (s ++ "\u0304",k)
    if [1135,1166].contains idx then return (s ++ "\u030c",k)
    return (s,k)
  if enc == "euc-kr" then
    if !between b 129 254 || (!between c 65 90 && !between c 97 122 && !between c 129 254) then return bad
    let tail := if c <= 90 then c-65 else if c <= 122 then c-71 else c-77
    let p := part kr ((b-129)*178+tail) 2
    if p.1 == "�" && c < 128 then return bad else return p
  if b == 142 && between c 161 223 then return (String.singleton (Char.ofNat (0xff61+c-161)),2)
  if b == 143 && between c 161 254 && between d 161 254 then return part jp2 ((c-161)*94+d-161) 3
  if !between b 161 254 || !between c 161 254 then return bad
  return part jp ((b-161)*94+c-161) 2

def shifted (enc : String) (a : Array UInt8) : String :=
  let rec go : Nat → Nat → Nat → String → String
    | 0, _, _, s => s
    | f+1, i, mode, s =>
      if i >= a.size then s else
      let b := byte a i
      let c := byte a (i+1)
      let d := byte a (i+2)
      if enc == "hz-gb-2312" && b == 126 then
        if c == 123 then go f (i+2) 2 s else if c == 125 then go f (i+2) 0 s
        else if c == 10 then go f (i+2) mode s else go f (i+2) mode (s.push (if c == 126 then '~' else '�'))
      else if enc == "iso-2022-jp" && b == 27 then
        if c == 36 && (d == 64 || d == 66) then go f (i+3) 2 s
        else if c == 36 && d == 40 && byte a (i+3) == 68 then go f (i+4) 4 s
        else if c == 40 && d == 66 then go f (i+3) 0 s
        else if c == 40 && d == 74 then go f (i+3) 1 s
        else if c == 40 && d == 73 then go f (i+3) 3 s
        else go f (i+1) mode (s.push '�')
      else if mode == 2 || mode == 4 then
        if !between b 33 126 || !between c 33 126 then go f (i+1) mode (s.push '�') else
        let ch := if enc == "hz-gb-2312" then cAt gb ((b-1)*190+c+63)
          else cAt (if mode == 4 then jp2 else jp) ((b-33)*94+c-33)
        go f (i+2) mode (s.push ch)
      else
        let ch := if b >= 128 then '�' else if mode == 1 && b == 92 then '¥'
          else if mode == 1 && b == 126 then '‾' else if mode == 3 then Char.ofNat (0xff61+b-33)
          else Char.ofNat b
        go f (i+1) mode (s.push ch)
  go a.size 0 0 ""

def decode (enc : String) (bs : Bytes) : String :=
  let a := bs.toArray
  if enc == "iso-2022-jp" || enc == "hz-gb-2312" then shifted enc a else
  let rec go : Nat → Nat → String → String
    | 0, _, s => s
    | f+1, i, s =>
      if i >= a.size then s else
      let (v,n) := next enc a i
      go f (i+n) (s ++ v)
  go a.size 0 ""

end Xq.Multibyte

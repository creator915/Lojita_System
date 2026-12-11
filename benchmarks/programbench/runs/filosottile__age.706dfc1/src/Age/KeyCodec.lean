import Age.Types
namespace Age.KeyCodec
open Age.Types

private def digit (n : Nat) : Char :=
  Char.ofNat (if n < 10 then 48+n else 87+n)

private def hexChars : Nat → Nat → List Char
  | 0, _ => []
  | w+1, n => digit (n % 16) :: hexChars w (n / 16)

private def escaped (c : Char) : String :=
  let n := c.toNat
  match n with
  | 7 => "\\a" | 8 => "\\b" | 9 => "\\t" | 10 => "\\n" | 11 => "\\v"
  | 12 => "\\f" | 13 => "\\r" | 34 => "\\\"" | 92 => "\\\\"
  | _ =>
    if n < 32 || n == 127 then "\\x" ++ String.ofList (hexChars 2 n).reverse
    else if (n >= 128 && n <= 160) || n == 0xad || n == 0x2028 || n == 0x2029 ||
        n == 0xfeff then "\\u" ++ String.ofList (hexChars 4 n).reverse
    else String.singleton c

def quoted (s : String) : String :=
  "\"" ++ String.join (s.toList.map escaped) ++ "\""

private def alphabet := "qpzry9x8gf2tvdw0s3jn54khce6mua7l".toList

private def polymodStep (chk v : Nat) : Nat :=
  let top := chk >>> 25
  let c := ((chk &&& 0x1ffffff) <<< 5) ^^^ v
  let c := if top &&& 1 != 0 then c ^^^ 0x3b6a57b2 else c
  let c := if top &&& 2 != 0 then c ^^^ 0x26508e6d else c
  let c := if top &&& 4 != 0 then c ^^^ 0x1ea119fa else c
  let c := if top &&& 8 != 0 then c ^^^ 0x3d4233dd else c
  if top &&& 16 != 0 then c ^^^ 0x2a1462b3 else c

private def polymod (hrp : String) (words : List Nat) : Nat :=
  let ns := hrp.toList.map Char.toNat
  let chk := ns.foldl (fun k c => polymodStep k (c >>> 5)) 1
  let chk := ns.foldl (fun k c => polymodStep k (c &&& 31)) (polymodStep chk 0)
  words.foldl polymodStep chk

private def pack5 (d : Data) : List Nat := Id.run do
  let mut acc := 0
  let mut bits := 0
  let mut rev := []
  for b in d do
    acc := (acc <<< 8) ||| b.toNat
    bits := bits + 8
    bits := bits - 5
    rev := (acc >>> bits) :: rev
    acc := acc % (1 <<< bits)
    if bits >= 5 then
      bits := bits - 5
      rev := (acc >>> bits) :: rev
      acc := acc % (1 <<< bits)
  if bits > 0 then rev := (acc <<< (5-bits)) :: rev
  return rev.reverse

private def unpack5 (words : List Nat) : Except String Data := do
  let mut acc := 0
  let mut bits := 0
  let mut rev := []
  for x in words do
    acc := (acc <<< 5) ||| x
    bits := bits + 5
    if bits >= 8 then
      bits := bits - 8
      rev := (acc >>> bits).toUInt8 :: rev
      acc := acc % (1 <<< bits)
  if bits >= 5 || acc != 0 then throw "invalid padding"
  return rev.reverse

def bechEncode (hrp : String) (d : Data) : String :=
  let low := hrp.toLower
  let w := pack5 d
  let k := (List.replicate 6 0).foldl polymodStep (polymod low w) ^^^ 1
  let check := (List.range 6).map (fun i => (k >>> ((5-i)*5)) &&& 31)
  let s := low ++ "1" ++ String.ofList ((w ++ check).map (fun i => alphabet[i]!))
  if hrp == hrp.toUpper then s.toUpper else s

def splitHrp (s : String) : String :=
  String.intercalate "1" ((s.splitOn "1").dropLast)

def bechDecode (s : String) : Except String (String × Data) := do
  if s != s.toUpper && s != s.toLower then throw "mixed case"
  let hrp := splitHrp s
  let pos := hrp.utf8ByteSize
  if pos == 0 || pos+7 > s.utf8ByteSize then
    let p := if !s.contains '1' then "-1" else toString pos
    throw s!"separator '1' at invalid position: pos={p}, len={s.utf8ByteSize}"
  for (c, k) in hrp.toList.zipIdx do
    if c.toNat < 33 || c.toNat > 126 then
      throw s!"invalid character human-readable part: s[{k}]={c.toNat}"
  -- All characters preceding a rejection are valid ASCII, so k is also
  -- its UTF-8 byte offset in the data part, not in the full string.
  let mut ws := []
  for (c, k) in (s.toList.drop (pos+1)).zipIdx do
    let ch := c.toLower
    let i := alphabet.idxOf ch
    if i == 32 then throw s!"invalid character data part: s[{k}]={ch.toNat}"
    ws := i :: ws
  let words := ws.reverse
  let low := hrp.toLower
  if polymod low words != 1 then throw "invalid checksum"
  return (low, ← unpack5 (words.take (words.length-6)))

private def b64Val (b : UInt8) : Option Nat :=
  let n := b.toNat
  if 65 <= n && n <= 90 then some (n-65)
  else if 97 <= n && n <= 122 then some (n-71)
  else if 48 <= n && n <= 57 then some (n+4)
  else if n == 43 then some 62 else if n == 47 then some 63 else none

private def b64bad (i : Nat) := s!"illegal base64 data at input byte {i}"

private def read64 (d : Data) (i offset acc count : Nat) (rev : Data) : Except String Data :=
  match d with
  | [] => if count == 0 then .ok rev.reverse else .error (b64bad offset)
  | b :: rest =>
    if b == 13 || b == 10 then read64 rest (i+1) (if count == 0 then i+1 else offset) acc count rev
    else if b == 61 then
      let tail' := rest.dropWhile (fun c => c == 13 || c == 10)
      let j := i+1+(rest.length-tail'.length)
      if count == 2 then
        match tail' with
        | [] => .error (b64bad j)
        | x :: xs =>
          if x != 61 then .error (b64bad (j-1))
          else if xs.all (fun c => c == 13 || c == 10) then .ok (((acc >>> 4).toUInt8 :: rev).reverse)
          else .error (b64bad (j+1+(xs.takeWhile (fun c => c == 13 || c == 10)).length))
      else if count == 3 then
        if tail'.isEmpty then .ok (((acc >>> 2).toUInt8 :: (acc >>> 10).toUInt8 :: rev).reverse)
        else .error (b64bad j)
      else .error (b64bad i)
    else match b64Val b with
      | none => .error (b64bad i)
      | some n =>
        let val := (acc <<< 6) ||| n
        if count == 3 then
          read64 rest (i+1) (i+1) 0 0 (val.toUInt8 :: (val >>> 8).toUInt8 :: (val >>> 16).toUInt8 :: rev)
        else read64 rest (i+1) offset val (count+1) rev

def decode64 (d : Data) : Except String Data := read64 d 0 0 0 0 []

private def b64char (n : Nat) : UInt8 :=
  (if n < 26 then n+65 else if n < 52 then n+71 else if n < 62 then n-4
    else if n == 62 then 43 else 47).toUInt8

private def write64 : Data → Data → Data
  | [], rev => rev.reverse
  | [a], rev => (61 :: 61 :: b64char ((a.toNat % 4) <<< 4) :: b64char (a.toNat >>> 2) :: rev).reverse
  | [a,b], rev =>
    let n := a.toNat * 256 + b.toNat
    (61 :: b64char ((n % 16) <<< 2) :: b64char ((n >>> 4) % 64) :: b64char (n >>> 10) :: rev).reverse
  | a :: b :: c :: ds, rev =>
    let n := (a.toNat <<< 16) ||| (b.toNat <<< 8) ||| c.toNat
    write64 ds (b64char (n % 64) :: b64char ((n >>> 6) % 64) :: b64char ((n >>> 12) % 64) :: b64char (n >>> 18) :: rev)

def encode64 (d : Data) : String := str (write64 d [])

end Age.KeyCodec

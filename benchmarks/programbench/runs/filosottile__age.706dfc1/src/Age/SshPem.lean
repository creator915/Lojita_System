import Age.Types
namespace Age.SshPem
open Age.Types

-- PEM is ASCII framing around arbitrary binary data. In particular, no
-- lossy byte -> Unicode conversion on the body, key comments, or labels.
private def horizontal (c : UInt8) := c == 32 || c == 9
private def blank (line : Data) := line.all horizontal
private def finishLine : Data → Data
  | 13 :: rest => rest.reverse
  | rev => rev.reverse

private def linesRev : Data → Data → List Data → List Data
  | [], line, acc => finishLine line :: acc
  | 10 :: cs, line, acc => linesRev cs [] (finishLine line :: acc)
  | c :: cs, line, acc => linesRev cs (c :: line) acc

structure Armor where
  label : Data
  lines : List Data

def parse (pem : Data) : Except String Armor := do
  let bad := "invalid private key PEM framing"
  let last :: rev ← pure ((linesRev pem [] []).dropWhile blank) | throw bad
  let first :: body ← pure (rev.reverse.dropWhile blank) | throw bad
  let start := bytes "-----BEGIN "
  let dashes := bytes "-----"
  let label := (first.drop start.length).take (first.length-start.length-5)
  if label.isEmpty || first != start ++ label ++ dashes ||
      last != bytes "-----END " ++ label ++ dashes then throw bad
  return ⟨label, body⟩

private def val64 (c : UInt8) : Except String UInt8 :=
  if c >= 65 && c <= 90 then .ok (c-65)
  else if c >= 97 && c <= 122 then .ok (c-97+26)
  else if c >= 48 && c <= 57 then .ok (c-48+52)
  else if c == 43 then .ok 62
  else if c == 47 then .ok 63
  else .error "invalid base64 byte"

-- Validate the last quantum as well as the alphabet: padding can occur
-- only at the end and the bits it discards must be zero.
private def decode : Data → Data → Except String Data
  | [], rev => .ok rev.reverse
  | a :: b :: c :: d :: more, rev => do
    let x ← val64 a
    let y ← val64 b
    let u := (x <<< 2) ||| (y >>> 4)
    if c == 61 then
      if d != 61 || !more.isEmpty || (y &&& 15) != 0 then throw "invalid base64 padding"
      return (u :: rev).reverse
    let z ← val64 c
    let v := (y <<< 4) ||| (z >>> 2)
    if d == 61 then
      if !more.isEmpty || (z &&& 3) != 0 then throw "invalid base64 padding"
      return (v :: u :: rev).reverse
    let w ← val64 d
    decode more (((z <<< 6) ||| w) :: v :: u :: rev)
  | _, _ => .error "truncated base64"

def bodyBytes (lines : List Data) : Except String Data := do
  let mut rev := []
  for line in lines do
    for c in line do
      if !horizontal c then rev := c :: rev
  if rev.isEmpty then throw "empty private key PEM body"
  decode rev.reverse []

private def digit (i : UInt8) : UInt8 :=
  if i < 26 then i+65 else if i < 52 then i-26+97
  else if i < 62 then i-52+48 else if i == 62 then 43 else 47

private def encode : Data → Data → Data
  | [], acc => acc.reverse
  | [a], acc => (61 :: 61 :: digit ((a &&& 3) <<< 4) :: digit (a >>> 2) :: acc).reverse
  | [a,b], acc => (61 :: digit ((b &&& 15) <<< 2) :: digit (((a &&& 3) <<< 4) ||| (b >>> 4)) ::
      digit (a >>> 2) :: acc).reverse
  | a :: b :: c :: more, acc =>
    encode more (digit (c &&& 63) :: digit (((b &&& 15) <<< 2) ||| (c >>> 6)) ::
      digit (((a &&& 3) <<< 4) ||| (b >>> 4)) :: digit (a >>> 2) :: acc)

private def wrapped (data : Data) : Data := Id.run do
  let mut col := 0
  let mut rev := []
  for c in encode data [] do
    rev := c :: rev
    col := col+1
    if col == 64 then
      rev := 10 :: rev
      col := 0
  if col != 0 then rev := 10 :: rev
  return rev.reverse

def render (label data : Data) : Data :=
  bytes "-----BEGIN " ++ label ++ bytes "-----\n" ++ wrapped data ++
    bytes "-----END " ++ label ++ bytes "-----\n"

end Age.SshPem

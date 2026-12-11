import LojitaCtx.Posix.Types
namespace Hush.Raw
open LojitaCtx.Posix

-- Preserve non-UTF-8 octets across POSIX calls and Hush byte-string operations.
-- Ordinary valid UTF-8 uses Lean's native representation throughout.
def mark (x : UInt8) := Char.ofNat (0xF0000 + x.toNat)
def marked (c : Char) := c.toNat >= 0xF0080 && c.toNat <= 0xF00FF

def encode (s : String) : Bytes :=
  if !s.toList.any marked then s.toUTF8.data.toList else
    s.toList.flatMap fun c => if marked c then [(c.toNat - 0xF0000).toUInt8]
      else (String.singleton c).toUTF8.data.toList

private def scan : Nat → Bytes → List Char → String
  | 0, _, cs => String.ofList cs.reverse
  | _, [], cs => String.ofList cs.reverse
  | fuel+1, b::bs, cs =>
    let width := if b < 128 then 1 else if b < 224 then 2 else if b < 240 then 3 else 4
    if b < 128 then scan fuel bs (Char.ofNat b.toNat :: cs) else
      let part := b :: bs.take (width-1)
      match String.fromUTF8? part.toByteArray with
      | some ch => scan fuel (bs.drop (width-1)) ((ch.toList.headD '�')::cs)
      | none => scan fuel bs (mark b :: cs)

def decode (bs : Bytes) : String :=
  match String.fromUTF8? bs.toByteArray with
  | some s => s
  | none => scan bs.length bs []

private def markedLen (c : Char) (cs : List Char) : Nat × Bool := Id.run do
  let x := c.toNat % 256
  let n := if x >= 194 && x < 224 then 2 else if x >= 224 && x < 240 then 3 else if x >= 240 && x <= 244 then 4 else 1
  let mut used := 1
  for ch in cs.take (n-1) do
    let d := ch.toNat % 256
    if !marked ch || d < 128 || d >= 192 then return (used,false)
    if used == 1 && ((x == 224 && d < 160) || (x == 237 && d >= 160) || (x == 240 && d < 144) || (x == 244 && d >= 144)) then return (1,false)
    used := used + 1
  return (used, used < n)

private def repair : Nat → List Char → List Char → String
  | 0, _, acc | _, [], acc => String.ofList acc.reverse
  | k+1, c::cs, acc => if marked c then
      repair k (cs.drop ((markedLen c cs).1 - 1)) ('�'::acc)
    else repair k cs (c::acc)

def lossy (s : String) : String :=
  let cs := s.toList
  if cs.any marked then repair cs.length cs [] else s

def utf8Issue (s : String) : Option String :=
  let cs := s.toList
  let pre := cs.takeWhile fun c => !marked c
  match cs.drop pre.length with
  | [] => none
  | c::tail =>
    let (n,incomplete) := markedLen c tail
    let pos := toString (String.ofList pre).utf8ByteSize
    some (if incomplete then "incomplete utf-8 byte sequence from index " ++ pos
      else "invalid utf-8 sequence of " ++ toString n ++ " bytes from index " ++ pos)

private def splitLoop (sep : Bytes) : Nat → Bytes → Bytes → List Bytes → List Bytes
  | 0, _, rev, acc | _, [], rev, acc => (rev.reverse :: acc).reverse
  | k+1, bs@(x :: xs), rev, acc =>
    if sep.isPrefixOf bs then splitLoop sep k (bs.drop sep.length) [] (rev.reverse::acc)
    else splitLoop sep k xs (x::rev) acc

def split (bs sep : Bytes) : List Bytes :=
  if sep.isEmpty then [] :: (bs.map fun x => [x]) ++ [[]] else splitLoop sep bs.length bs [] []

def hex (n : Nat) : String :=
  String.ofList ((Nat.toDigits 16 n).map Char.toLower)

def escape (s : String) : String :=
  String.join ((lossy s).toList.map fun c =>
    match c with
    | '\x00' => "\\0" | '\n' => "\\n" | '\r' => "\\r" | '\t' => "\\t"
    | '\\' => "\\\\" | '\'' => "\\'" | '"' => "\\\""
    | _ => if c.toNat < 32 || (c.toNat >= 127 && c.toNat <= 160) || c.toNat == 173
      then "\\u{" ++ hex c.toNat ++ "}" else String.singleton c)

end Hush.Raw

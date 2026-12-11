import Cheat.Types
import LojitaCtx.Posix.Types
namespace Cheat.Encoding
open Cheat.Types LojitaCtx.Posix

private def printable (c : Nat) : Bool :=
  c == 9 || c == 10 || c == 13 || (32 <= c && c < 127) || c == 133 ||
  (160 <= c && c < 0xd800) || (0xe000 <= c && c <= 0xfffd) || (0x10000 <= c && c <= 0x10ffff)

private def pushChar (c : Nat) (acc : List Char) : Except String (List Char) :=
  if printable c then .ok (Char.ofNat c :: acc) else .error "control characters are not allowed"
private def unit16 (little : Bool) (a b : UInt8) :=
  if little then 256*b.toNat + a.toNat else 256*a.toNat + b.toNat

private def from16 (little : Bool) (acc : List Char) : Bytes → Except String String
  | [] => .ok (String.ofList acc.reverse)
  | [_] => .error "incomplete UTF-16 character"
  | a :: b :: more => do
    let n := unit16 little a b
    if n >= 0xdc00 && n < 0xe000 then throw "unexpected low surrogate area"
    if n >= 0xd800 && n < 0xdc00 then
      match more with
      | x :: y :: rest =>
        let low := unit16 little x y
        if low < 0xdc00 || low >= 0xe000 then throw "expected low surrogate area"
        from16 little (← pushChar (0x10000 + (n-0xd800)*1024 + (low-0xdc00)) acc) rest
      | _ => throw "incomplete UTF-16 surrogate pair"
    else from16 little (← pushChar n acc) more

private def from8 : Nat → Bytes → List Char → Except String String
  | _, [], acc => .ok (String.ofList acc.reverse)
  | 0, _ :: _, _ => .error "incomplete UTF-8 octet sequence"
  | n+1, b :: more, acc => do
    let h := b.toNat
    if h < 128 then return ← from8 n more (← pushChar h acc)
    let len := if 192 ≤ h && h < 224 then 2 else if 224 ≤ h && h < 240 then 3 else if 240 ≤ h && h < 248 then 4 else 0
    if len == 0 then throw "invalid leading UTF-8 octet"
    let cs := more.take (len-1)
    if cs.length < len-1 then throw "incomplete UTF-8 octet sequence"
    if cs.any (fun x => x.toNat < 128 || x.toNat >= 192) then throw "invalid trailing UTF-8 octet"
    let v := cs.foldl (fun a x => 64*a + (x.toNat % 64)) (h % (2^(7-len)))
    if v < (if len == 2 then 128 else if len == 3 then 2048 else 65536) then
      throw "invalid length of a UTF-8 sequence"
    if (v >= 0xd800 && v <= 0xdfff) || v > 0x10ffff then throw "invalid Unicode character"
    from8 n (more.drop (len-1)) (← pushChar v acc)

/-- Validate YAML's input character repertoire, with BOM-selected UTF-16.
    Ordinary UTF-8 data takes the native validated fast path. -/
def yamlText (bs : Bytes) : Except String String := do
  let utf8 : Except String String :=
    match String.fromUTF8? bs.toByteArray with
    | some txt => if !txt.toList.all (fun (c : Char) => printable c.toNat) then .error "control characters are not allowed" else .ok txt
    | none => from8 bs.length bs []
  let s : String ← match bs with
    | a :: b :: rest => if a == 255 && b == 254 then from16 true [] rest
                        else if a == 254 && b == 255 then from16 false [] rest else utf8
    | _ => utf8
  let s := if s.startsWith (String.singleton (Char.ofNat 0xfeff)) then (s.drop 1).toString else s
  if s.toList.any (fun (c : Char) => 0xF0000 ≤ c.toNat && c.toNat ≤ 0xF0100) then return str s.toUTF8.data.toList
  return s

end Cheat.Encoding

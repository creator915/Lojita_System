import LojitaCtx.Posix.Types
namespace Rich.Text
open LojitaCtx.Posix

private def err {α : Type} (msg : String) : Except String α := .error ("yaml: " ++ msg)

private def printable (u : Nat) : Bool :=
  u == 9 || u == 10 || u == 13 || u == 0x85 || (u ≥ 32 && u ≤ 0x7e) ||
  (u ≥ 0xa0 && u ≤ 0xd7ff) || (u ≥ 0xe000 && u ≤ 0xfffd) || (u ≥ 0x10000 && u ≤ 0x10ffff)

private def word (le : Bool) (a b : UInt8) :=
  if le then a.toNat + 256*b.toNat else 256*a.toNat + b.toNat

private def utf16 (le : Bool) : Bytes → List Char → Except String String
  | [], rev => .ok (.ofList rev.reverse)
  | [_], _ => err "incomplete UTF-16 character"
  | a::b::rest, rev =>
    let c := word le a b
    if c ≥ 0xdc00 && c < 0xe000 then err "unexpected low surrogate area"
    else if c ≥ 0xd800 && c < 0xdc00 then
      match rest with
      | d::e::t =>
        let l := word le d e
        if l < 0xdc00 || l ≥ 0xe000 then err "expected low surrogate area"
        else utf16 le t (Char.ofNat (65536 + (c-0xd800)*1024 + (l-0xdc00)) :: rev)
      | _ => err "incomplete UTF-16 surrogate pair"
    else if !printable c then err "control characters are not allowed"
    else utf16 le rest (Char.ofNat c :: rev)

private def utf8Error (a : Array UInt8) : Nat → Nat → String
  | 0, _ => "invalid Unicode character"
  | n+1, i => Id.run do
    let some b := a[i]? | return "incomplete UTF-8 octet sequence"
    let lead := b.toNat
    let (w,low,start) :=
      if lead < 128 then (1,0,lead)
      else if lead ≥ 0xc0 && lead < 0xe0 then (2,0x80,lead%32)
      else if lead ≥ 0xe0 && lead < 0xf0 then (3,0x800,lead%16)
      else if lead ≥ 0xf0 && lead < 0xf8 then (4,0x10000,lead%8)
      else (0,0,0)
    if w == 0 then return "invalid leading UTF-8 octet"
    if a.size < i+w then return "incomplete UTF-8 octet sequence"
    let mut u := start
    for j in [i+1:i+w] do
      let v := (a[j]?.getD 0).toNat
      if v < 0x80 || v ≥ 0xc0 then return "invalid trailing UTF-8 octet"
      u := u*64+v%64
    if u < low then return "invalid length of a UTF-8 sequence"
    if u ≥ 0x110000 || (u ≥ 0xd800 && u < 0xe000) then return "invalid Unicode character"
    if !printable u then return "control characters are not allowed"
    return utf8Error a n (i+w)

/-- Decode the YAML reader's Unicode stream, keeping format errors separate
    from filesystem errors. Bare input is UTF-8; a UTF-16 BOM selects byte order. -/
def yaml (data : Bytes) : Except String String :=
  match data with
  | 255::254::bs => utf16 true bs []
  | 254::255::bs => utf16 false bs []
  | bs =>
    match String.fromUTF8? bs.toByteArray with
    | none => err (utf8Error bs.toArray (bs.length+1) 0)
    | some s => if s.toList.all (fun c => printable c.toNat) then .ok s else err "control characters are not allowed"

end Rich.Text

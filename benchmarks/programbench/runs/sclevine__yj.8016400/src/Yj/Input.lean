import Yj.Cli
import Yj.Types
namespace Yj.Input
open Yj.Cli Yj.Types

def fmtName (fmt : Char) : String := match fmt with
  | 'y' => "YAML" | 't' => "TOML" | 'c' => "HCL" | _ => "JSON"

def utf16Aux (le : Bool) (hi : Option Nat) (acc : List Char) : List UInt8 → Except String String
  | [] => if hi.isSome then .error "incomplete UTF-16 surrogate pair" else .ok (String.ofList acc.reverse)
  | [_] => .error "incomplete UTF-16 character"
  | a :: b :: rest => do
    let w := if le then a.toNat + 256*b.toNat else 256*a.toNat + b.toNat
    if let some h := hi then
      if w < 0xdc00 || w > 0xdfff then throw "expected low surrogate area"
      let cp := 0x10000 + (h-0xd800)*1024 + (w-0xdc00)
      utf16Aux le none (Char.ofNat cp :: acc) rest
    else if w >= 0xd800 && w < 0xdc00 then utf16Aux le (some w) acc rest
    else if w >= 0xdc00 && w < 0xe000 then throw "unexpected low surrogate area"
    else utf16Aux le none (Char.ofNat w :: acc) rest

def yamlChar (c : Char) : Bool :=
  let n := c.toNat
  n == 9 || n == 10 || n == 13 || n == 133 || (n >= 32 && n < 127) ||
    (n >= 160 && n != 65534 && n != 65535)

def decode (fmt : Char) (b : ByteArray) : Except String String := do
  let bom := b.size >= 2 && (b[0]! == 0xff || b[0]! == 0xfe) && b[0]!.toNat+b[1]!.toNat == 509
  let s ← if fmt == 'y' && bom then
      match utf16Aux (b[0]! == 0xff) none [] (b.data.toList.drop 2) with
      | .ok s => pure s | .error e => throw ("Error parsing YAML: yaml: " ++ e)
    else match String.fromUTF8? b with
      | some s => pure s
      | none => throw ("Error parsing " ++ fmtName fmt ++ ": " ++
          (if fmt == 'y' || fmt == 'j' then "yaml: invalid leading UTF-8 octet" else "invalid UTF-8"))
  let s := if (fmt == 'y' || fmt == 't') && s.startsWith "\uFEFF" then (s.drop 1).toString else s
  if fmt == 'y' then
    if !s.toList.all yamlChar then throw "Error parsing YAML: yaml: control characters are not allowed"
    return ((s.replace "\r\n" "\n").replace "\r" "\n").replace "\u0085" "\n"
  return s

end Yj.Input

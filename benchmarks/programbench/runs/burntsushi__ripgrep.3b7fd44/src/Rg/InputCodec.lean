import Rg.Types
import LojitaCtx.Posix.Types
namespace Rg.InputCodec
open Rg.Types LojitaCtx.Posix

inductive Encoding where
  | auto | raw | utf8 | utf16le | utf16be | western
  deriving Inhabited

def encoding? (name : String) : Option Encoding :=
  match name.trimAscii.toString.toLower with
  | "auto" => some .auto
  | "none" => some .raw
  | "utf-8" | "utf8" | "unicode-1-1-utf-8" => some .utf8
  | "utf-16" | "utf-16le" | "unicode" | "ucs-2" | "csunicode" | "unicodefeff" => some .utf16le
  | "utf-16be" | "unicodefffe" => some .utf16be
  | "windows-1252" | "cp1252" | "iso-8859-1" | "iso8859-1" | "iso88591"
  | "latin1" | "l1" | "ascii" | "us-ascii" | "iso_8859-1" | "ibm819" | "cp819"
  | "csisolatin1" | "iso-ir-100" | "iso_8859-1:1987" | "ansi_x3.4-1968" | "x-cp1252" => some .western
  | _ => none

def selected (o : Opts) : Encoding :=
  match o.pick ["encoding","no-encoding"] with
  | some ("encoding", s) => (encoding? s).getD .auto
  | some _ => .raw
  | none => .auto

def validate (o : Opts) : Except String Unit :=
  match (o.all "encoding").find? (fun s => (encoding? s).isNone) with
  | none => .ok ()
  | some s => .error ("rg: error parsing flag --encoding: grep config error: unknown encoding: " ++ s ++ "\n")

-- Append a Unicode scalar to a reversed UTF-8 output buffer.
def push (n : Nat) (rev : Bytes) : Bytes :=
  let tailByte (x : Nat) := (128 + x % 64).toUInt8
  if n < 128 then n.toUInt8 :: rev
  else if n < 2048 then tailByte n :: (192 + n / 64).toUInt8 :: rev
  else if n < 65536 then tailByte n :: tailByte (n / 64) :: (224 + n / 4096).toUInt8 :: rev
  else tailByte n :: tailByte (n / 64) :: tailByte (n / 4096) :: (240 + n / 262144).toUInt8 :: rev

private def flushHigh (pending : Option Nat) (rev : Bytes) : Bytes :=
  if pending.isSome then push 0xFFFD rev else rev

private def utf16Loop (little : Bool) (pending : Option Nat) (rev : Bytes) : Bytes → Bytes
  | [] => (flushHigh pending rev).reverse
  | [_] => (push 0xFFFD (flushHigh pending rev)).reverse
  | a :: b' :: rest =>
    let u := if little then a.toNat + 256 * b'.toNat else 256 * a.toNat + b'.toNat
    if 0xD800 ≤ u && u < 0xDC00 then utf16Loop little (some u) (flushHigh pending rev) rest
    else if 0xDC00 ≤ u && u < 0xE000 then
      let scalar := pending.elim 0xFFFD (fun hi => 0x10000 + (hi - 0xD800) * 1024 + (u - 0xDC00))
      utf16Loop little none (push scalar rev) rest
    else utf16Loop little none (push u (flushHigh pending rev)) rest

private def cp1252 : Array Nat := #[
  0x20AC,0x81,0x201A,0x192,0x201E,0x2026,0x2020,0x2021,0x2C6,0x2030,0x160,0x2039,0x152,0x8D,0x17D,0x8F,
  0x90,0x2018,0x2019,0x201C,0x201D,0x2022,0x2013,0x2014,0x2DC,0x2122,0x161,0x203A,0x153,0x9D,0x17E,0x178]

private def western (xs : Bytes) : Bytes :=
  (xs.foldl (fun rev x =>
    let n := x.toNat
    push (if n >= 128 && n < 160 then cp1252[n - 128]?.getD n else n) rev) []).reverse

def decode (o : Opts) (data : Bytes) : Bytes :=
  match selected o with
  | .raw => data
  | enc => match data with
    | 0xFF :: 0xFE :: rest => utf16Loop true none [] rest
    | 0xFE :: 0xFF :: rest => utf16Loop false none [] rest
    | 0xEF :: 0xBB :: 0xBF :: rest => rest
    | _ => match enc with
      | .utf16le => utf16Loop true none [] data
      | .utf16be => utf16Loop false none [] data
      | .western => western data
      | _ => data

end Rg.InputCodec

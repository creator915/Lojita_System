import Hx.Types
namespace Hx.Arrays

open Hx.Types

private structure Layout where
  firstLine : Nat → String
  lastLine : String
  suffix : String := ""
  sep : String := ", "
  keepLastSep : Bool := false

private def layout (cfg : Config) : Layout :=
  match cfg.arrayFmt with
  | some "c" => { firstLine := fun n => "unsigned char ARRAY[" ++ toString n ++ "] = {", lastLine := "};" }
  | some "g" => { firstLine := fun n => "a := [" ++ toString n ++ "]byte{", lastLine := "}", keepLastSep := true }
  | some "p" => { firstLine := fun _ => "a = [", lastLine := "]" }
  | some "k" => { firstLine := fun _ => "val a = byteArrayOf(", lastLine := ")" }
  | some "j" => { firstLine := fun _ => "byte[] a = new byte[]{", lastLine := "};" }
  | some "s" => { firstLine := fun _ => "let a: [UInt8] = [", lastLine := "]" }
  | some "f" => { firstLine := fun _ => "let a = [|", lastLine := "|]", suffix := "uy", sep := "; " }
  | _ => { firstLine := fun n => "let ARRAY: [u8; " ++ toString n ++ "] = [", lastLine := "];" }

private def indent := "\n    "

def header (cfg : Config) (total : Nat) : String :=
  (layout cfg).firstLine total ++ indent

def trailer (cfg : Config) : String :=
  "\n" ++ (layout cfg).lastLine ++ "\n"

private def hexDigit (n : Nat) : Char :=
  Char.ofNat (if n < 10 then '0'.toNat + n else 'a'.toNat + (n - 10))

-- left counts all remaining bytes, including the current one, not just this block.
private def emit (s : Layout) (width : Nat) : List UInt8 → Nat → Nat → String → String
  | [], _, _, out => out
  | b :: bs, left, used, out =>
    let n := b.toNat
    let out := (out ++ "0x").push (hexDigit (n / 16))
    let out := (out.push (hexDigit (n % 16))) ++ s.suffix
    let left := left - 1
    let out := if s.keepLastSep || left != 0 then out ++ s.sep else out
    let used := used + 1
    if used == width then emit s width bs left 0 (out ++ indent)
    else emit s width bs left used out

-- Byte offset in the entire truncated input; chunk boundaries need not align with rows.
def renderBlock (cfg : Config) (total offset : Nat) (chunk : List UInt8) : String :=
  let width := max 1 cfg.cols
  emit (layout cfg) width chunk (total - offset) (offset % width) ""

def render (cfg : Config) (data : List UInt8) : String :=
  let total := data.length
  let body := emit (layout cfg) (max 1 cfg.cols) data total 0 (header cfg total)
  body ++ trailer cfg

end Hx.Arrays

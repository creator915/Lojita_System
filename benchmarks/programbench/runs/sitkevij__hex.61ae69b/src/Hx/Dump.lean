import Hx.Types
namespace Hx.Dump

private def digits (base width n : Nat) (upper : Bool) : String :=
  let ds := Nat.toDigits base n
  let cased := ds.map (if upper then Char.toUpper else Char.toLower)
  String.ofList (List.replicate (width - ds.length) '0' ++ cased)

def row (cfg : Hx.Types.Config) (colored : Bool) (offset : Nat) (xs : List UInt8) : String := Id.run do
  let (base, width, tag) := match cfg.fmt with
    | "o" => (8, 4, "0o")
    | "b" => (2, 8, "0b")
    | _   => (16, 2, "0x")
  let tag := if cfg.prefixOn then tag else ""
  let upper := cfg.fmt == "X"
  let mut fields := "0x" ++ digits 16 6 offset false ++ ": "
  let mut gutter := ""
  for b in xs do
    let n := b.toNat
    let cell := tag ++ digits base width n upper
    let glyph := if 32 ≤ n && n < 127 then Char.ofNat n else '.'
    if colored then
      let sgr := "\x1b[38;5;" ++ toString (if n == 0 then 22 else n) ++ "m"
      fields := fields ++ sgr ++ cell ++ "\x1b[0m "
      gutter := (gutter ++ sgr).push glyph ++ "\x1b[0m"
    else
      fields := fields ++ cell ++ " "
      gutter := gutter.push glyph
  -- Each absent column occupies five spaces regardless of numeric format.
  let pad := String.ofList (List.replicate (5 * (cfg.cols - xs.length)) ' ')
  return fields ++ pad ++ gutter ++ "\n"

def footer (n : Nat) : String := "   bytes: " ++ toString n ++ "\n"

def render (cfg : Hx.Types.Config) (colored : Bool) (data : List UInt8) : String :=
  let cols := max 1 cfg.cols
  let rec loop : List UInt8 → Nat → List UInt8 → Nat → String → String
    | [], off, rev, count, out =>
      -- The pending row is emitted even when the last byte filled a row.
      out ++ row cfg colored off rev.reverse ++ footer (off + count)
    | b :: bs, off, rev, count, out =>
      let rev := b :: rev
      let count := count + 1
      if count == cols then
        loop bs (off + count) [] 0 (out ++ row cfg colored off rev.reverse)
      else
        loop bs off rev count out
  loop data 0 [] 0 ""

end Hx.Dump

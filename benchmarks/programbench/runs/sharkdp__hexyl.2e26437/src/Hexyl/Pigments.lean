import Hexyl.Types
namespace Hexyl.Pigments
open Hexyl.Types

private inductive ByteKind where
  | nul | space | printable | control | nonAscii

private def kind (n : Nat) : ByteKind :=
  if n = 0 then .nul
  else if 0x80 ≤ n then .nonAscii
  else if 0x20 < n ∧ n < 0x7f then .printable
  -- Vertical tab (0x0b) is displayed as a control, not as whitespace.
  else if n = 0x20 ∨ n = 9 ∨ n = 10 ∨ n = 12 ∨ n = 13 then .space
  else .control

private def literal (n : Nat) : String := String.singleton (Char.ofNat n)

private def tabulate (f : Nat → String) : Array String :=
  ((List.range 256).map f).toArray

private def defaultChars : Array String := tabulate fun n =>
  match kind n with
  | .nul       => "⋄"
  | .space     => if n = 0x20 then " " else "_"
  | .printable => literal n
  | .control   => "•"
  | .nonAscii  => "×"

private def asciiChars : Array String := tabulate fun n =>
  if 0x20 ≤ n ∧ n < 0x7f then literal n else "."

-- Bits 0..7 occupy a 2-column by 4-row grid in row-major order.
-- In Unicode the associated dot bit indices are 0,3,1,4,2,5,6,7.
private def brailleDots (n : Nat) : Nat :=
  n % 2 + (n / 2 % 2) * 8 + (n / 4 % 2) * 2 + (n / 8 % 2) * 16 +
  (n / 16 % 2) * 4 + (n / 32) * 32

private def brailleChars : Array String := tabulate fun n =>
  if 0x20 ≤ n ∧ n < 0x7f then literal n else
    match n with
    | 0  => "⋄"
    | 9  => "→"
    | 10 => "↵"
    | 13 => "←"
    | _  => literal (0x2800 + brailleDots n)

-- One measured row per high nibble. Index by code point, not UTF-8 offset.
private def codePage (rows : List String) : Array String :=
  ((String.join rows).toList.map String.singleton).toArray

private def cp1047 : Array String :=
  codePage [
    "................",
    "................",
    "................",
    "................",
    " .........$.<(+|",
    "&.........!$*);.",
    "-/.........,%_>?",
    "..........:#@'=.",
    ".abcdefghi.{.(+.",
    ".jklmnopqr.}.)..",
    ".~stuvwxyz......",
    "..........[]...-",
    "{ABCDEFGHI......",
    "}JKLMNOPQR......",
    "..STUVWXYZ......",
    "0123456789......"
  ]

private def cp437 : Array String :=
  codePage [
    "⋄☺☻♥♦♣♠•◘○◙♂♀♪♫☼",
    "►◄↕‼¶§▬↨↑↓→←∟↔▲▼",
    " !\"#$%&'()*+,-./",
    "0123456789:;<=>?",
    "@ABCDEFGHIJKLMNO",
    "PQRSTUVWXYZ[\\]^_",
    "`abcdefghijklmno",
    "pqrstuvwxyz{|}~⌂",
    "ÇüéâäàåçêëèïîìÄÅ",
    "ÉæÆôöòûùÿÖÜ¢£¥₧ƒ",
    "áíóúñÑªº¿⌐¬½¼¡«»",
    "░▒▓│┤╡╢╖╕╣║╗╝╜╛┐",
    "└┴┬├─┼╞╟╚╔╩╦╠═╬╧",
    "╨╤╥╙╘╒╓╫╪┘┌█▄▌▐▀",
    "αßΓπΣσµτΦΘΩδ∞φε∩",
    "≡±≥≤⌠⌡÷≈°∙·√ⁿ²■ﬀ"
  ]

/-- A single displayed character. Layout and coloring do not affect this lookup. -/
def glyph (f : Format) (b : UInt8) : String :=
  let chars := match f.table with
    | "ascii" => asciiChars
    | "braille" => brailleChars
    | "codepage-1047" | "cp1047" => cp1047
    | "codepage-437" | "cp437" => cp437
    | _ => defaultChars
  chars.getD b.toNat "."

private def pad3 (n : Nat) : String :=
  (if n < 10 then "00" else if n < 100 then "0" else "") ++ toString n

private def rgb (r g b : Nat) : String :=
  "\x1b[38;2;" ++ pad3 r ++ ";" ++ pad3 g ++ ";" ++ pad3 b ++ "m"

-- Fixed-point interpolation. Keep decreasing channels in the numerator so
-- division floors the final value, not the amount subtracted from it.
private def gradient : Array String := tabulate fun n =>
  if n = 0 then rgb 100 100 100
  else if n < 32 then
    rgb ((255 * 31 - 127 * (n - 1)) / 31) 0 255
  else if n < 127 then
    let d := 127 * (n - 32)
    rgb 0 ((128 * 95 + d) / 95) ((255 * 95 - d) / 95)
  else if n = 127 then rgb 64 128 0
  else
    -- Red → yellow → white; the turning point is 66% of the range.
    let t := 25 * (n - 128)
    if t < 2112 then rgb 255 (255 * t / 2112) 0
    else rgb 255 255 (255 * (t - 2112) / 1088)

/-- Full ANSI foreground prefix for a byte, independent of the character table. -/
def ink (f : Format) (b : UInt8) : String :=
  if !f.colored then ""
  else if f.scheme == "gradient" then gradient.getD b.toNat ""
  else match kind b.toNat with
    | .nul       => f.nullColor
    | .space     => f.spaceColor
    | .printable => f.printableColor
    | .control   => f.otherColor
    | .nonAscii  => f.nonAsciiColor

/-- The reference legend uses the default byte categories even in plain mode
    and under the gradient scheme. Each reset follows its line's newline. -/
def colorTable (f : Format) : String :=
  let line := fun (color label : String) => color ++ label ++ "\n\x1b[39m"
  "hexyl color reference:\n\n" ++
    line f.nullColor "⋄ NULL bytes (0x00)" ++
    line f.printableColor "a ASCII printable characters (0x20 - 0x7E)" ++
    line f.spaceColor "_ ASCII whitespace (0x09 - 0x0D, 0x20)" ++
    line f.otherColor "• ASCII control characters (except NULL and whitespace)" ++
    line f.nonAsciiColor "× Non-ASCII bytes (0x80 - 0xFF)"

end Hexyl.Pigments

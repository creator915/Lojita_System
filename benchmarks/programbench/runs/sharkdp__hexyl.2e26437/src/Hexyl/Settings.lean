import Hexyl.Types
namespace Hexyl.Settings

open Hexyl.Types

/-- Terminal observations used to resolve defaults; pure layout never reads the environment. -/
structure Display where
  width : Nat := 80
  tty : Bool := false
  env : List (String × String) := []
  deriving Inhabited

def var? (d : Display) (key : String) : Option String :=
  (d.env.find? fun kv => kv.1 == key).map Prod.snd

private def nibble (c : Char) : Option Nat :=
  let n := c.toNat
  if n >= 48 && n <= 57 then some (n-48)
  else if n >= 97 && n <= 102 then some (n-87)
  else none

private def rgb? (s : String) : Option String := do
  let ['#', r, rr, g, gg, b, bb] := s.toList | none
  let pair := fun x y => do pure (16 * (← nibble x) + (← nibble y))
  let channel := fun (n : Nat) => (if n < 10 then "00" else if n < 100 then "0" else "") ++ toString n
  return "\x1b[38;2;" ++ channel (← pair r rr) ++ ";" ++ channel (← pair g gg) ++ ";" ++ channel (← pair b bb) ++ "m"

def color? (name : String) : Option String :=
  let s := name.toLower
  if s.startsWith "#" then rgb? s
  else
    let bright := s.startsWith "bright "
    let col := if bright then (s.drop 7).toString else s
    let names := ["black", "red", "green", "yellow", "blue", "magenta", "cyan", "white"]
    let i := names.idxOf col
    if i < names.length then some ("\x1b[" ++ toString ((if bright then 90 else 30) + i) ++ "m")
    else none

def readColor (d : Display) (category fallback : String) : String :=
  ((var? d ("HEXYL_COLOR_" ++ category)).bind color?).getD fallback

def palette (d : Display) : Format := {
  nullColor := readColor d "NULL" "\x1b[90m"
  offsetColor := readColor d "OFFSET" "\x1b[90m"
  printableColor := readColor d "ASCII_PRINTABLE" "\x1b[36m"
  spaceColor := readColor d "ASCII_WHITESPACE" "\x1b[32m"
  otherColor := readColor d "ASCII_OTHER" "\x1b[32m"
  nonAsciiColor := readColor d "NONASCII" "\x1b[33m"
}

def format (o : Options) (d : Display) (radix : Nat) (explicitPanels : Option Nat) : Format :=
  let chars := !o.noCharacters && !o.plain
  let position := !o.noPosition && !o.plain
  let digits := if radix == 2 then 8 else if radix == 16 then 2 else 3
  let panelWidth := 8 * digits + 8 / o.groupSize + 2 + (if chars then 8 else 0)
  let w := o.terminalWidth.getD d.width
  let auto := max 1 ((w - (if position then 10 else 1)) / panelWidth)
  let panels := explicitPanels.getD <|
    if o.terminalWidth.isSome || o.panels.isSome then auto else min 2 auto
  let color := o.color.getD (if o.plain then "never" else "always")
  let enabled := color == "force" || (((var? d "NO_COLOR").getD "").isEmpty &&
    (color == "always" || (color == "auto" && d.tty)))
  { palette d with
    base := radix, groupSize := o.groupSize, panels := panels, chars := chars, position := position
    colored := enabled, border := o.border.getD (if o.plain then "none" else "unicode")
    little := o.littleAlias || o.endianness == "little"
    table := o.characterTable, scheme := o.colorScheme }

end Hexyl.Settings

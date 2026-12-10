import Pastel.Core
import Pastel.Args
import Pastel.Names
import Pastel.Runtime
import Pastel.Panels
namespace Pastel.View
open Pastel.Core Pastel.Args Pastel.Runtime Pastel.Panels

structure Backend where
  sp : Spaces
  parse : String → Option Color
  format : String → Color → String
  ansi8 : Color → Nat
  change : String → String → Float → Color → Color
  mix : String → Color → Color → Float → Color
  gradient : String → Array Color → Nat → Nat → Nat → List Color
  gray : Float → Color
  randomBatch : String → Nat → Nat → List Color × Nat
  distinctColors : String → Nat → Nat → List Color → Bool → List Color × String
  shuffleColors : Nat → List Color → List Color
  listNames : String → Nat → List String

def colorMode (cfg : Config) (ctx : Context) : String :=
  if cfg.mode != "auto" then cfg.mode else
  if !ctx.outTTY || (ctx.env.lookup "NO_COLOR").isSome then "off" else
  let hint := (ctx.env.lookup "COLORTERM").getD ""
  if hint == "truecolor" || hint == "24bit" then "24bit"
  else if ctx.env.lookup "TERM" == some "dumb" then "off" else "8bit"

def channelCode (b : Backend) (mode : String) (c : Color) : String :=
  if mode == "8bit" then "5;" ++ toString (b.ansi8 c) else
    let (r,g,k) := rgb c
    "2;" ++ toString (byte r) ++ ";" ++ toString (byte g) ++ ";" ++ toString (byte k)

def styled (b : Backend) (mode : String) (fg bg : Option Color) (attrs : List String) (s : String) : String :=
  if mode == "off" then s else
    let codes := (fg.map (fun c => "38;" ++ channelCode b mode c)).toList ++
                 (bg.map (fun c => "48;" ++ channelCode b mode c)).toList ++ attrs
    esc ++ (if codes.isEmpty then "0" else String.intercalate ";" codes) ++ "m" ++ s ++ esc ++ "0m"

def formatted (b : Backend) (mode kind : String) (c : Color) : String :=
  let kind := kind.toLower
  let value := b.format kind c
  if kind.endsWith "-escapecode" then value else
  if kind == "ansi-8bit-value" then value ++ "\n" else
    styled b mode (some (b.change "textcolor" "" 0 c)) (some c) [] value ++ "\n"

private def swatchRows (b : Backend) (mode : String) (c : Color) : List String :=
  let light := fromBytes 238 238 238
  let dark := fromBytes 178 178 178
  let (r,g,k) := rgb c
  let composite (base : Color) :=
    let v := base.l
    fromRGB (r*c.a + v*(1-c.a)) (g*c.a + v*(1-c.a)) (k*c.a + v*(1-c.a))
  let pixel (col row : Nat) :=
    let bg := if (col + row) % 2 == 0 then light else dark
    if col >= 3 && col < 17 && row >= 3 && row < 17 then composite bg else bg
  let cell (x y : Nat) := styled b mode (some (pixel x (2*y))) (some (pixel x (2*y+1))) [] "▀"
  -- Only four row patterns occur; compute each once (notably for 8-bit matching).
  let makeRow y := "  " ++ String.join ((List.range 20).map (cell · y))
  let border := makeRow 0
  let middle := makeRow 3
  [border, makeRow 1] ++ List.replicate 6 middle ++ [makeRow 8, border]

private def similar (b : Backend) (c : Color) : List (String × Color) :=
  let tagged := Pastel.Names.named.map fun (name,k) =>
    let other := Pastel.Names.fromCode k
    (b.sp.distance c other,(name,other))
  ((tagged.mergeSort (fun a b => decide (a.1 <= b.1))).take 3).map Prod.snd

def display (b : Backend) (cfg : Config) (ctx : Context) (c : Color) : String :=
  if !ctx.outTTY then hslString c ++ "\n" else
    let mode := colorMode cfg ctx
    let badges := (similar b c).map fun (n,k) => " " ++ styled b mode none (some k) [] "     " ++ " " ++ n
    let labels := ["", "Hex: " ++ b.format "hex" c, "RGB: " ++ b.format "rgb" c,
      "HSL: " ++ b.format "hsl" c, "", "Most similar:"] ++ badges ++ [""]
    "\n" ++ String.join (((swatchRows b mode c).zip labels).map (fun (row, right) =>
      row ++ (if right.isEmpty then "" else "  " ++ right) ++ "\n"))

def pickerSpectrum (b : Backend) (cfg : Config) (ctx : Context) : String :=
  if !ctx.errTTY then spectrum else
  let mode := colorMode cfg {ctx with outTTY := ctx.errTTY}
  if mode == "off" then spectrum else
    let color (x y : Nat) := hsl (360 * fl x / 48) 1 (1 - fl y / 49)
    let line (y : Nat) := "   " ++ String.join ((List.range 48).map fun x =>
      styled b mode (some (color x (2*y))) (some (color x (2*y+1))) [] "▀") ++ " \n"
    copies 52 " " ++ "\n" ++ String.join ((List.range 25).map line) ++ "\n"

def paintText (b : Backend) (cfg : Config) (mode : String) (fg bg : Option Color) (s : String) : String :=
  let attrs := [("bold","1"),("italic","3"),("underline","4")].filterMap fun (k,v) =>
    if cfg.flag k then some v else none
  styled b mode fg bg attrs s ++ (if cfg.flag "no-newline" then "" else "\n")

def rgbKey (c : Color) : Nat :=
  let (r,g,b) := rgb c
  byte r * 65536 + byte g * 256 + byte b

def uniqColors (cs : List Color) : List Color := Id.run do
  let byRGB := (cs.map (fun c => (rgbKey c, c))).mergeSort (fun a b => decide (a.1 <= b.1))
  let mut prev := none
  let mut rev := []
  for (k, c) in byRGB do
    if prev != some k then
      prev := some k
      rev := c :: rev
  return rev.reverse

def sortKey (sp : Spaces) (prop : String) (c : Color) : UInt64 :=
  ((1000 : Float) * (match prop with
    | "brightness" => sp.brightness c
    | "luminance" => sp.luminance c
    | "chroma" => (sp.lch c).2.1
    | _ => (sp.lch c).2.2)).toUInt64

def sortColors (b : Backend) (cfg : Config) (ctx : Context) (cs : List Color) : List Color :=
  let prop := cfg.pos.headD "hue"
  let cs := if cfg.flag "unique" then uniqColors cs else cs
  let key := sortKey b.sp prop
  let ordered := if prop == "random" then b.shuffleColors ctx.seed cs else
    ((cs.map (fun c => (key c,c))).mergeSort (fun a b => decide (a.1 <= b.1))).map Prod.snd
  if cfg.flag "reverse" then ordered.reverse else ordered

end Pastel.View

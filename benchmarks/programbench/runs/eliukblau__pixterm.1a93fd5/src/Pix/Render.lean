import Pix.Types
import Pix.Scale
namespace Pix.Render
open Pix.Types Pix.Scale

-- Draw unassociated RGBA over an opaque matte, with 16-bit intermediates.
def over (p matte : Pixel) : Pixel :=
  if p.a == 255 then p else
    let mix := fun c bg => (c * (257 * p.a) / 255 + bg * (257 * (255 - p.a)) / 255) / 256
    rgb (mix p.r matte.r) (mix p.g matte.g) (mix p.b matte.b)

def shade (mode v : Nat) : Char :=
  if mode == 1 then
    if v ≤ 48 then ' ' else if v ≤ 100 then '░' else if v ≤ 152 then '▒'
    else if v ≤ 204 then '▓' else '█'
  else
    (#[' ','.',':',';','+','=','x','X','$','&','#'][(v-1)/23]?).getD '#'

-- A dither cell takes RGB and HSV value averages separately. The latter
-- preserves the intensity of e.g. adjacent red and green pixels.
def cell (im : Raster) (cfg : Config) (col row : Nat) : Pixel × Char := Id.run do
  let mut r := 0.0
  let mut g := 0.0
  let mut b := 0.0
  let mut v := 0.0
  for y in [8*row:8*row+8] do
    for x in [4*col:4*col+4] do
      let p := over (pixel im x y) cfg.matte
      let red := fromN p.r / 255.0
      let green := fromN p.g / 255.0
      let blue := fromN p.b / 255.0
      r := r + red
      g := g + green
      b := b + blue
      v := v + max red (max green blue)
  let avg := fun s => channel (s / 32.0 * 255.0)
  return (rgb (avg r) (avg g) (avg b), shade cfg.d (avg v))

def color (p : Pixel) : String :=
  toString p.r ++ ";" ++ toString p.g ++ ";" ++ toString p.b ++ "m"

-- Internally cfg.rows includes the extra reset/prompt row. Classic mode
-- drops the first pair of scanlines; dither modes drop the last cell row.
def render (im : Raster) (cfg : Config) (tty : Bool) : Except String String := do
  let classic := cfg.d == 0
  let factor := if classic then 1 else 4
  let scaled ← scale im (cfg.cols * factor) (cfg.rows*2*factor) cfg.s
  let cols := scaled.w / factor
  let rows := scaled.h / (factor*2)
  if cols < 2 || (if classic then scaled.h else rows) < 2 then throw sizeError
  let esc := if cfg.go then "\\033[" else "\x1b["
  let back := esc ++ "48;2;"
  let front := esc ++ "38;2;"
  let bg := if cfg.nobg then "" else back ++ color cfg.matte
  let finish := esc ++ "0m" ++ if cfg.go then "\\n\")\n" else "\n"
  let mut out := if tty then "\x1b[H\x1b[2J" else ""
  for y in [:rows-1] do
    if cfg.go then out := out ++ "fmt.Print(\""
    for x in [:cols] do
      if classic then
        let top := over (pixel scaled x (2*y+2)) cfg.matte
        let bottom := over (pixel scaled x (2*y+3)) cfg.matte
        out := out ++ back ++ color top ++ front ++ color bottom ++ "▄"
      else
        let (p,c) := cell scaled cfg x y
        out := (out ++ bg ++ front ++ color p).push c
    out := out ++ finish
  if tty then out := out.push '\n'
  return out

end Pix.Render

import Jp.Types
namespace Jp.Paint
open Jp.Types

def roundRatio (a b : Nat) : Nat := (2*a+b)/(2*b)

def dimensions (o : Options) (img : Image) : Nat × Nat :=
  let w := o.width.toNat
  let h := o.height.toNat
  let x := 2*img.width
  let y := img.height
  let byW := fun w =>
    let t := max w ((x+2*y-1)/(2*y))
    (t,roundRatio (t*y) x)
  let byH := fun h =>
    let t := max h ((y+2*x-1)/(2*x))
    (roundRatio (t*x) y,t)
  match o.scale with
  | .fixed | .both | .zoom => (w,h)
  | .width | .termWidth => byW w
  | .height | .termHeight => byH h
  | .fit => if roundRatio (w*y) x ≤ h then byW w else byH h

def repeatChar (n : Nat) (c : Char) := String.ofList (List.replicate n c)

def progress (o : Options) (img : Image) (w h : Nat) : String × Bool := Id.run do
  if !o.verbose then return ("",false)
  let mut s := s!"Source width: {img.width}\nSource height: {img.height}\nSource color components: {img.channels}\nOutput width: {w}\nOutput height: {h}\nOutput palette ({o.chars.utf8ByteSize} chars): '{o.chars}'\n"
  for i in [:img.height] do
    let pct := (i+2).toUInt64.toFloat32 / img.height.toUInt64.toFloat32
    let n := (pct * 54 + 0.5).toUInt32.toNat
    if n > 56 then
      return (s ++ "*** buffer overflow detected ***: terminated\n",true)
    s := s ++ "Decompressing image [" ++ repeatChar n '#' ++ repeatChar (54-n) '.' ++ "]\r"
  return (s ++ "\n",false)

def htmlStart (o : Options) : String :=
  let bg := if o.invert then "   background-color: white;" else "background-color: black;"
  let fg := if o.colors then "" else if o.invert then "   color: black;\n" else "   color: white;\n"
  let weight := if o.bold then "bold" else "normal"
  "<?xml version='1.0' encoding='ISO-8859-1'?>\n" ++
  "<!DOCTYPE html PUBLIC '-//W3C//DTD XHTML 1.0 Strict//EN'  'http://www.w3.org/TR/xhtml1/DTD/xhtml1-strict.dtd'>\n" ++
  "<html xmlns='http://www.w3.org/1999/xhtml' lang='en' xml:lang='en'>\n<head>\n<title>" ++
  o.title ++ "</title>\n<style type='text/css'>\nbody {\n" ++ bg ++ "\n}\n.ascii {\n   font-family: Courier;\n" ++
  fg ++ "   font-size:" ++ toString o.fontsize ++ "pt;\n   font-weight: " ++ weight ++
  ";\n}\n</style>\n</head>\n<body>\n<div class='ascii'><pre>\n"

structure Color where
  r : Float32 := 0
  g : Float32 := 0
  b : Float32 := 0
  lum : Float32 := 0
  deriving Inhabited

@[inline] def fl (n : Nat) : Float32 := n.toUInt64.toFloat32
@[inline] def nearest (x : Float32) : Nat := (x + 0.5).toUInt32.toNat

-- Horizontally integrate the inclusive source span of a column;
-- vertically each input scanline covers a span of destination rows.
def rowWindows (ih oh prev : Nat) : Array (Nat × Nat) := Id.run do
  let mut win := Array.replicate oh (ih,0)
  if ih < 2 then return win
  let mut lo := prev
  for i in [:ih] do
    let hi := roundRatio (i*(oh-1)) (ih-1)
    for k in [lo:hi+1] do
      let first := win[k]!.1
      win := win.set! k (min first i,i+1)
    lo := hi
  return win

@[inline] def divide (c : Color) (n : Float32) : Color :=
  ⟨c.r/n,c.g/n,c.b/n,c.lum/n⟩

@[inline] def plus (a b : Color) : Color :=
  ⟨a.r+b.r,a.g+b.g,a.b+b.b,a.lum+b.lum⟩

-- Round at the same boundaries as the scanline accumulators, including
-- the intermediate mean for each horizontal run.
def average (o : Options) (img : Image) (x0 x1 y0 y1 : Nat) : Color := Id.run do
  if y1 ≤ y0 || x1 ≤ x0 then return {}
  let mut total : Color := {}
  let n := img.channels
  for y in [y0:y1] do
    let row := y*img.width
    let mut acc : Color := {}
    for x in [x0:x1] do
      let p := (row+x)*n
      let r := fl img.pixels[p]!.toNat
      if n == 3 then
        let g := fl img.pixels[p+1]!.toNat
        let b := fl img.pixels[p+2]!.toNat
        let lum := o.red*r/255 + o.green*g/255 + o.blue*b/255
        acc := plus acc ⟨r/255, g/255, b/255, lum⟩
      else
        acc := { acc with lum := acc.lum + r/255 }
    total := plus total (divide acc (fl (x1-x0)))
  return divide total (fl (y1-y0))

def ansi (o : Options) (c : Color) : Nat := Id.run do
  let base := if o.fill then 40 else 30
  if o.gray then return if c.lum ≥ 0.7 then base+7 else 0
  let r := c.r
  let g := c.g
  let b := c.b
  if r > g+0.1 && r > b+0.1 then return base+1
  if g > r+0.1 && g > b+0.1 then return base+2
  if b > r+0.1 && b > g+0.1 then return base+4
  if r+g > 0.9 && r > b+0.1 && g > b+0.1 then return base+3
  if r+b > 0.9 && r > g+0.1 && b > g+0.1 then return base+5
  if g+b > 0.9 && g > r+0.1 && b > r+0.1 then return base+6
  if r+g+b ≥ c.lum*3 then return base+7
  if r+g+b == 0 && c.lum > 0.95 then return 1
  return 0

def channelHex (x : Float32) : String :=
  let v := nearest (x*255)
  let digit := fun i => Char.ofNat (if i < 10 then 48+i else 87+i)
  String.ofList [digit (v/16%16),digit (v%16)]

def cssColor (c : Color) (gray : Bool) (scale : Float32) : String :=
  if gray then
    let v := channelHex (c.lum*scale)
    v ++ v ++ v
  else channelHex (c.r*scale) ++ channelHex (c.g*scale) ++ channelHex (c.b*scale)

def entity (out : ByteArray) (ch : UInt8) : ByteArray :=
  match ch.toNat with
  | 32 => out ++ "&nbsp;".toUTF8
  | 38 => out ++ "&amp;".toUTF8
  | 60 => out ++ "&lt;".toUTF8
  | 62 => out ++ "&gt;".toUTF8
  | _ => out.push ch

def putCell (o : Options) (ch : UInt8) (c : Color) (gray : Bool) (out : ByteArray) : ByteArray :=
  if !o.colors then out.push ch
  else if o.html then
    let gray := gray && (o.gray || c.lum > 1/255)
    let normal := cssColor c gray 1
    let css := if o.fill then
        cssColor c gray (if gray then 0.5 else c.lum) ++ "; background-color:#" ++ normal
      else normal
    entity (out ++ ("<span style='color:#" ++ css ++ ";'>").toUTF8) ch ++ "</span>".toUTF8
  else
    let mode := ansi o c
    if mode == 0 then out.push ch
    else (out ++ ("\x1b[" ++ toString mode ++ "m").toUTF8).push ch ++ "\x1b[0m".toUTF8

def borderLine (w : Nat) : ByteArray := ("+" ++ repeatChar w '-' ++ "+\n").toUTF8

def render (o : Options) (img : Image) (w h prev : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity (w*h + 1024)
  let chars := o.chars.toUTF8
  let last := chars.size-1
  let gray := img.channels != 3 || o.gray
  let edge := if o.border && o.output == "-" then borderLine w else ByteArray.empty
  let eol := (if o.colors && o.html then "<br/>" else "\n").toUTF8
  if o.clear then out := out ++ "\x1b[2J\x1b[0;0H".toUTF8
  if o.html && !o.raw then out := out ++ (htmlStart o).toUTF8
  out := out ++ edge
  let windows := if h == 0 then #[] else rowWindows img.height h prev
  for j in [:h] do
    let (y0,y1) := windows[if o.flipy then h-j-1 else j]!
    if o.border then out := out.push 124
    for i in [:w] do
      let x := if o.flipx then w-i-1 else i
      let x0 := roundRatio (x*(img.width-1)) w
      let x1 := roundRatio ((x+1)*(img.width-1)) w + 1
      let c := average o img x0 x1 y0 y1
      let n := min last (nearest (c.lum*fl last))
      let ch := chars[if o.invert then last-n else n]!
      out := putCell o ch c gray out
    if o.border then out := out.push 124
    out := out ++ eol
  out := out ++ edge
  if o.html && !o.raw then out := out ++ "</pre>\n</div>\n</body>\n</html>\n".toUTF8
  return out

end Jp.Paint

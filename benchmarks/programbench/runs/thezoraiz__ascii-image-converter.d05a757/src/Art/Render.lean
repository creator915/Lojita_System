import Art.Base
import Art.Cli
namespace Art.Render
open Art.Base Art.Cli

def dimensions (o : Options) (im : Image) (cols rows : Nat) : Nat × Nat := Id.run do
  let atW := fun w => (w, max 1 (w*im.h / (im.w*2)))
  let atH := fun h => (max 1 (h*im.w / im.h * 2), h)
  if o.has "full" then return atW (cols-1)
  if let [w,h] := o.dims then return (w.toNat,h.toNat)
  if o.width > 0 then return atW o.width.toNat
  if o.height > 0 then return atH o.height.toNat
  let d := atH (rows-1)
  return if d.1 >= cols then atW (cols-1) else d

def fl (v : Nat) : Float := v.toUInt64.toFloat

-- Separable Lanczos, widening the support when downsampling. Normalize
-- only over the part of the footprint that intersects the source.
-- Odd/even minimax polynomials on [-pi/4,pi/4]. Split the quadrant
-- offset to keep the low bits stable for channels near half-integers.
def sine (x : Float) : Float :=
  let n := (x / (Float.ofBits 0x3ff921fb54442d18) + 0.5).toUInt64.toNat
  let y := (x - fl n * (Float.ofBits 0x3ff921fb54442d18)) - fl n * (Float.ofBits 0x3c91a62633145c07)
  let t := y*y
  let v := if n%2 == 0 then
    y + y*t*((((((Float.ofBits 0x3de5d8fd1fd19ccd)*t-(Float.ofBits 0x3e5ae5e5a9291f5d))*t+(Float.ofBits 0x3ec71de3567d48a2))*t-(Float.ofBits 0x3f2a01a019bfdf03))*t+(Float.ofBits 0x3f8111111110f7d0))*t-(Float.ofBits 0x3fc5555555555548))
  else
    1 - 0.5*t + t*t*(((((-(Float.ofBits 0x3da8fa49a0861a9b)*t+(Float.ofBits 0x3e21ee9d7b4e3f05))*t-(Float.ofBits 0x3e927e4f7eac4bc6))*t+(Float.ofBits 0x3efa01a019c844f5))*t-(Float.ofBits 0x3f56c16c16c14f91))*t+(Float.ofBits 0x3fa555555555554b))
  if n%4 >= 2 then -v else v

def sinc (x : Float) :=
  let t := x * (Float.ofBits 0x400921fb54442d18)
  if t == 0 then 1.0 else sine t / t

def lanczos (u : Float) : Float :=
  let x := u.abs
  if x >= 3 then 0 else sinc x * sinc (x/3)

abbrev Kernel := Array (Nat × Float)

def kernels (src dst : Nat) : Array Kernel := Id.run do
  let ratio := fl src / fl dst
  let scale := max ratio 1
  let radius := (scale * 3).ceil.toUInt64.toNat
  let mut ks := #[]
  for i in [:dst] do
    let x := (fl i + 0.5) * ratio - 0.5
    let mid := (max x 0).toUInt64.toNat
    let mut taps : Kernel := #[]
    let mut norm : Float := 0
    for j in [mid-radius:min src (mid+radius+2)] do
      let v := lanczos ((fl j - x)/scale)
      if v != 0 then
        taps := taps.push (j,v)
        norm := norm + v
    ks := ks.push (taps.map fun p => (p.1, p.2 / norm))
  return ks

def clamp (v : Float) : Nat := ((min 255 (max 0 (v + 0.5))).toUInt64).toNat

def sample (im : Image) (offset stride : Nat) (ts : Kernel) : Pixel := Id.run do
  let mut r : Float := 0
  let mut g : Float := 0
  let mut b : Float := 0
  let mut a : Float := 0
  for (j,t) in ts do
    let p := im.pixels[offset+stride*j]?.getD clear
    let alpha := fl p.a * t
    r := r + fl p.r * alpha
    g := g + fl p.g * alpha
    b := b + fl p.b * alpha
    a := a + alpha
  if a <= 0 then return clear
  let inv := 1 / a
  return ⟨clamp (r*inv),clamp (g*inv),clamp (b*inv),clamp a⟩

def resize (im : Image) (w h : Nat) : Image := Id.run do
  let mut src := im
  if w != im.w then
    let ks := kernels im.w w
    let mut ps := Array.emptyWithCapacity (w*im.h)
    for y in [:im.h] do
      for ts in ks do ps := ps.push (sample im (y*im.w) 1 ts)
    src := ⟨w,im.h,ps⟩
  if h == im.h then return src
  let mut ps := Array.emptyWithCapacity (w*h)
  for ts in kernels im.h h do
    for x in [:w] do ps := ps.push (sample src x w ts)
  return ⟨w,h,ps⟩

def luminance (p : Pixel) : Nat :=
  let chan := fun n => n * 257 * p.a / 255
  (19595 * chan p.r + 38470 * chan p.g + 7471 * chan p.b + 32768) / 16777216

def premult (p : Pixel) : Pixel :=
  rgb (p.r*p.a/255) (p.g*p.a/255) (p.b*p.a/255)

def inverse (p : Pixel) := rgb (255-p.r) (255-p.g) (255-p.b)

def linear (alpha x : Nat) : Float :=
  let ch := x * 257 * alpha / (255 * 256)
  let u := fl (ch*65535 / alpha) / 65535
  let value := if u <= 0.04045 then u / 12.92 else ((u + 0.055) / 1.055).pow 2.4
  (value * 65535 + 0.5).floor / 65535

structure Light where
  r : Float
  g : Float
  b : Float
  deriving Inhabited

def diffuse (ps : Array Light) (i : Nat) (err : Light) (factor : Float) : Array Light :=
  let q := ps[i]?.getD default
  let add := fun x y => min 1.0 (max 0.0 (x + y * factor))
  ps.setIfInBounds i ⟨add q.r err.r,add q.g err.g,add q.b err.b⟩

-- Floyd-Steinberg on linear RGB. The distance is to black or white;
-- the residual is propagated independently in all three channels.
def dither (im : Image) : Array Bool := Id.run do
  let mut ps : Array Light := im.pixels.map fun p =>
    ⟨linear p.a p.r,linear p.a p.g,linear p.a p.b⟩
  let mut bits := Array.emptyWithCapacity ps.size
  for y in [:im.h] do
    for x in [:im.w] do
      let i := y*im.w+x
      let p := ps[i]?.getD default
      let on := decide (p.r + p.g + p.b >= 1.5)
      bits := bits.push on
      let q : Float := if on then 1 else 0
      let e : Light := ⟨p.r-q,p.g-q,p.b-q⟩
      if x+1 < im.w then ps := diffuse ps (i+1) e (7/16)
      if y+1 < im.h then
        if x != 0 then ps := diffuse ps (i+im.w-1) e (3/16)
        ps := diffuse ps (i+im.w) e (5/16)
        if x+1 < im.w then ps := diffuse ps (i+im.w+1) e (1/16)
  return bits

def basic := " .:-=+*#%@"
def detailed := " .'`^\",:;Il!i><~+_-?][}{1)(|\\/tfjrxnuvczXYUJCLQ0OZmwqpdbkhao*#MW&8%B@$"

-- The custom map is iterated with UTF-8 byte offsets, while the
-- number of bins in the intensity scale counts Unicode codepoints.
def palette (o : Options) : Array (Option Char) := Id.run do
  let m := if o.chars != "" then o.chars else if o.has "complex" then detailed else basic
  let mut v := Array.replicate m.length none
  let mut off := 0
  for c in m.toList do
    v := v.setIfInBounds off (some c)
    off := off + (String.singleton c).utf8ByteSize
  return if o.has "negative" then v.reverse else v

def mono (p : Pixel) (threshold : Nat) (negative : Bool) : Bool :=
  if negative then luminance p <= threshold else luminance p >= threshold

def toDots (im : Image) (o : Options) : Array Bool :=
  let neg := o.has "negative"
  let threshold := if o.threshold == 0 then 128 else o.threshold.toNat
  if o.has "dither" then (dither im).zipWith (fun bit p =>
    mono (gray (if bit then p.a else 0)) threshold neg) im.pixels
  else im.pixels.map (mono · threshold neg)

def indexOf (im : Image) (fx fy : Bool) (x y : Nat) :=
  (if fy then im.h-1-y else y) * im.w + (if fx then im.w-1-x else x)

def braille (bits : Array Bool) (atPos : Nat → Nat → Nat) (x y : Nat) : Char := Id.run do
  let mut n := 0x2800
  for mask in #[1,8,2,16,4,32,64,128] do
    let pos := match mask with
      | 1 => (0,0) | 8 => (1,0)
      | 2 => (0,1) | 16 => (1,1)
      | 4 => (0,2) | 32 => (1,2)
      | 64 => (0,3) | _ => (1,3)
    if bits[atPos (x+pos.1) (y+pos.2)]?.getD false then n := n + mask
  return Char.ofNat n

def paintColor (o : Options) (p : Pixel) :=
  let q := if o.has "color" then premult p else gray (luminance p)
  if !o.has "color" && !o.has "grayscale" then o.foreground
  else if o.has "negative" then inverse q else q

structure Grid where
  w : Nat
  h : Nat
  cells : Array (Char × Pixel)

def convert (o : Options) (input : Image) (w h : Nat) : Grid := Id.run do
  let dots := o.has "braille"
  let dx := if dots then 2 else 1
  let dy := if dots then 4 else 1
  let im := resize input (w*dx) (h*dy)
  let bits := if dots then toDots im o else #[]
  let pal := palette o
  let atPos := indexOf im (o.has "flipX") (o.has "flipY")
  let mut cells := Array.emptyWithCapacity (w*h)
  for y in [:h] do
    for x in [:w] do
      let px := im.pixels[atPos (x*dx) (y*dy)]?.getD clear
      let code := if dots then braille bits atPos (x*dx) (y*dy)
                  else (pal[min (pal.size-1) (luminance px*pal.size/255)]?.join).getD '\x00'
      cells := cells.push (code,paintColor o px)
  return ⟨w,h,cells⟩

def depth (colorTerm term : String) : Nat :=
  if colorTerm == "truecolor" || colorTerm == "24bit" then 24
  else if colorTerm.isEmpty && (term.contains "256color" || term.contains "xterm" || term == "screen") then 8
  else 0

def channel (n : Nat) : Nat := if n < 48 then 0 else min 5 (max 1 ((n - 35)/40))
def color8 (p : Pixel) : Nat :=
  let r := channel p.r
  let g := channel p.g
  let b := channel p.b
  if r+g+b == 0 then 0 else
  if r%5+g%5+b%5 == 0 then 8 + (r+2*g+4*b)/5
  else 16 + r*36 + g*6 + b

def ansi (p : Pixel) (bg : Bool) (bits : Nat) : String :=
  (if bg then "\x1b[48;" else "\x1b[38;") ++
  (if bits == 8 then "5;" ++ toString (color8 p)
   else "2;" ++ toString p.r ++ ";" ++ toString p.g ++ ";" ++ toString p.b) ++ "m"

def Grid.text (g : Grid) (bits : Nat := 0) (bg : Bool := false) : String := Id.run do
  let mut s := ""
  let mut i := 0
  for (c,p) in g.cells do
    if i != 0 && i%g.w == 0 then s := s.push '\n'
    if c != '\x00' then
      if bits != 0 then s := s ++ ansi p bg bits
      s := s.push c
      if bits != 0 then s := s ++ "\x1b[0m"
    i := i+1
  return s

end Art.Render

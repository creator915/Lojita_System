import Jp.Types
namespace Jp.Parser
open Jp.Types

def version := "jp2a 1.0.8\nCopyright 2006-2016 Christian Stigen Larsen\nDistributed under the GNU General Public License (GPL) v2.\n"

def help := version ++
  "\n" ++
  "Usage: jp2a [ options ] [ file(s) | URL(s) ]\n" ++
  "\n" ++
  "Convert files or URLs from JPEG format to ASCII.\n" ++
  "\n" ++
  "OPTIONS\n" ++
  "  -                 Read images from standard input.\n" ++
  "      --blue=N.N    Set RGB to grayscale conversion weight, default is 0.1145\n" ++
  "  -b, --border      Print a border around the output image.\n" ++
  "      --chars=...   Select character palette used to paint the image.\n" ++
  "                    Leftmost character corresponds to black pixel, right-\n" ++
  "                    most to white.  Minimum two characters must be specified.\n" ++
  "      --clear       Clears screen before drawing each output image.\n" ++
  "      --colors      Use ANSI colors in output.\n" ++
  "  -d, --debug       Print additional debug information.\n" ++
  "      --fill        When used with --color and/or --html, color each character's\n" ++
  "                    background color.\n" ++
  "  -x, --flipx       Flip image in X direction.\n" ++
  "  -y, --flipy       Flip image in Y direction.\n" ++
  "  -f, --term-fit    Use the largest image dimension that fits in your terminal\n" ++
  "                    display with correct aspect ratio.\n" ++
  "      --term-height Use terminal display height.\n" ++
  "      --term-width  Use terminal display width.\n" ++
  "  -z, --term-zoom   Use terminal display dimension for output.\n" ++
  "      --grayscale   Convert image to grayscale when using --html or --colors\n" ++
  "      --green=N.N   Set RGB to grayscale conversion weight, default is 0.5866\n" ++
  "      --height=N    Set output height, calculate width from aspect ratio.\n" ++
  "  -h, --help        Print program help.\n" ++
  "      --html        Produce strict XHTML 1.0 output.\n" ++
  "      --html-fill   Same as --fill (will be phased out)\n" ++
  "      --html-fontsize=N   Set fontsize to N pt, default is 4.\n" ++
  "      --html-no-bold      Do not use bold characters with HTML output\n" ++
  "      --html-raw    Output raw HTML codes, i.e. without the <head> section etc.\n" ++
  "      --html-title=...  Set HTML output title\n" ++
  "  -i, --invert      Invert output image.  Use if your display has a dark\n" ++
  "                    background.\n" ++
  "      --background=dark   These are just mnemonics whether to use --invert\n" ++
  "      --background=light  or not.  If your console has light characters on\n" ++
  "                    a dark background, use --background=dark.\n" ++
  "      --output=...  Write output to file.\n" ++
  "      --red=N.N     Set RGB to grayscale conversion weight, default 0.2989f.\n" ++
  "      --size=WxH    Set output width and height.\n" ++
  "  -v, --verbose     Verbose output.\n" ++
  "  -V, --version     Print program version.\n" ++
  "      --width=N     Set output width, calculate height from ratio.\n" ++
  "\n" ++
  "  The default mode is `jp2a --term-fit --background=dark'.\n" ++
  "  See the man-page for jp2a for more detailed help text.\n" ++
  "\n" ++
  "Project homepage on https://github.com/cslarsen/jp2a\n" ++
  "Report bugs to <csl@csl.name>\n"

-- As with atoi and atof, read a signed numeric prefix. Range and consistency
-- checks belong to the caller, after terminal setup.
private def sign (cs : List Char) : Bool × List Char :=
  match cs.dropWhile Char.isWhitespace with
  | '-' :: xs => (true, xs)
  | '+' :: xs => (false, xs)
  | xs => (false, xs)

private def digits (cs : List Char) (n : Nat := 0) (count : Nat := 0) :
    Nat × Nat × List Char :=
  match cs with
  | c :: rest =>
    if c.isDigit then digits rest (n * 10 + (c.toNat - '0'.toNat)) (count + 1)
    else (n, count, cs)
  | [] => (n, count, [])

private def intPrefix (cs : List Char) : Int :=
  let (neg, xs) := sign cs
  let n := Int.ofNat (digits xs).1
  if neg then -n else n

private def weight (s : String) : Float32 :=
  let (neg, xs) := sign s.toList
  let (whole, _, rest) := digits xs
  let (mantissa, places, tail) :=
    match rest with
    | '.' :: ys => digits ys whole
    | _ => (whole, 0, rest)
  let exp : Int :=
    match tail with
    | 'e' :: ys | 'E' :: ys => intPrefix ys
    | _ => 0
  let power := exp - Int.ofNat places
  -- Bound work for arbitrarily large exponents, well beyond Float32 range.
  let magnitude := min power.natAbs (s.length + 100)
  let x : Float32 := OfScientific.ofScientific mantissa (decide (power < 0)) magnitude
  if neg then -x else x

private abbrev Result := Except (UInt32 × String) Options

private def invalid (arg : String) : Result :=
  .error (1, "Unknown option " ++ arg ++ "\n\n" ++ help)

private def signed (s : List Char) : Option (Int × List Char) :=
  let (neg, xs) := sign s
  let (n,k,rest) := digits xs
  if k == 0 then none else some (if neg then -Int.ofNat n else Int.ofNat n, rest)

private def number (s : String) : Bool :=
  let xs := (sign s.toList).2
  let t := String.ofList xs
  match xs with
  | '.' :: c :: _ => c.isDigit
  | c :: _ => c.isDigit || t.toLower.startsWith "nan" || t.toLower.startsWith "inf"
  | _ => false

private def valued (o : Options) (arg : String) : Result := do
  let key := (arg.takeWhile (· != '=')).toString
  if key == arg then return ← invalid arg
  let val := (arg.drop (key.length + 1)).toString
  match key with
  | "--width" | "--height" | "--size" | "--html-fontsize" =>
    let some (x,rest) := signed val.toList | return ← invalid arg
    if key == "--html-fontsize" then return { o with fontsize := x }
    if key == "--width" then
      let scale := if o.scale == .both || (o.scale == .height && o.width == 0) then Scale.both
        else if o.scale == .height then .height else .width
      return { o with width := x, scale }
    if key == "--height" then
      let scale := if o.scale == .both || (o.scale == .width && o.height == 0) then Scale.both
        else if o.scale == .height && o.width == 0 then .fixed else .height
      return { o with height := x, scale }
    let 'x' :: ys := rest | return ← invalid arg
    let some (y,_) := signed ys | return ← invalid arg
    return { o with scale := .fixed, width := x, height := y }
  | "--background" =>
    match val with
    | "dark" => return { o with invert := false }
    | "light" => return { o with invert := true }
    | _ => return ← invalid arg
  | "--red" | "--blue" | "--green" =>
    if !number val then return ← invalid arg
    let x := weight val
    if key == "--red" then return { o with red := x }
    if key == "--blue" then return { o with blue := x }
    return { o with green := x }
  | "--chars" =>
    if val.utf8ByteSize > 256 then throw (134, "*** buffer overflow detected ***: terminated\n")
    return { o with chars := val }
  | "--html-title" => return { o with title := val }
  | "--output" => return { o with output := val }
  | _ => return ← invalid arg

private def flag (o : Options) (arg : String) : Result :=
  match arg with
  | "-h" | "--help" => .error (0, help)
  | "-V" | "--version" => .error (0, version)
  | "-v" | "--verbose" => .ok { o with verbose := true }
  | "-d" | "--debug" => .ok { o with debug := true }
  | "-b" | "--border" => .ok { o with border := true }
  | "-i" | "--invert" => .ok { o with invert := !o.invert }
  | "-x" | "--flipx" => .ok { o with flipx := true }
  | "-y" | "--flipy" => .ok { o with flipy := true }
  | "-f" | "--term-fit" => .ok o
  | "-z" | "--term-zoom" => .ok { o with scale := .zoom }
  | "--term-width" => .ok { o with scale := .termWidth }
  | "--term-height" => .ok { o with scale := .termHeight }
  | "--clear" => .ok { o with clear := true }
  | "--colors" | "--color" => .ok { o with colors := true }
  | "--grayscale" => .ok { o with gray := true, colors := true }
  | "--fill" | "--html-fill" => .ok { o with fill := true }
  | "--html" => .ok { o with html := true }
  | "--html-raw" => .ok { o with html := true, raw := true }
  | "--html-no-bold" => .ok { o with bold := false }
  | _ => valued o arg

def parse (args : List String) : String × Except (UInt32 × String) Options := Id.run do
  let mut o : Options := {}
  let mut term : Option Scale := none
  let mut warn := ""
  for a in args do
    if a == "-" || !a.startsWith "-" then
      o := { o with files := a :: o.files }
    else
      if a == "-f" || a == "--term-fit" then term := none
      if a == "--html-fill" then warn := warn ++ "warning: --html-fill has changed to --fill\n"
      match flag o a with
      | .ok next =>
        if [Scale.termWidth,.termHeight,.zoom].contains next.scale then
          term := some next.scale
          o := { next with scale := o.scale }
        else o := next
      | .error err => return (warn,.error err)
  if o.files.isEmpty then return (warn,.error (1,"No files specified.\n\n" ++ help))
  let scale := term.getD o.scale
  return (warn,.ok { o with files := o.files.reverse, scale })

def needsTerm (o : Options) : Bool :=
  (o.width == 0 && o.height == 0) || [Scale.fit,.termWidth,.termHeight,.zoom].contains o.scale

def validate (o : Options) (cols rows : Nat) : Except String Options := do
  let border := if o.border then 2 else 0
  let w := if !needsTerm o then o.width
           else if o.scale == .width || o.scale == .both then 0 else Int.ofNat cols - border
  let h := if !needsTerm o || o.scale == .height then o.height else Int.ofNat rows - border - 1
  let scale := if needsTerm o && o.scale == .fixed then Scale.fit
               else if needsTerm o && o.scale == .width then .both else o.scale
  if o.chars.utf8ByteSize < 2 then throw "You must specify at least two characters in --chars.\n"
  if scale != .both && ((w < 1 && scale != .height && scale != .termHeight) ||
      (h < 1 && scale != .width && scale != .termWidth)) then
    throw "Invalid width or height specified\n"
  if o.red + o.green + o.blue != 1.0 then
    throw "Weights RED + GREEN + BLUE must equal 1.0\n"
  if o.output == "" then throw "Empty output filename.\n"
  return { o with width := w, height := h, scale }

end Jp.Parser

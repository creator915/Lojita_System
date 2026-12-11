import Art.Base
namespace Art.Cli
open Art.Base

def usage : String :=
  "Usage:\n  ascii-image-converter [image paths/urls or piped stdin] [flags]\n\nFlags:\n  -C, --color             Display ascii art with original colors\n                          If 24-bit colors aren't supported, uses 8-bit\n                          (Inverts with --negative flag)\n                          (Overrides --grayscale and --font-color flags)\n                          \n      --color-bg          If some color flag is passed, use that color\n                          on character background instead of foreground\n                          (Inverts with --negative flag)\n                          (Only applicable for terminal display)\n                          \n  -d, --dimensions ints   Set width and height for ascii art in CHARACTER length\n                          e.g. -d 60,30 (defaults to terminal height)\n                          (Overrides --width and --height flags)\n                          \n  -W, --width int         Set width for ascii art in CHARACTER length\n                          Height is kept to aspect ratio\n                          e.g. -W 60\n                          \n  -H, --height int        Set height for ascii art in CHARACTER length\n                          Width is kept to aspect ratio\n                          e.g. -H 60\n                          \n  -m, --map string        Give custom ascii characters to map against\n                          Ordered from darkest to lightest\n                          e.g. -m \" .-+#@\" (Quotation marks excluded from map)\n                          (Overrides --complex flag)\n                          \n  -b, --braille           Use braille characters instead of ascii\n                          Terminal must support braille patterns properly\n                          (Overrides --complex and --map flags)\n                          \n      --threshold int     Threshold for braille art\n                          Value between 0-255 is accepted\n                          e.g. --threshold 170\n                          (Defaults to 128)\n                          \n      --dither            Apply dithering on image for braille\n                          art conversion\n                          (Only applicable with --braille flag)\n                          (Negates --threshold flag)\n                          \n  -g, --grayscale         Display grayscale ascii art\n                          (Inverts with --negative flag)\n                          (Overrides --font-color flag)\n                          \n  -c, --complex           Display ascii characters in a larger range\n                          May result in higher quality\n                          \n  -f, --full              Use largest dimensions for ascii art\n                          that fill the terminal width\n                          (Overrides --dimensions, --width and --height flags)\n                          \n  -n, --negative          Display ascii art in negative colors\n                          \n  -x, --flipX             Flip ascii art horizontally\n                          \n  -y, --flipY             Flip ascii art vertically\n                          \n  -s, --save-img string   Save ascii art as a .png file\n                          Format: <image-name>-ascii-art.png\n                          Image will be saved in passed path\n                          (pass . for current directory)\n                          \n      --save-txt string   Save ascii art as a .txt file\n                          Format: <image-name>-ascii-art.txt\n                          File will be saved in passed path\n                          (pass . for current directory)\n                          \n      --save-gif string   If input is a gif, save it as a .gif file\n                          Format: <gif-name>-ascii-art.gif\n                          Gif will be saved in passed path\n                          (pass . for current directory)\n                          \n      --save-bg ints      Set background color for --save-img\n                          and --save-gif flags\n                          Pass an RGBA value\n                          e.g. --save-bg 255,255,255,100\n                          (Defaults to 0,0,0,100)\n                          \n      --font string       Set font for --save-img and --save-gif flags\n                          Pass file path to font .ttf file\n                          e.g. --font ./RobotoMono-Regular.ttf\n                          (Defaults to Hack-Regular for ascii and\n                           DejaVuSans-Oblique for braille)\n                          \n      --font-color ints   Set font color for terminal as well as\n                          --save-img and --save-gif flags\n                          Pass an RGB value\n                          e.g. --font-color 0,0,0\n                          (Defaults to 255,255,255)\n                          \n      --only-save         Don't print ascii art on terminal\n                          if some saving flag is passed\n                          \n      --formats           Display supported input formats\n                          \n  -h, --help              Help for ascii-image-converter\n                          \n  -v, --version           Version for ascii-image-converter\n\nCopyright © 2021 Zoraiz Hassan <hzoraiz8@gmail.com>\nDistributed under the Apache License Version 2.0 (Apache-2.0)\nFor further details, visit https://github.com/TheZoraiz/ascii-image-converter\n"

def helpText := "This tool converts images into ascii art and prints them on the terminal.\nFurther configuration can be managed with flags.\n\n" ++ usage

def formats := "Supported input formats:\n\nJPEG/JPG\nPNG\nWEBP\nBMP\nTIFF/TIF\nGIF\n\n"

structure Options where
  paths : List String := []
  switches : List String := []
  dims : List Int := []
  width : Int := 0
  height : Int := 0
  threshold : Int := 0
  chars : String := ""
  bg : List Int := []
  fg : List Int := []
  font : String := ""
  png : String := ""
  txt : String := ""
  gif : String := ""
  deriving Inhabited

def Options.has (o : Options) (k : String) := o.switches.contains k

def Options.background (o : Options) : Pixel := match o.bg with
  | [r,g,b,a] => ⟨r.toNat, g.toNat, b.toNat, a.toNat * 255 / 100⟩
  | _ => gray 0

def Options.foreground (o : Options) : Pixel := match o.fg with
  | [r,g,b] => rgb r.toNat g.toNat b.toNat
  | _ => gray 255

def Options.colored (o : Options) : Bool :=
  o.has "color" || o.has "grayscale" || (o.fg != [] && o.fg != [255,255,255])

def names : List (String × String) :=
  [("C","color"), ("d","dimensions"), ("W","width"), ("H","height"),
   ("m","map"), ("b","braille"), ("g","grayscale"), ("c","complex"),
   ("f","full"), ("n","negative"), ("x","flipX"), ("y","flipY"),
   ("s","save-img"), ("h","help"), ("v","version"), ("","color-bg"),
   ("","threshold"), ("","dither"), ("","save-txt"), ("","save-gif"),
   ("","save-bg"), ("","font"), ("","font-color"), ("","only-save"), ("","formats")]

def takesValue (k : String) := ["dimensions","width","height","map","threshold",
  "save-img","save-txt","save-gif","save-bg","font","font-color"].contains k

def quote (s : String) : String :=
  "\"" ++ (((((s.replace "\\" "\\\\").replace "\"" "\\\"").replace "\n" "\\n").replace "\r" "\\r").replace "\t" "\\t") ++ "\""

def invalid (k arg parser v : String) (why : String := "invalid syntax") : String :=
  let a := ((names.find? (·.2 == k)).getD ("","")).1
  let spelling := (if a.isEmpty then "" else "-" ++ a ++ ", ") ++ "--" ++ k
  "invalid argument " ++ quote arg ++ " for " ++ quote spelling ++ " flag: strconv." ++
    parser ++ ": parsing " ++ quote v ++ ": " ++ why

-- ParseInt uses radix detection for scalar flags; slice flags instead use Atoi.
def number (k arg v : String) (scalar : Bool) : Except String Int := do
  let fn := if scalar then "ParseInt" else "Atoi"
  let err := invalid k arg fn v
  let neg := v.startsWith "-"
  let s := if neg || v.startsWith "+" then (v.drop 1).toString else v
  let (radix,skip) := if !scalar then (10,0) else
    match (s.take 2).toString.toLower with
    | "0x" => (16,2)
    | "0o" => (8,2)
    | "0b" => (2,2)
    | _ => (if s.startsWith "0" then 8 else 10,0)
  let digits := (s.drop skip).toString
  if digits.isEmpty then throw err
  let mut sep := skip == 0
  let mut n := 0
  for c in digits.toList do
    if c == '_' && scalar && !sep then
      sep := true
    else
      let d := if c.isDigit then c.toNat - 48 else
        if c.toLower >= 'a' && c.toLower <= 'f' then c.toLower.toNat - 87 else 99
      if d >= radix then throw err
      n := n * radix + d
      if n > 9223372036854775807 + (if neg then 1 else 0) then
        throw (invalid k arg fn v "value out of range")
      sep := false
  if sep then throw err
  return if neg then -Int.ofNat n else Int.ofNat n

def applyOpt (o : Options) (k v : String) : Except String Options := do
  match k with
  | "map" => return {o with chars := v}
  | "font" => return {o with font := v}
  | "save-img" => return {o with png := v}
  | "save-gif" => return {o with gif := v}
  | "save-txt" => return {o with txt := v}
  | "width" => return {o with width := ← number k v v true}
  | "height" => return {o with height := ← number k v v true}
  | "threshold" => return {o with threshold := ← number k v v true}
  | "dimensions" | "save-bg" | "font-color" =>
    let ns ← (v.splitOn ",").mapM fun t => number k v t false
    if k == "dimensions" then return {o with dims := o.dims ++ ns}
    if k == "save-bg" then return {o with bg := o.bg ++ ns}
    return {o with fg := o.fg ++ ns}
  | _ =>
    if ["1","t","T","true","TRUE","True"].contains v then return {o with switches := k :: o.switches}
    if ["0","f","F","false","FALSE","False"].contains v then
      return {o with switches := o.switches.filter (· != k)}
    throw (invalid k v "ParseBool" v)

def shortFlags (o : Options) (s : String) : Except String (Options × Option String) := do
  let mut opts := o
  let mut tail := s
  for c in s.toList do
    let sh := String.singleton c
    let some (_,k) := names.find? (·.1 == sh)
      | throw ("unknown shorthand flag: '" ++ sh ++ "' in -" ++ tail)
    tail := (tail.drop 1).toString
    if tail.startsWith "=" && tail.utf8ByteSize > 1 then
      return (← applyOpt opts k (tail.drop 1).toString, none)
    if takesValue k then
      if tail.isEmpty then return (opts,some k)
      return (← applyOpt opts k tail, none)
    opts ← applyOpt opts k "true"
  return (opts,none)

def parse (argv : List String) : Except String Options := do
  let mut o : Options := {}
  let mut positional := false
  let mut waiting : Option String := none
  let mut prev := ""
  for s in argv do
    if let some k := waiting then
      o ← applyOpt o k s
      waiting := none
    else if positional || !s.startsWith "-" || s == "-" then
      o := {o with paths := s :: o.paths}
    else if s == "--" then positional := true
    else if s.startsWith "--" then
      let t := (s.drop 2).toString
      if t.startsWith "=" || t.startsWith "-" then throw ("bad flag syntax: " ++ s)
      let k := (t.takeWhile (· != '=')).toString
      if !names.any (·.2 == k) then throw ("unknown flag: --" ++ k)
      if t != k then o ← applyOpt o k (t.drop (k.length+1)).toString
      else if takesValue k then waiting := some k
      else o ← applyOpt o k "true"
    else
      let (opts,k) ← shortFlags o (s.drop 1).toString
      o := opts
      waiting := k
    prev := s
  if let some k := waiting then
    let sh := ((names.find? (·.2 == k)).getD ("","")).1
    throw ("flag needs an argument: " ++ if prev.startsWith "--" then "--" ++ k else "'" ++ sh ++ "' in -" ++ sh)
  return {o with paths := o.paths.reverse}

def validate (o : Options) : Option String := Id.run do
  if o.has "help" then return some helpText
  if o.has "version" then return some "v1.13.1\n"
  let err := fun s => some ("Error: " ++ s ++ "\n\n")
  if o.paths.length > 1 && o.paths.any (·.endsWith ".gif") then
    if o.paths.all (·.endsWith ".gif") then
      return err "There are multiple GIFs supplied\nDue to the potential looping nature of GIFs, only one GIF per command is supported"
    return err "There are other inputs along with GIFs\nDue to the potential looping nature of GIFs, non-GIFs must not be supplied alongside"
  if o.has "formats" then return some formats
  if o.paths.isEmpty then return err "Need at least 1 input path/url or piped input\nUse the -h flag for more info"
  if o.paths.contains "-" && o.paths.length > 1 then return err "You cannot pass in piped input alongside other inputs"
  if o.chars.utf8ByteSize == 1 then return some "Need at least 2 characters for --map flag\n\n"
  if !o.dims.isEmpty && o.dims.length != 2 then return err ("requires 2 dimensions, got " ++ toString o.dims.length)
  if o.dims.any (· <= 0) then return err "invalid values for dimensions"
  if o.width != 0 && o.height != 0 then return err "both --width and --height can't be set. Use --dimensions instead"
  if o.width < 0 then return err "invalid value for width"
  if o.height < 0 then return err "invalid value for height"
  let bad := fun (n : Int) => decide (n < 0 ∨ n > 255)
  if !o.bg.isEmpty then
    if o.bg.length != 4 then return err ("--save-bg requires 4 values for RGBA, got " ++ toString o.bg.length)
    if o.bg.any bad || o.bg[3]?.getD 0 > 100 then
      return err "RBG values must be between 0 and 255\nError: Opacity value must be between 0 and 100"
  if !o.fg.isEmpty && o.fg.length != 3 then return err ("--font-color requires 3 values for RGB, got " ++ toString o.fg.length)
  if o.fg.any bad then return err "RBG values must be between 0 and 255"
  if bad o.threshold then return err "threshold must be between 0 and 255"
  if o.has "dither" && !o.has "braille" then return err "image dithering is only reserved for --braille flag"
  if o.has "only-save" && o.png == "" && o.txt == "" && o.gif == "" then
    return err "you need to supply one of --save-img, --save-txt or --save-gif for using --only-save"
  return none

end Art.Cli

import Ditaa.Types
import LojitaCtx.Posix.Types
namespace Ditaa.Arguments
open Ditaa.Types LojitaCtx.Posix

private def usage := r#"usage: java -jar ditaa.jar <INPFILE> [OUTFILE] [-A] [-b <BACKGROUND>] [-d]
       [-E] [-e <ENCODING>] [-h] [--help] [-o] [-r] [-S] [-s <SCALE>]
       [--svg] [--svg-font-url <FONT>] [-T] [-t <TABS>] [-v] [-W]
 -A,--no-antialias              Turns anti-aliasing off.
 -b,--background <BACKGROUND>   The background colour of the image. The
                                format should be a six-digit hexadecimal
                                number (as in HTML, FF0000 for red). Pass
                                an eight-digit hex to define transparency.
                                This is overridden by --transparent.
 -d,--debug                     Renders the debug grid over the resulting
                                image.
 -E,--no-separation             Prevents the separation of common edges of
                                shapes.
 -e,--encoding <ENCODING>       The encoding of the input file.
 -h,--html                      In this case the input is an HTML file.
                                The contents of the <pre
                                class="textdiagram"> tags are rendered as
                                diagrams and saved in the images directory
                                and a new HTML file is produced with the
                                appropriate <img> tags.
    --help                      Prints usage help.
 -o,--overwrite                 If the filename of the destination image
                                already exists, an alternative name is
                                chosen. If the overwrite option is
                                selected, the image file is instead
                                overwriten.
 -r,--round-corners             Causes all corners to be rendered as round
                                corners.
 -S,--no-shadows                Turns off the drop-shadow effect.
 -s,--scale <SCALE>             A natural number that determines the size
                                of the rendered image. The units are
                                fractions of the default size (2.5 renders
                                1.5 times bigger than the default).
    --svg                       Write an SVG image as destination file.
    --svg-font-url <FONT>       SVG font URL.
 -T,--transparent               Causes the diagram to be rendered on a
                                transparent background. Overrides
                                --background.
 -t,--tabs <TABS>               Tabs are normally interpreted as 8 spaces
                                but it is possible to change that using
                                this option. It is not advisable to use
                                tabs in your diagrams.
 -v,--verbose                   Makes ditaa more verbose.
 -W,--fixed-slope               Makes sides of parallelograms and
                                trapezoids fixed slope instead of fixed
                                width.
"#

private def failure (msg : String) (out : String := usage) : Response :=
  { code := 2, out, err := msg ++ "\n" }

private structure Switch where
  short : String
  name : String
  takesValue : Bool

private def switches : List Switch := [
  ⟨"S", "no-shadows", false⟩,
  ⟨"A", "no-antialias", false⟩,
  ⟨"b", "background", true⟩,
  ⟨"d", "debug", false⟩,
  ⟨"E", "no-separation", false⟩,
  ⟨"e", "encoding", true⟩,
  ⟨"",  "help", false⟩,
  ⟨"h", "html", false⟩,
  ⟨"o", "overwrite", false⟩,
  ⟨"r", "round-corners", false⟩,
  ⟨"s", "scale", true⟩,
  ⟨"",  "svg", false⟩,
  ⟨"",  "svg-font-url", true⟩,
  ⟨"T", "transparent", false⟩,
  ⟨"t", "tabs", true⟩,
  ⟨"v", "verbose", false⟩,
  ⟨"W", "fixed-slope", false⟩]

private def shortOpt (c : Char) : Option Switch :=
  switches.find? fun o => o.short == String.singleton c

-- Exact long names win over abbreviations (notably svg vs svg-font-url).
private def longOpts (name : String) : List Switch :=
  if name.isEmpty then []
  else match switches.find? (·.name == name) with
    | some o => [o]
    | none => switches.filter (fun o => o.name.startsWith name)

private abbrev Entry := String × Option String

private structure Scan where
  rev : List Entry := []
  pending : Option Switch := none
  literal : Bool := false
  input : Option String := none
  output : Option String := none

private def missing (o : Switch) : Response :=
  failure ("Missing argument for option: " ++ if o.short.isEmpty then o.name else o.short)

private def unknown (arg : String) : Response :=
  failure ("Unrecognized option: " ++ arg)

private def record (s : Scan) (o : Switch) (v : Option String) : Scan :=
  if o.takesValue && v.isNone then { s with pending := some o }
  else { s with rev := (o.name, v) :: s.rev, pending := none }

private def operand (s : Scan) (arg : String) : Scan :=
  match s.pending with
  | some o => record s o (some arg)
  | none =>
    if s.input.isNone then { s with input := some arg }
    else if s.output.isNone then { s with output := some arg }
    else s

-- A value-taking short option consumes the rest of the cluster, if any.
private def cluster (arg : String) (s : Scan) : List Char → Except Response Scan
  | [] => .ok s
  | c :: cs => do
    let some o := shortOpt c | throw (unknown arg)
    if o.takesValue && !cs.isEmpty then
      return record s o (some (String.ofList cs))
    cluster arg (record s o none) cs

private def step (s : Scan) (arg : String) : Except Response Scan := do
  if s.literal || arg == "-" || !arg.startsWith "-" then return operand s arg
  if arg == "--" then
    if let some o := s.pending then throw (missing o)
    return { s with literal := true }
  let doubleDash := arg.startsWith "--"
  let body := (arg.drop (if doubleDash then 2 else 1)).toString
  let key := (body.takeWhile (· != '=')).toString
  let val := if key == body then none else some (body.drop (key.length + 1)).toString
  let short := if doubleDash then none else key.toList.head?.bind shortOpt
  let matchesLong := longOpts key
  if let some o := s.pending then
    -- Negative numbers and other non-option tokens can be arguments.
    if short.isSome || !matchesLong.isEmpty then throw (missing o)
    return operand s arg
  if !doubleDash && key.length == 1 then
    let some o := short | throw (unknown arg)
    if val.isSome && !o.takesValue then throw (unknown arg)
    return record s o (val.map fun x => "=" ++ x)
  match matchesLong with
  | [o] =>
    if let some argVal := val then
      if !o.takesValue then return operand (record s o none) argVal
    return record s o val
  | [] =>
    if doubleDash || val.isSome then throw (unknown arg)
    if let some o := switches.find? (fun o => o.takesValue && body.startsWith o.name) then
      return record s o (some (body.drop o.name.length).toString)
    cluster arg s body.toList
  | os =>
    let names := String.intercalate "', '" (os.map (·.name))
    throw (failure ("Ambiguous option: '" ++ arg ++ "'  (could be: '" ++ names ++ "')"))

private def scan (args : List String) : Except Response Scan := do
  let s ← args.foldlM step {}
  if let some o := s.pending then throw (missing o)
  return s

private def badNumber (v : String) : Response :=
  failure ("Error: For input string: \"" ++ v ++ "\"")

private def signedInt? (v : String) : Option Int := do
  let neg := v.startsWith "-"
  let digits := if neg || v.startsWith "+" then (v.drop 1).toString else v
  let n ← digits.toNat?
  return if neg then -Int.ofNat n else Int.ofNat n

private def tabsValue (v : String) : Except Response Nat := do
  let some i := signedInt? v | throw (badNumber v)
  if i < -2147483648 || i > 2147483647 then throw (badNumber v)
  return i.toNat

-- Read the decimal significand and exponent separately so e.g. .5, 2. and
-- 1.25e+1 use the same conversion as a decimal literal.
private def decimal? (v : String) : Option Float := do
  let raw := v.toLower
  let raw := if raw.endsWith "f" || raw.endsWith "d" then (raw.dropEnd 1).toString else raw
  let (mantissa, exponent) ← match raw.splitOn "e" with
    | [m] => some (m, (0 : Int))
    | [m, e] => (signedInt? e).map (fun i => (m, i))
    | _ => none
  let (a, b) ← match mantissa.splitOn "." with
    | [l] => some (l, "")
    | [l, r] => some (l, r)
    | _ => none
  let n ← (a ++ b).toNat?
  if n == 0 then return 0.0
  let power := exponent - Int.ofNat b.length
  -- Bound exponent work even for very long exponent strings.
  if power > 308 then return 1.0 / 0.0
  if power < -Int.ofNat (a.length + b.length + 324) then return 0.0
  return OfScientific.ofScientific n (power < 0) power.natAbs

private def scaleValue (v : String) : Except Response Float := do
  let raw := v.trimAscii.toString
  let neg := raw.startsWith "-"
  let mag := if neg || raw.startsWith "+" then (raw.drop 1).toString else raw
  let some x := (match mag with
    | "NaN" => some (0.0 / 0.0 : Float)
    | "Infinity" => some (1.0 / 0.0 : Float)
    | _ => decimal? mag) | throw (badNumber v)
  return if neg then -x else x

private def hexDigit? (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (10 + c.toNat - 'a'.toNat)
  else none

private def background (v : String) : Except Response (String × Nat) := do
  if v.length != 6 && v.length != 8 then
    throw (failure ("Error: Cannot interpret \"" ++ v ++ "\" as background colour. " ++
      "It needs to be a 6- or 8-digit hex number, depending on whether you have " ++
      "transparency or not (same as HTML)."))
  let lower := v.toLower
  if v.length == 8 then
    for i in [:4] do
      let pair := ((v.drop (i*2)).take 2).toString
      if (pair.toLower.toList.mapM hexDigit?).isNone then throw (badNumber pair)
  let some digits := lower.toList.mapM hexDigit? | throw (badNumber v)
  let alpha := if v.length == 6 then 255 else
    (digits.drop 6).foldl (fun n d => 16 * n + d) 0
  return ((lower.take 6).toString, alpha)

-- Locale-independent recognition only. Keep the original spelling for both
-- Config.encoding and the option report; decoding is not part of parsing.
private def supportedEncoding (v : String) : Bool :=
  let n := v.toLower
  ["utf-8", "utf8", "unicode-1-1-utf-8", "utf-16", "utf16", "utf_16", "unicode",
   "utf-16be", "utf_16be", "unicodebigunmarked", "unicodebig",
   "utf-16le", "utf_16le", "unicodelittleunmarked", "unicodelittle",
   "utf-32", "utf_32", "utf-32be", "utf_32be", "utf-32le", "utf_32le",
   "us-ascii", "ascii", "us", "iso646-us", "ansi_x3.4-1968", "cp367", "ibm367",
   "latin1", "l1", "iso_8859-1:1987", "cp819", "ibm819", "latin2", "l2",
   "koi8-r", "koi8_r", "koi8-u", "big5", "big5-hkscs", "gb18030", "gb2312",
   "gbk", "euc-cn", "euc-jp", "euc-kr", "shift_jis", "shift-jis", "sjis",
   "ms_kanji", "windows-31j", "ms932", "iso-2022-jp", "iso-2022-kr", "tis-620",
   "cp437", "ibm437", "cp850", "ibm850", "cp866", "ibm866"].contains n ||
  ["1","2","3","4","5","6","7","8","9","11","13","15","16"].any (fun i =>
    n == "iso-8859-" ++ i || n == "iso8859-" ++ i || n == "iso_8859-" ++ i ||
    n == "iso8859_" ++ i) ||
  ["1250","1251","1252","1253","1254","1255","1256","1257","1258"].any (fun i =>
    n == "windows-" ++ i || n == "cp" ++ i)

private def optionLine (entry : Entry) : String :=
  match entry with
  | (name, none) => name ++ "\n"
  | (name, some v) => name ++ " = " ++ v ++ "\n"

-- Finish syntax checking before honoring help. Look up the first occurrence
-- of each setting, but retain every occurrence in the log in command order.
def parse (args : List String) : Except Response Config := do
  let s ← scan args
  let entries := s.rev.reverse
  let has := fun key => entries.any (fun e => e.1 == key)
  let value := fun key => (entries.find? (fun e => e.1 == key)).bind Prod.snd
  if args.isEmpty || has "help" then throw { out := usage }
  let scale ← scaleValue ((value "scale").getD "1")
  let (bg, alpha) ← background ((value "background").getD "ffffff")
  let tabs ← tabsValue ((value "tabs").getD "8")
  let encoding := value "encoding"
  if let some name := encoding then
    if !supportedEncoding name then throw (failure ("Error: " ++ name) "")
  let transparent := has "transparent"
  let some input := s.input | throw (failure "Error: Please provide the input file filename"
    (usage.replace "<INPFILE> [OUTFILE]" "<inpfile> [outfile]"))
  return {
    input, output := s.output, options := join (entries.map optionLine)
    svg := has "svg", html := has "html", overwrite := has "overwrite"
    debug := has "debug", verbose := has "verbose"
    rounded := has "round-corners", fixed := has "fixed-slope"
    shadows := !has "no-shadows", separate := !has "no-separation"
    antialias := !has "no-antialias", bg
    alpha := if transparent then 0 else alpha
    transparent, font := value "svg-font-url", encoding, tabs, scale
  }

end Ditaa.Arguments

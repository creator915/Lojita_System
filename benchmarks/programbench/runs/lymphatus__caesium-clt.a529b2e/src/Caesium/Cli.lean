import Caesium.Types
namespace Caesium.Cli
open Caesium.Types

-- A key is always the long spelling without its leading dashes.
private def valued : List String :=
  ["quality", "max-size", "width", "height", "long-edge", "short-edge",
   "output", "format", "png-opt-level", "jpeg-chroma-subsampling", "suffix",
   "threads", "overwrite", "min-savings", "verbose"]

private def switches : List String :=
  ["lossless", "no-upscale", "same-folder-as-input", "jpeg-baseline", "zopfli",
   "exif", "keep-dates", "strip-icc", "recursive", "keep-structure", "dry-run",
   "quiet", "help", "version"]

private def shortKey : Char → Option String
  | 'q' => some "quality"
  | 'o' => some "output"
  | 'e' => some "exif"
  | 'R' => some "recursive"
  | 'S' => some "keep-structure"
  | 'd' => some "dry-run"
  | 'O' => some "overwrite"
  | 'Q' => some "quiet"
  | 'h' => some "help"
  | 'V' => some "version"
  | _ => none

private def choices : String → List String
  | "format" => ["jpeg", "png", "gif", "webp", "tiff", "original"]
  | "jpeg-chroma-subsampling" => ["4:4:4", "4:2:2", "4:2:0", "4:1:1", "auto"]
  | "overwrite" => ["all", "never", "bigger"]
  | _ => []

private def label (key : String) : String :=
  if valued.contains key then
    "--" ++ key ++ " <" ++ (key.replace "-" "_").toUpper ++ ">"
  else "--" ++ key

private def possible (key : String) : String :=
  match choices key with
  | [] => ""
  | vs => "\n  [possible values: " ++ String.intercalate ", " vs ++ "]"

private def methods := ["quality", "lossless", "max-size"]
private def outputs := ["output", "same-folder-as-input"]
private def groupLabel (ks : List String) : String :=
  "<" ++ String.intercalate "|" (ks.map label) ++ ">"

private def usage (seen : List String := []) (files : Bool := false)
    (general : Bool := false) : String :=
  let ks := seen.filter fun k => !methods.contains k && !outputs.contains k
  let opts := if general then ["[OPTIONS]"] else ks.map label
  "\n\nUsage: executable " ++ String.intercalate " "
    (opts ++ [groupLabel methods, groupLabel outputs,
              if files then "<FILES>..." else "[FILES]..."])

private abbrev Result (α : Type) := Except (UInt32 × String) α

private def err {α : Type} (msg : String) : Result α :=
  .error (2, "error: " ++ msg ++ "\n\nFor more information, try '--help'.\n")

-- Jaro similarity for suggestions. Match each char at most once
-- within the search window, then compare the two matched subsequences.
private def similarity (input candidate : String) : Nat := Id.run do
  let xs := input.toList.toArray
  let ys := candidate.toList.toArray
  let n := xs.size
  let m := ys.size
  let radius := max n m / 2 - 1
  let mut used := Array.replicate m false
  let mut matched : Array Char := #[]
  for i in [:n] do
    for j in [i-radius:min m (i+radius+1)] do
      if !used[j]! && xs[i]! == ys[j]! then
        used := used.set! j true
        matched := matched.push xs[i]!
        break
  let a := matched.size
  if a == 0 then return 0
  let mut t := 0
  let mut p := 0
  for j in [:m] do
    if used[j]! then
      if ys[j]! != matched[p]! then t := t+1
      p := p+1
  return (a*1000000/n + a*1000000/m + (a-t/2)*1000000/a)/3

private def suggest (s : String) (candidates : List String) : Option String := Id.run do
  let mut best := 700001
  let mut answer := none
  for c in candidates do
    let score := similarity s c
    if score >= best then
      best := score
      answer := some c
  return answer

private def invalid {α : Type} (key value why : String) : Result α :=
  let msg := "invalid value '" ++ value ++ "' for '" ++ label key ++ "'"
  if (choices key).isEmpty then err (msg ++ ": " ++ why)
  else
    let hint := match suggest value (choices key) with
      | some near => "\n\n  tip: a similar value exists: '" ++ near ++ "'"
      | none => ""
    err (msg ++ possible key ++ hint)

private def missingValue {α : Type} (key : String) : Result α :=
  err ("a value is required for '" ++ label key ++ "' but none was supplied" ++ possible key)

private def unsignedText (s : String) : String :=
  if s.startsWith "+" then (s.drop 1).toString else s

private def asNat (s : String) : Option Nat :=
  (unsignedText s).toNat?

private def bounded (key s title : String) (limit : Nat) : Result Nat := do
  let bad := "'" ++ s ++ "' is not a valid number"
  let some i := (unsignedText s).toInt? | invalid key s bad
  if i > (if key == "quality" then 4294967295 else 255) || s.startsWith "-" || s.startsWith "+-" then invalid key s bad
  else if i < 0 || i.toNat > limit then
    invalid key s (title ++ " must be between 0 and " ++ toString limit ++
      ", but got " ++ toString i)
  else return i.toNat

private def unsigned (key s : String) : Result Nat := do
  if s.isEmpty then invalid key s "cannot parse integer from empty string"
  let some n := (unsignedText s).toInt? | invalid key s "invalid digit found in string"
  if n > 9223372036854775807 then invalid key s "number too large to fit in target type"
  else if n < -9223372036854775808 then invalid key s "number too small to fit in target type"
  else if n < 0 || n > 4294967295 then invalid key s (toString n ++ " is not in 0..=4294967295")
  else return n.toNat

-- Parse a decimal as a rational, retaining the base-ten scale for savings.
private def decimal (s : String) : Option (Nat × Nat) := do
  match s.splitOn "." with
  | [whole] => return (← whole.toNat?, 1)
  | [a,b] => return (← (a ++ b).toNat?, 10^b.length)
  | _ => none

private def scale (u : String) : Option Nat := do
  let s := u.trimAscii.toString.toLower
  if s == "b" then return 1
  let unit := if s.endsWith "b" then (s.dropEnd 1).toString else s
  let binary := unit.endsWith "i"
  let key := if binary then (unit.dropEnd 1).toString else unit
  let power ← match key with
    | "k" => some 1
    | "m" => some 2
    | "g" => some 3
    | "t" => some 4
    | "p" => some 5
    | "e" => some 6
    | _ => none
  return (if binary then 1024 else 1000) ^ power

private def bytes (s : String) : Except String Nat := do
  if let some n := asNat s then
    if n < 2^64 then return n
  let digits := (s.takeWhile (fun c => c.isDigit || c == '.')).toString
  let unit := (s.drop digits.length).toString.trimAscii.toString
  let some (num,den) := decimal digits
    | .error ("couldn't parse \"" ++ s ++ "\" into a ByteSize, " ++
        if digits.isEmpty then "cannot parse float from empty string" else "invalid float literal")
  let some factor := scale unit
    | .error ("couldn't parse \"" ++ unit ++ "\" into a known SI unit, Failed to parse unit \"" ++
        (if unit.length <= 3 then unit else (unit.take 3).toString ++ "...") ++ "\"")
  return min (2^64 - 1) (num*factor/den)

private def percentDecimal (s : String) : Option (Nat × Nat) := do
  let unsignedPart := if s.startsWith "-" then (s.drop 1).toString else unsignedText s
  match unsignedPart.toLower.splitOn "e" with
  | [base] => decimal base
  | [base,ex] =>
    let (n,d) ← decimal base
    let i ← (unsignedText ex).toInt?
    let exp := min i.natAbs 1000
    return if i < 0 then (n,d*10^exp) else (n*10^exp,d)
  | _ => none

private def savings (s : String) : Result Savings := do
  let v := s.trimAscii.toString
  if v.endsWith "%" then
    let part := (v.dropEnd 1).toString
    let sign := if part.startsWith "-" then "-" else ""
    let key := (if sign.isEmpty then unsignedText part else (part.drop 1).toString).toLower
    if ["nan","inf","infinity"].contains key then
      invalid "min-savings" s ("Percentage must be between 0 and 100, got " ++
        (if key == "nan" then "NaN" else sign ++ "inf"))
    let some (n,d) := percentDecimal part
      | invalid "min-savings" s ("Invalid percentage value: '" ++ part ++ "'")
    if (n > 0 && part.startsWith "-") || n > 100*d then
      let mut shown := sign ++ toString (n/d)
      if n%d != 0 then
        let frac := ((toString (d+n%d)).drop 1).toString
        shown := shown ++ "." ++ (frac.dropEndWhile (· == '0')).toString
      invalid "min-savings" s ("Percentage must be between 0 and 100, got " ++ shown)
    else return .percent n d
  else
    match bytes v with
    | .ok n => return .bytes n
    | .error _ =>
      invalid "min-savings" s ("Invalid size format: '" ++ v ++
        "'. Use percentage (e.g., '10%'), size with unit (e.g., '100KB', '1MB'), or plain number as bytes")

private def setValue (o : Options) (key s : String) : Result Options := do
  if !(choices key).isEmpty && !(choices key).contains s then
    invalid key s ""
  match key with
  | "quality" => return { o with quality := ← bounded key s "Quality" 100 }
  | "max-size" =>
    match bytes s with
    | .ok n => return { o with maxSize := some n }
    | .error e => invalid key s ("Invalid size format: " ++ e)
  | "width" => return { o with width := ← unsigned key s }
  | "height" => return { o with height := ← unsigned key s }
  | "long-edge" => return { o with longEdge := ← unsigned key s }
  | "short-edge" => return { o with shortEdge := ← unsigned key s }
  | "output" => if s.isEmpty then missingValue key else return { o with output := some s }
  | "format" => return { o with format := s }
  | "png-opt-level" => return { o with pngOptLevel := ← bounded key s "PNG optimization level" 6 }
  | "jpeg-chroma-subsampling" => return { o with chroma := s }
  | "suffix" => return { o with suffix := s }
  | "threads" => return { o with threads := ← unsigned key s }
  | "overwrite" => return { o with overwrite := s }
  | "min-savings" => return { o with minSavings := some (← savings s) }
  | "verbose" => return { o with verbose := ← bounded key s "Verbosity" 3 }
  | _ => err ("unexpected argument '--" ++ key ++ "' found")

-- While scanning, files are collected in reverse. Keep explicit options
-- separate from defaults, in input order, for conflicts and smart usage.
private structure Scan where
  opts : Options := {}
  keys : List String := []
  waiting : Option String := none
  literal : Bool := false

private def unexpected (st : Scan) (arg : String) (near : Option String := none) :
    Result Scan :=
  let keys := match near with
    | none => st.keys
    | some k => if st.keys.contains k then st.keys else st.keys ++ [k]
  let files := !st.opts.files.isEmpty
  let tip := match near with
    | some k => "a similar argument exists: '--" ++ k ++ "'"
    | none => "to pass '" ++ arg ++ "' as a value, use '-- " ++ arg ++ "'"
  err ("unexpected argument '" ++ arg ++ "' found\n\n  tip: " ++ tip ++
    (if !arg.startsWith "--" then usage (general := true) else usage keys files (keys.isEmpty && !files)))

private def setSwitch (o : Options) : String → Options
  | "lossless" => { o with lossless := true }
  | "no-upscale" => { o with noUpscale := true }
  | "jpeg-baseline" => { o with baseline := true }
  | "zopfli" => { o with zopfli := true }
  | "exif" => { o with exif := true }
  | "keep-dates" => { o with keepDates := true }
  | "strip-icc" => { o with stripIcc := true }
  | "recursive" => { o with recursive := true }
  | "keep-structure" => { o with keepStructure := true }
  | "dry-run" => { o with dryRun := true }
  | "quiet" => { o with verbose := 0 }
  | _ => o -- same-folder-as-input is represented by output = none

private def option (st : Scan) (key : String) (attached : Option String)
    (short : Bool) : Result Scan := do
  if let some prev := st.waiting then missingValue prev
  if !valued.contains key then
    if let some s := attached then
      err ("unexpected value '" ++ s ++ "' for '" ++ label key ++ "' found; no more were expected" ++
        usage (st.keys ++ [key]) (!st.opts.files.isEmpty))
  if key == "help" then .error (0, if short then "-h" else "--help")
  if key == "version" then .error (0, "-V")
  if st.keys.contains key then
    err ("the argument '" ++ label key ++ "' cannot be used multiple times" ++
      usage (general := true))
  let next := { st with keys := st.keys ++ [key] }
  if valued.contains key then
    match attached with
    -- A pending option is not yet present for unexpected-argument usage.
    | none => return { st with waiting := some key }
    | some s => return { next with opts := ← setValue st.opts key s }
  else
    return { next with opts := setSwitch st.opts key }

-- The first short option that consumes a value owns the rest of its word.
private def shortOptions (st : Scan) : List Char → Result Scan
  | [] => .ok st
  | c :: rest => do
    let some k := shortKey c | unexpected st ("-" ++ String.singleton c)
    if valued.contains k then
      let val := match rest with
        | [] => none
        | '=' :: cs => some (String.ofList cs)
        | cs => some (String.ofList cs)
      option st k val true
    else shortOptions (← option st k none true) rest

private def scanArg (st : Scan) (arg : String) : Result Scan := do
  if !st.literal && arg.startsWith "-" && arg != "-" then
    if arg == "--" then
      if let some k := st.waiting then missingValue k
      return { st with literal := true }
    if arg.startsWith "--" then
      let word := (arg.drop 2).toString
      let key := (word.takeWhile (· != '=')).toString
      if !valued.contains key && !switches.contains key then
        return ← unexpected st ("--" ++ key) (suggest key (valued ++ switches))
      let val := if key == word then none else some (word.drop (key.length+1)).toString
      return ← option st key val false
    return ← shortOptions st (arg.drop 1).toString.toList
  if let some k := st.waiting then
    return { st with keys := st.keys ++ [k], waiting := none, opts := ← setValue st.opts k arg }
  return { st with opts := { st.opts with files := arg :: st.opts.files } }

private def conflicts (x y : String) : Bool :=
  let edges := ["long-edge", "short-edge"]
  let dims := ["width", "height"]
  let levels := ["verbose", "quiet"]
  x != y && ((methods.contains x && methods.contains y) ||
    (outputs.contains x && outputs.contains y) ||
    (levels.contains x && levels.contains y) ||
    (edges.contains x && (edges.contains y || dims.contains y)) ||
    (dims.contains x && edges.contains y))

private def finish (st : Scan) : ParseResult := do
  if let some key := st.waiting then missingValue key
  let o := st.opts
  let files := !o.files.isEmpty
  for key in st.keys do
    let others := st.keys.filter (conflicts key)
    if !others.isEmpty then
      let desc := match others with
        | [k] => " '" ++ label k ++ "'"
        | ks => ":\n  " ++ String.intercalate "\n  " (ks.map label)
      let keep := st.keys.filter fun k => !others.contains k
      err ("the argument '" ++ label key ++ "' cannot be used with" ++ desc ++ usage keep files)
  let mut missing := []
  if !methods.any st.keys.contains then missing := missing ++ [groupLabel methods]
  if !outputs.any st.keys.contains then missing := missing ++ [groupLabel outputs]
  let used := st.keys
  if !missing.isEmpty then
    err ("the following required arguments were not provided:\n  " ++
      String.intercalate "\n  " missing ++ usage used files)
  return { o with files := o.files.reverse }

-- args excludes argv[0]. Exit-code-zero errors are help/version markers.
def parse (args : List String) : ParseResult := do
  finish (← args.foldlM scanArg ({} : Scan))

end Caesium.Cli


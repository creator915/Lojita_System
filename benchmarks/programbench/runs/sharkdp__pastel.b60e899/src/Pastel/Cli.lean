import Pastel.Args
namespace Pastel.Cli
open Pastel.Args

-- Command-line schema. The same argument descriptions drive acceptance and the
-- usage lines in errors; defaults belong to the command implementations.
private def cmdNames : List String :=
  ["color", "colour", "take", "show", "display", "list", "random", "distinct", "sort-by",
   "sort", "pick", "format", "paint", "gradient", "mix", "colorblind", "set", "saturate",
   "desaturate", "lighten", "darken", "rotate", "complement", "gray", "to-gray",
   "textcolor", "colorcheck", "help"]

private def canonical (s : String) : Option String :=
  match s with
  | "colour" | "take" | "show" | "display" => some "color"
  | "sort" => some "sort-by"
  | _ => if cmdNames.contains s then some s else none

private def sortOrders := ["brightness", "luminance", "hue", "chroma", "random"]
private def spaces := ["Lab", "LCh", "RGB", "HSL", "OkLab"]
private def formats :=
  ["rgb", "rgb-float", "rgb-r", "rgb-g", "rgb-b", "hex", "hsl", "hsl-hue", "hsl-saturation",
   "hsl-lightness", "hsv", "hsv-hue", "hsv-saturation", "hsv-value", "lch", "lch-lightness",
   "lch-chroma", "lch-hue", "oklch", "oklch-lightness", "oklch-chroma", "oklch-hue", "lab",
   "lab-a", "lab-b", "oklab", "oklab-l", "oklab-a", "oklab-b", "luminance", "brightness",
   "ansi-8bit", "ansi-24bit", "ansi-8bit-value", "ansi-8bit-escapecode", "ansi-24bit-escapecode",
   "cmyk", "name"]
private def properties :=
  ["lightness", "hue", "chroma", "lab-a", "lab-b", "oklab-l", "oklab-a", "oklab-b", "red",
   "green", "blue", "hsl-hue", "hsl-saturation", "hsl-lightness", "alpha"]
private def pickers :=
  ["gpick", "xcolor", "wcolor", "grabc", "colorpicker", "chameleon", "kcolorchooser",
   "zenity", "yad", "hyprpicker", "gdbus"]

private structure Switch where
  name : String
  short : String := ""
  param : String := ""
  choices : List String := []
  foldCase : Bool := false
  deriving Inhabited

private def flag (name short : String) : Switch := { name, short }
private def opt (name short param : String) (choices : List String := []) (foldCase : Bool := false) :
    Switch := { name, short, param, choices, foldCase }

private def switches (cmd : String) : List Switch :=
  let userOpts := match cmd with
    | "" => [opt "color-mode" "m" "mode" ["24bit", "8bit", "off", "auto"],
             flag "force-color" "f", opt "color-picker" "" "color-picker" pickers true,
             flag "version" "V"]
    | "distinct" => [opt "metric" "m" "name" ["CIEDE2000", "CIE76"], flag "verbose" "v"]
    | "gradient" => [opt "number" "n" "count", opt "colorspace" "s" "name" spaces true]
    | "list" => [opt "sort" "s" "sort-order" sortOrders]
    | "mix" => [opt "colorspace" "s" "name" spaces true, opt "fraction" "f" "fraction"]
    | "paint" => [opt "on" "o" "bg-color", flag "bold" "b", flag "italic" "i",
                  flag "underline" "u", flag "no-newline" "n"]
    | "random" => [opt "strategy" "s" "strategy" ["vivid", "rgb", "gray", "lch_hue"],
                   opt "number" "n" "count"]
    | "sort-by" => [flag "reverse" "r", flag "unique" "u"]
    | _ => []
  if cmd == "help" then [] else userOpts ++ [flag "help" "h"]

private structure Slot where
  name : String
  required : Bool := false
  many : Bool := false
  choices : List String := []
  foldCase : Bool := false
  deriving Inhabited

private def slots (cmd : String) : List Slot :=
  let colors : Slot := { name := "color", many := true }
  match cmd with
  | "color" | "complement" | "textcolor" | "to-gray" => [colors]
  | "colorblind" =>
    [{ name := "type", required := true, choices := ["prot", "deuter", "trit"], foldCase := true }, colors]
  | "darken" | "desaturate" | "lighten" | "saturate" => [{ name := "amount", required := true }, colors]
  | "rotate" => [{ name := "degrees", required := true }, colors]
  | "distinct" => [{ name := "count" }, colors]
  | "format" => [{ name := "type", choices := formats, foldCase := true }, colors]
  | "gradient" => [{ colors with required := true }]
  | "gray" => [{ name := "lightness", required := true }]
  | "help" => [{ name := "COMMAND", many := true }]
  | "mix" => [{ name := "color", required := true }, colors]
  | "paint" => [{ name := "color", required := true }, { name := "text", many := true }]
  | "pick" => [{ name := "count" }]
  | "set" => [{ name := "property", required := true, choices := properties, foldCase := true },
              { name := "value", required := true }, colors]
  | "sort-by" => [{ name := "sort-order", choices := sortOrders }, colors]
  | _ => []

private def slotAt (cmd : String) (i : Nat) : Option Slot :=
  let ss := slots cmd
  ss[i]? <|> ss.getLast?.filter (·.many)

private def slotLabel (s : Slot) (used : Bool := false) : String :=
  (if used || s.required then "<" ++ s.name ++ ">" else "[" ++ s.name ++ "]") ++
  (if s.many then "..." else "")

private def switchLabel (o : Switch) : String :=
  "--" ++ o.name ++ (if o.param.isEmpty then "" else " <" ++ o.param ++ ">")

-- Smart usage replaces [OPTIONS] with the specific participating switches,
-- and changes explicitly supplied positional slots from [optional] to <used>.
private def usage (cmd : String) (used : List String := []) (npos : Nat := 0)
    (smart : Bool := false) : String := Id.run do
  let mut parts := ["Usage: executable"]
  if !cmd.isEmpty then parts := parts ++ [cmd]
  let os := switches cmd
  if smart then
    for name in used.eraseDups do
      if let some o := os.find? (·.name == name) then
        parts := parts ++ [switchLabel o]
  else if os.length > 1 then
    parts := parts ++ ["[OPTIONS]"]
  if cmd.isEmpty then parts := parts ++ ["<COMMAND>"]
  for (s, i) in (slots cmd).zipIdx do
    parts := parts ++ [slotLabel s (i < npos)]
  return String.intercalate " " parts

private def quote (s : String) := "'" ++ s ++ "'"
private def more := "\n\nFor more information, try '--help'.\n"

private def cliError (body : String) : Output := { err := "error: " ++ body ++ more, rc := 2 }

private def withUsage (body hint showUsage : String) (hasHelp : Bool := true) : Output :=
  let detail := if hint.isEmpty then "" else "\n\n  tip: " ++ hint
  { err := "error: " ++ body ++ detail ++ "\n\n" ++ showUsage ++ (if hasHelp then more else "\n"), rc := 2 }

-- Jaro score on characters, including the transposition term. Suggestions
-- are advisory; accepted names always have to match exactly.
private def score (input candidate : String) : Float := Id.run do
  let a := input.toList
  let b := candidate.toList.toArray
  let na := a.length
  let nb := b.size
  if na == 0 || nb == 0 then return 0
  let radius := max na nb / 2 - 1
  let mut used := Array.replicate nb false
  let mut hits : Array Char := #[]
  for (ch, i) in a.zipIdx do
    for j in [i - radius : min nb (i + radius + 1)] do
      if !used[j]! && ch == b[j]! then
        used := used.set! j true
        hits := hits.push ch
        break
  let m := hits.size
  if m == 0 then return 0
  let mut i := 0
  let mut diff := 0
  for j in [:nb] do
    if used[j]! then
      if hits[i]! != b[j]! then diff := diff + 1
      i := i + 1
  let f := fun (n : Nat) => n.toUInt64.toFloat
  return (f m / f na + f m / f nb + f (m - diff / 2) / f m) / 3

private def suggestions (input : String) (choices : List String) : List String :=
  let ranked := (choices.map fun c => (score input c, c)).filter (fun p => p.1 > 0.7)
  (ranked.mergeSort (fun a b => a.1 ≤ b.1)).map Prod.snd

private def invalidValue (label val : String) (choices : List String) : Output :=
  let msg := if val.isEmpty then "a value is required for " ++ quote label ++ " but none was supplied"
             else "invalid value " ++ quote val ++ " for " ++ quote label
  let possible := if choices.isEmpty then "" else "\n  [possible values: " ++ String.intercalate ", " choices ++ "]"
  let hint := if val.isEmpty then "" else
    match (suggestions val choices).getLast? with
    | some best => "\n\n  tip: a similar value exists: " ++ quote best
    | none => ""
  cliError (msg ++ possible ++ hint)

private def validate (val label : String) (choices : List String) (foldCase : Bool) : Except Output Unit :=
  if choices.isEmpty || choices.any (fun c => if foldCase then c.toLower == val.toLower else c == val)
  then .ok () else .error (invalidValue label val choices)

private abbrev KV := List (String × String)
private abbrev Help := String → Bool → String

-- A detached option value (or a positional) is checked when its binding
-- closes. An attached value closes immediately. Keeping that boundary
-- explicit also distinguishes a missing value from a supplied empty string.
private inductive Pending where
  | waiting (o : Switch)
  | named (o : Switch) (v : String)
  | positional (p : Slot) (v : String)

private structure ScanState where
  cmd : String := ""
  posRev : List String := []
  count : Nat := 0
  optsRev : KV := []
  pending : Option Pending := none
  trailing : Bool := false
  -- A child parses in a fresh option scope. Its own diagnostics (including
  -- help) take precedence over final validation of the parent scope.
  rootOpts : Except Output KV := .ok []

private def addSwitch (s : ScanState) (o : Switch) (v : String) : Except Output ScanState := do
  if (s.optsRev.lookup o.name).isSome then
    throw <| withUsage ("the argument " ++ quote (switchLabel o) ++ " cannot be used multiple times")
      "" (usage s.cmd)
  validate v (switchLabel o) o.choices o.foldCase
  return { s with optsRev := (o.name, v) :: s.optsRev, pending := none }

private def flush (s : ScanState) : Except Output ScanState := do
  match s.pending with
  | none => return s
  | some (.waiting o) => throw <| invalidValue (switchLabel o) "" o.choices
  | some (.named o v) => addSwitch s o v
  | some (.positional p v) =>
    validate v (slotLabel p) p.choices p.foldCase
    return { s with posRev := v :: s.posRev, count := s.count + 1, pending := none }

private def seenCount (s : ScanState) : Nat :=
  match s.pending with
  | some (.positional ..) => s.count + 1
  | _ => s.count

private def optionNames (s : ScanState) : List String := s.optsRev.reverse.map Prod.fst

private def seenOptions (s : ScanState) : List String :=
  let names := optionNames s
  match s.pending with
  | some (.named o _) =>
    if names.contains o.name then names.erase o.name else names ++ [o.name]
  | _ => names

private def unexpected (arg hint displayUsage : String) : Output :=
  withUsage ("unexpected argument " ++ quote arg ++ " found") hint displayUsage

private def asValueTip (cmd arg : String) : String :=
  if (slots cmd).isEmpty then ""
  else "to pass " ++ quote arg ++ " as a value, use " ++ quote ("-- " ++ arg)

private def unrecognized (cmd arg : String) (tips : Bool) : Output :=
  let near := if tips then suggestions arg cmdNames else []
  let hint := match near with
    | [] => ""
    | [x] => "a similar subcommand exists: " ++ quote x
    | _ => "some similar subcommands exist: " ++ String.intercalate ", " (near.map quote)
  withUsage ("unrecognized subcommand " ++ quote arg) hint (usage cmd) (cmd != "help")

private def helpFor (helpText : Help) : List String → Output
  | [] => { out := helpText "" true }
  | name :: rest =>
    match canonical name with
    | none => unrecognized "" name false
    | some cmd => match rest with
      | [] => { out := helpText cmd true }
      | extra :: _ => unrecognized cmd extra false

private def bestOption (cmd name : String) : Option String :=
  (suggestions name ((switches cmd).map (·.name))).getLast?

private def childOptionTip (name : String) (rest : List String) : String := Id.run do
  for arg in rest do
    if canonical arg == some arg then
      if let some key := bestOption arg name then
        return quote (arg ++ " --" ++ key) ++ " exists"
  return ""

private def unknownLong (s : ScanState) (name : String) (rest : List String) : Output :=
  let near := bestOption s.cmd name
  let arg := "--" ++ name
  let hint := match near with
    | some key => "a similar argument exists: " ++ quote ("--" ++ key)
    | none => if s.cmd.isEmpty then childOptionTip name rest else asValueTip s.cmd arg
  let used := seenOptions s ++ near.toList
  let n := seenCount s
  unexpected arg hint (usage s.cmd used n (!used.isEmpty || n > 0))

private def startSwitch (helpText : Help) (s : ScanState) (o : Switch) (attached : Option String)
    (isLong : Bool) : Except Output ScanState := do
  if o.param.isEmpty then
    if let some val := attached then
      throw <| withUsage ("unexpected value " ++ quote val ++ " for " ++ quote (switchLabel o) ++
        " found; no more were expected") ""
        (usage s.cmd (optionNames s ++ [o.name]) s.count true)
  let s ← flush s
  if !o.param.isEmpty then
    match attached with
    | some val => addSwitch s o val
    | none => return { s with pending := some (.waiting o) }
  else if o.name == "help" then throw { out := helpText s.cmd isLong }
  else if o.name == "version" then throw { out := "pastel 0.11.0\n" }
  else addSwitch s o "true"

private def shortCluster (helpText : Help) : List Char → ScanState → Except Output ScanState
  | [], s => .ok s
  | ch :: cs, s => do
    let key := String.singleton ch
    let some o := (switches s.cmd).find? (·.short == key) | do
      let arg := "-" ++ key
      throw <| unexpected arg (asValueTip s.cmd arg) (usage s.cmd)
    if o.param.isEmpty then
      let s ← startSwitch helpText s o none false
      shortCluster helpText cs s
    else
      let val := match cs with
        | [] => none
        | '=' :: v => some (String.ofList v)
        | v => some (String.ofList v)
      startSwitch helpText s o val false

private def longOption (helpText : Help) (s : ScanState) (chars : List Char)
    (rest : List String) : Except Output ScanState := do
  let name := String.ofList (chars.takeWhile (· != '='))
  let some o := (switches s.cmd).find? (·.name == name) | throw <| unknownLong s name rest
  let val := match chars.dropWhile (· != '=') with
    | [] => none
    | _ :: cs => some (String.ofList cs)
  startSwitch helpText s o val true

private def finish (helpText : Help) (s : ScanState) : Except Output Config := do
  let s ← flush s
  if s.cmd.isEmpty then
    if s.optsRev.isEmpty then throw { err := helpText "" false, rc := 2 }
    throw <| withUsage ("'executable' requires a subcommand but one was not provided\n  [subcommands: " ++
      String.intercalate ", " cmdNames ++ "]") "" (usage "")
  let missing := ((slots s.cmd).drop s.count).filter (·.required)
  if !missing.isEmpty then
    throw <| withUsage ("the following required arguments were not provided:" ++
      String.join (missing.map fun p => "\n  " ++ slotLabel p)) "" (usage s.cmd (optionNames s) s.count true)
  let globals ← s.rootOpts
  let c : Config := { cmd := s.cmd, pos := s.posRev.reverse, opts := globals ++ s.optsRev.reverse }
  return { c with mode := if c.flag "force-color" then "24bit" else c.get "color-mode" "auto",
                  picker := (c.get "color-picker").toLower }

-- In the root scope only, a value-taking switch can consume a negative
-- decimal without '='. This is token recognition, not numeric validation:
-- subcommand values such as rotate's angle still need '--' for a leading '-'.
private def numericToken (chars : List Char) : Bool :=
  match chars with
  | [] => false
  | c :: cs =>
    if !c.isDigit then false else
    let tail := cs.dropWhile Char.isDigit
    let tail := match tail with
      | '.' :: ds => ds.dropWhile Char.isDigit
      | ds => ds
    match tail with
    | [] => true
    | e :: ds => (e == 'e' || e == 'E') && !ds.isEmpty && ds.all Char.isDigit

private def scan (helpText : Help) : List String → ScanState → Except Output Config
  | [], s => finish helpText s
  | arg :: rest, s => do
    unless s.trailing do
      match arg.toList with
      | ['-', '-'] => return ← scan helpText rest { s with trailing := true }
      | '-' :: '-' :: cs =>
        let s ← longOption helpText s cs rest
        return ← scan helpText rest s
      | '-' :: c :: cs =>
        if let some (.waiting o) := s.pending then
          if s.cmd.isEmpty && numericToken (c :: cs) then
            return ← scan helpText rest { s with pending := some (.named o arg) }
        let s ← shortCluster helpText (c :: cs) s
        return ← scan helpText rest s
      | _ => pure ()
      if let some (.waiting o) := s.pending then
        return ← scan helpText rest { s with pending := some (.named o arg) }
    if s.cmd.isEmpty then
      let some cmd := canonical arg | throw <| unrecognized "" arg true
      if s.trailing then
        throw <| unexpected arg ("subcommand " ++ quote arg ++
          " exists; to use it, remove the '--' before it") (usage "")
      if cmd == "help" then throw (helpFor helpText rest)
      let globals := (flush s).map fun r => r.optsRev.reverse
      return ← scan helpText rest { cmd, rootOpts := globals }
    let some p := slotAt s.cmd (seenCount s) | throw <| unexpected arg "" (usage s.cmd)
    let s ← flush s
    scan helpText rest { s with pending := some (.positional p arg) }

/-- Parse arguments after argv[0]. An error branch represents a completed
    invocation (including successful help or version requests). -/
def parse (helpText : String → Bool → String) (argv : List String) : Except Output Config :=
  scan helpText argv {}

end Pastel.Cli

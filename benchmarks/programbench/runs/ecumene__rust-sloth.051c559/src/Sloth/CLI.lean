import Sloth.Types
namespace Sloth.CLI

open Sloth.Types

/- One option table per scope. Width is required in image, filenames at the
   root. A required argument that was seen but is waiting for a value is
   different from a required argument that was never mentioned. -/
inductive Key where
  | plain | yaw | pitch | roll | width | height | frames | help | version
  deriving BEq, Inhabited

inductive Scope where
  | root
  | image (needsFile : Bool)

def Key.label : Key → String
  | .plain => "-b"
  | .yaw => "--yaw <x>"
  | .pitch => "--pitch <y>"
  | .roll => "--roll <z>"
  | .width => "-w <width>"
  | .height => "-h <height>"
  | .frames => "--webify <frame count>"
  | .help => "--help"
  | .version => "--version"

def Key.longName : Key → String
  | .yaw => "yaw"
  | .pitch => "pitch"
  | .roll => "roll"
  | .frames => "webify"
  | .help => "help"
  | .version => "version"
  | _ => ""

def Scope.longs : Scope → List Key
  | .root => [.help, .version, .yaw, .pitch, .roll]
  | .image _ => [.help, .version, .frames, .yaw, .pitch, .roll]

def shortKey (sc : Scope) : Char → Option Key
  | 'b' => some .plain
  | 'V' => some .version
  | 'x' => some .yaw
  | 'y' => some .pitch
  | 'z' => some .roll
  | 'h' => some (match sc with | .root => .help | .image _ => .height)
  | 'w' => match sc with | .root => none | .image _ => some .width
  | 'j' => match sc with | .root => none | .image _ => some .frames
  | _ => none

def fileLabel := "<input filename(s)>..."

def Scope.cmd : Scope → String
  | .root => "executable"
  | .image false => "executable image"
  | .image true => "executable " ++ fileLabel ++ " image"

def Scope.fullUsage (sc : Scope) : String :=
  sc.cmd ++ " [FLAGS] [OPTIONS] " ++ match sc with
    | .root => fileLabel ++ " [SUBCOMMAND]"
    | .image _ => Key.width.label

def Scope.helpText (sc : Scope) : String :=
  match sc with
  | .root => String.intercalate "\n" [
      "Sloth 0.1",
      "Mitchell Hynes. <mshynes@mun.ca>",
      "A toy for rendering 3D objects in the command line", "",
      "USAGE:", "    " ++ sc.fullUsage, "",
      "FLAGS:",
      "    -h, --help       Prints help information",
      "    -b               Flags the rasterizer to render without color",
      "    -V, --version    Prints version information", "",
      "OPTIONS:",
      "    -x, --yaw <x>      Sets the object's static X rotation (in radians)",
      "    -y, --pitch <y>    Sets the object's static Y rotation (in radians)",
      "    -z, --roll <z>     Sets the object's static Z rotation (in radians)", "",
      "ARGS:",
      "    <input filename(s)>...    Sets the input file to render", "",
      "SUBCOMMANDS:",
      "    help     Prints this message or the help of the given subcommand(s)",
      "    image    Generates a colorless terminal output as lines of text", ""]
  | .image _ => String.intercalate "\n" [
      "executable-image ",
      "Mitchell Hynes <mitchell.hynes@ecumene.xyz>",
      "Generates a colorless terminal output as lines of text", "",
      "USAGE:", "    " ++ sc.fullUsage, "",
      "FLAGS:",
      "        --help       Prints help information",
      "    -b               Flags the rasterizer to render without color",
      "    -V, --version    Prints version information", "",
      "OPTIONS:",
      "    -j, --webify <frame count>    Generates a portable JS based render of your object for the web",
      "    -h <height>                   Sets the height of the image to generate",
      "    -w <width>                    Sets the width of the image to generate",
      "    -x, --yaw <x>                 Sets the object's static X rotation (in radians)",
      "    -y, --pitch <y>               Sets the object's static Y rotation (in radians)",
      "    -z, --roll <z>                Sets the object's static Z rotation (in radians)", ""]

def Scope.versionText : Scope → String
  | .root => "Sloth 0.1\n"
  | .image _ => "executable-image \n"

def helpHelp := String.intercalate "\n" [
  "executable-help ",
  "Prints this message or the help of the given subcommand(s)", "",
  "USAGE:", "    executable help [subcommand]...", "",
  "ARGS:", "    <subcommand>...    The subcommand whose help message to display", ""]

def diagnostic (msg usage : String) (indent : String := "    ") : Output :=
  { code := 1, err := "error: " ++ msg ++ "\n\nUSAGE:\n" ++ indent ++ usage ++
                      "\n\nFor more information try --help\n" }

def unknownHelp (s : String) : Output :=
  diagnostic ("The subcommand '" ++ s ++ "' wasn't recognized") "executable help <subcommands>..." "\t"

def helpPath : List String → Output
  | [] => { out := Scope.root.helpText }
  | "image" :: [] => { out := (Scope.image false).helpText }
  | "help" :: [] => { out := helpHelp }
  | "image" :: s :: _ | "help" :: s :: _ => unknownHelp s
  | s :: _ => unknownHelp s

/- Score a spelling against a (short) candidate using the Jaro-Winkler
   variant used by this CLI: windowed character matches, an out-of-order
   match penalty, and a common-prefix boost. Numerator and denominator
   keep the strict 0.8 cutoff computable without floating point. -/
def matchingStats (a : List Char) (window : Nat) (b : List (Char × Nat)) : Nat × Nat := Id.run do
  let mut avail := b
  let mut count := 0
  let mut orderErrors := 0
  let mut prev := 0
  let mut i := 0
  for c in a do
    if avail.isEmpty then break
    if let some cj := avail.find? (fun (d, j) =>
        c == d && i - window ≤ j && j ≤ i + window) then
      count := count + 1
      if cj.2 < prev then orderErrors := orderErrors + 1
      prev := cj.2
      avail := avail.erase cj
    i := i + 1
  return (count, orderErrors)

def similarity (a b : String) : Nat × Nat :=
  let xs := a.toList
  let ys := b.toList
  let n := xs.length
  let k := ys.length
  let (m, t) := matchingStats xs (max n k / 2 - 1) ys.zipIdx
  if m == 0 then (0, 1) else
    let den := 3 * n * k * m
    let num := m * m * (n + k) + (m - t) * n * k
    let common := ((xs.zip ys).takeWhile (fun (x,y) => x == y)).length
    (min (10 * den) (10 * num + common * (den - num)), 10 * den)

def suggest {α : Type} (name : α → String) (s : String) (candidates : List α) : Option α := Id.run do
  let mut best := (4, 5)
  let mut answer := none
  for c in candidates do
    let score := similarity s (name c)
    if score.1 * best.2 > best.1 * score.2 then
      best := score
      answer := some c
  return answer

structure Entry where
  key : Key
  count : Nat
  value : Option String

structure Matches where
  fields : List Entry := []
  pending : Option Key := none
  trailing : Bool := false
  filesRev : List String := []

def addEntry (k : Key) (v : Option String) : List Entry → List Entry
  | [] => [⟨k, 1, v⟩]
  | e :: es =>
    if e.key == k then { e with count := e.count + 1, value := e.value <|> v } :: es
    else e :: addEntry k v es

def Matches.record (m : Matches) (k : Key) (v : Option String) : Matches :=
  { m with fields := addEntry k v m.fields,
           pending := if k != .plain && v.isNone then some k else none }

def Matches.supply (m : Matches) (k : Key) (v : String) : Matches :=
  { m with pending := none, fields := m.fields.map fun e =>
    if e.key == k then { e with value := e.value <|> some v } else e }

def Matches.has (m : Matches) (k : Key) : Bool :=
  m.fields.any (fun e => e.key == k)

def Matches.value (m : Matches) (k : Key) : Option String :=
  (m.fields.find? (fun e => e.key == k)).bind Entry.value

def usageKeys : List Key :=
  [.frames, .help, .height, .plain, .version, .width, .yaw, .pitch, .roll]

def usage (sc : Scope) (m : Matches) (extra : Option Key := none) : String :=
  let explicit := usageKeys.filter (fun k => k != .width && (m.has k || extra == some k))
  if explicit.isEmpty then sc.fullUsage else
    let parts := match sc with
      | .root => fileLabel :: explicit.map Key.label
      | .image _ => (usageKeys.filter fun k => k == .width || explicit.contains k).map Key.label
    sc.cmd ++ " " ++ String.intercalate " " parts

def unexpected (sc : Scope) (m : Matches) (s : String) (suffix_ : String := "")
    (extra : Option Key := none) : Output :=
  diagnostic ("Found argument '" ++ s ++ "' which wasn't expected, or isn't valid in this context" ++ suffix_)
    (usage sc m extra)

def badSubcommand (m : Matches) (s correction : String) : Output :=
  diagnostic ("The subcommand '" ++ s ++ "' wasn't recognized\n\tDid you mean '" ++ correction ++
    "'?\n\nIf you believe you received this message in error, try re-running with 'executable -- " ++ s ++ "'")
    (usage .root m)

def green (s : String) := "\x1b[32m" ++ s ++ "\x1b[0m"

def unknownLong (sc : Scope) (m : Matches) (name : String) (rest : List String) : Output :=
  let arg := "--" ++ name
  if let some k := suggest Key.longName name sc.longs then
    unexpected sc m arg ("\n\tDid you mean " ++ green "--" ++ green k.longName ++ "?") (some k)
  else
    match sc with
    | .root =>
      if rest.contains "image" then
        if let some k := suggest Key.longName name (Scope.image false).longs then
          unexpected sc m arg ("\n\tDid you mean to put '" ++ green "--" ++ green k.longName ++
            "' after the subcommand '" ++ green "image" ++ "'?")
        else unexpected sc m arg
      else unexpected sc m arg
    | .image _ => unexpected sc m arg

/- The remainder of a short group belongs to its first value-taking option;
   attached values may start with '-'. In contrast, a separate nontrivial
   dash-prefixed token starts another option even when a value is pending. -/
def attached (tail_ : List Char) : Option String :=
  if tail_.isEmpty then none else some (String.ofList (tail_.dropWhile (· == '=')))

def acceptKey (sc : Scope) (m : Matches) (k : Key) (tail_ : List Char) : Except Output Matches :=
  match k with
  | .help => .error { out := sc.helpText }
  | .version => .error { out := sc.versionText }
  | _ => .ok (m.record k (attached tail_))

def shortGroup (sc : Scope) (m : Matches) : List Char → Except Output Matches
  | [] => .ok m
  | c :: cs =>
    match shortKey sc c with
    | none => .error (unexpected sc m ("-" ++ String.singleton c))
    | some .plain => shortGroup sc (m.record .plain none) cs
    | some k => acceptKey sc m k cs

def longArg (sc : Scope) (m : Matches) (cs : List Char) (rest : List String) : Except Output Matches :=
  let bare := cs.dropWhile (· == '-')
  let name := String.ofList (bare.takeWhile (· != '='))
  match sc.longs.find? (fun k => k.longName == name) with
  | some k => acceptKey sc m k (bare.dropWhile (· != '='))
  | none => .error (unknownLong sc m name rest)

/- Return the unconsumed tail at an image boundary. The parent match table
   remains intact, but it is not consulted while parsing the child. -/
def scan (sc : Scope) (m : Matches) : List String → Except Output (Matches × Option (List String))
  | [] => .ok (m, none)
  | s :: ss => do
    if !m.trailing then
      if s == "--" then return ← scan sc { m with trailing := true } ss
      match s.toList with
      | '-' :: '-' :: cs =>
        let m' ← longArg sc m cs ss
        return ← scan sc m' ss
      | '-' :: c :: cs =>
        let m' ← shortGroup sc m (c :: cs)
        return ← scan sc m' ss
      | _ => pure ()
      if let some k := m.pending then return ← scan sc (m.supply k s) ss
      if let .root := sc then
        if s == "image" then return (m, some ss)
        if s == "help" then throw (helpPath ss)
    match sc with
    | .root =>
      if let some sub := suggest id s ["image", "help"] then throw (badSubcommand m s sub)
      scan sc { m with filesRev := s :: m.filesRev } ss
    | .image _ => throw (unexpected sc m s)

def missing (sc : Scope) (m : Matches) (what : String) : Output :=
  diagnostic ("The following required arguments were not provided:\n    " ++ what) (usage sc m)

def noValue (sc : Scope) (m : Matches) (k : Key) : Output :=
  diagnostic ("The argument '" ++ k.label ++ "' requires a value but none was supplied") (usage sc m)

def validate (sc : Scope) (m : Matches) : Except Output Unit := do
  match sc with
  | .root => if m.filesRev.isEmpty then throw (missing sc m fileLabel)
  | .image _ => if !m.has .width then throw (missing sc m Key.width.label)
  if let some k := m.pending then
    if (m.value k).isNone then throw (noValue sc m k)
  for e in m.fields do
    if e.key != .plain && e.value.isNone then throw (noValue sc m e.key)
    if e.count > 1 then
      throw (diagnostic ("The argument '" ++ e.key.label ++
        "' was provided more than once, but cannot be used multiple times") (usage sc m))

def rootOptions (m : Matches) : Options :=
  { files := m.filesRev.reverse, plain := m.has .plain,
    parentYaw := m.value .yaw, parentPitch := m.value .pitch, parentRoll := m.value .roll }

/-- Parse argv without the executable name. A terminal action (including
    successful help/version) returns its output in the error arm. -/
def parse (args : List String) : Except Output Options := do
  let (parent, child?) ← scan .root {} args
  let base := rootOptions parent
  match child? with
  | none =>
    validate .root parent
    return base
  | some childArgs =>
    let sc := Scope.image parent.filesRev.isEmpty
    let (m, _) ← scan sc {} childArgs
    validate sc m
    validate .root parent
    return { base with
      image := true, width := m.value .width, height := m.value .height,
      frames := m.value .frames, yaw := m.value .yaw, pitch := m.value .pitch,
      roll := m.value .roll }

end Sloth.CLI

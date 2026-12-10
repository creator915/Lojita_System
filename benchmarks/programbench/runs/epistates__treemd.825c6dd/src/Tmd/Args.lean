import Tmd.Types
import Tmd.HelpText
namespace Tmd.Args

open Tmd.Types Tmd.HelpText

private inductive Key where
  | list | tree | filter | level | output | sect | count | setup
  | theme | colorMode | noImages | images | query | queryHelp | queryOutput
  | help | version
  deriving BEq, Inhabited

private structure Switch where
  key : Key
  name : String
  short : Option Char := none
  metavar : String := ""
  choices : List String := []
  deriving Inhabited

private def switches : List Switch := [
  { key := .list, name := "list", short := some 'l' },
  { key := .tree, name := "tree" },
  { key := .filter, name := "filter", metavar := "PATTERN" },
  { key := .level, name := "level", short := some 'L', metavar := "LEVEL" },
  { key := .output, name := "output", short := some 'o', metavar := "OUTPUT",
    choices := ["plain", "json", "tree"] },
  { key := .sect, name := "section", short := some 's', metavar := "HEADING" },
  { key := .count, name := "count" },
  { key := .setup, name := "setup-completions" },
  { key := .theme, name := "theme", metavar := "THEME" },
  { key := .colorMode, name := "color-mode", metavar := "MODE",
    choices := ["auto", "rgb", "256"] },
  { key := .noImages, name := "no-images" },
  { key := .images, name := "images" },
  { key := .query, name := "query", short := some 'q', metavar := "EXPR" },
  { key := .queryHelp, name := "query-help" },
  { key := .queryOutput, name := "query-output", metavar := "FORMAT" },
  { key := .help, name := "help", short := some 'h' },
  { key := .version, name := "version", short := some 'V' }
]

private def Switch.label (sw : Switch) : String :=
  "--" ++ sw.name ++ (if sw.metavar.isEmpty then "" else " <" ++ sw.metavar ++ ">")

private def rootUsage := "executable [OPTIONS] [FILE]... [COMMAND]"
private def atUsage := "executable at-line <LINE>"

private def diagnostic (msg : String) (usage : String := "") : Out := {
  stderr := "error: " ++ msg ++ (if usage.isEmpty then "" else "\n\nUsage: " ++ usage) ++
    "\n\nFor more information, try '--help'.\n"
  code := 2
}

private def helpOut (s : String) : Out := { stdout := s }

private structure State where
  opts : Opts := {}
  filesRev : List String := []
  seenRev : List Switch := []
  pending : Option Switch := none
  positional : Bool := false

private def smartUsage (s : State) (used : List Switch) : String :=
  if used.isEmpty && s.filesRev.isEmpty then rootUsage
  else String.intercalate " " (["executable"] ++ used.map Switch.label ++
    [if s.filesRev.isEmpty then "[FILE]..." else "<FILE>..."])

private def withSwitch (s : State) (sw : Switch) : String :=
  let used := s.seenRev.reverse
  smartUsage s (if used.any (·.key == sw.key) then used else used ++ [sw])

-- Jaro similarity as a fraction. Match within the window first, then count
-- transpositions by comparing the two matched subsequences in order.
private def similarity (x y : String) : Nat × Nat := Id.run do
  let a := x.toList.toArray
  let b := y.toList.toArray
  let radius := max a.size b.size / 2 - 1
  let mut taken := Array.replicate b.size false
  let mut found : Array Char := #[]
  for i in [:a.size] do
    for j in [i-radius:min b.size (i+radius+1)] do
      if !taken[j]! && a[i]! == b[j]! then
        taken := taken.set! j true
        found := found.push a[i]!
        break
  let m := found.size
  if m == 0 then return (0, 1)
  let mut k := 0
  let mut outOfOrder := 0
  for j in [:b.size] do
    if taken[j]! then
      if found[k]! != b[j]! then outOfOrder := outOfOrder + 1
      k := k + 1
  return (m*m*(a.size+b.size) + (m-outOfOrder/2)*a.size*b.size, 3*a.size*b.size*m)

private def suggest {α : Type} (key : α → String) (choices : List α) (bad : String) :
    Option α := Id.run do
  let mut best := none
  let mut top := (7, 10)
  for choice in choices do
    let score := similarity bad (key choice)
    if score.1 * top.2 > top.1 * score.2 then
      best := some choice
      top := score
  return best

private def unexpected (arg usage : String) (asValue : Bool) : Out :=
  let tip := if asValue then "\n\n  tip: to pass '" ++ arg ++ "' as a value, use '-- " ++ arg ++ "'" else ""
  diagnostic ("unexpected argument '" ++ arg ++ "' found" ++ tip) usage

private def unknownLong (name : String) (choices : List Switch) (usage : String)
    (withHint : Switch → String) : Out :=
  match suggest Switch.name choices name with
  | none => unexpected ("--" ++ name) usage true
  | some sw => diagnostic ("unexpected argument '--" ++ name ++ "' found\n\n  tip: a similar argument exists: '--" ++
      sw.name ++ "'") (withHint sw)

private def unexpectedValue (label v usage : String) : Out :=
  diagnostic ("unexpected value '" ++ v ++ "' for '" ++ label ++ "' found; no more were expected") usage

private def valuesNote (sw : Switch) : String :=
  if sw.choices.isEmpty then "" else "\n  [possible values: " ++ String.intercalate ", " sw.choices ++ "]"

private def missing (sw : Switch) : Out :=
  diagnostic ("a value is required for '" ++ sw.label ++ "' but none was supplied" ++ valuesNote sw)

private def invalidChoice (sw : Switch) (v : String) : Out :=
  if v.isEmpty then missing sw else
    let tip := match suggest id sw.choices v with
      | none => ""
      | some x => "\n\n  tip: a similar value exists: '" ++ x ++ "'"
    diagnostic ("invalid value '" ++ v ++ "' for '" ++ sw.label ++ "'" ++ valuesNote sw ++ tip)

private def invalidNum (label v why : String) : Out :=
  diagnostic ("invalid value '" ++ v ++ "' for '" ++ label ++ "': " ++ why)

private def uintValue (label v : String) : Except Out Nat := do
  if v.isEmpty then throw (invalidNum label v "cannot parse integer from empty string")
  let ds := match v.toList with | '+' :: tail => tail | chars => chars
  if ds.isEmpty then throw (invalidNum label v "invalid digit found in string")
  let mut n := 0
  for c in ds do
    if !('0' ≤ c && c ≤ '9') then throw (invalidNum label v "invalid digit found in string")
    n := n * 10 + (c.toNat - '0'.toNat)
    if n > 18446744073709551615 then throw (invalidNum label v "number too large to fit in target type")
  return n

private def noPending (s : State) : Except Out Unit :=
  match s.pending with | some sw => .error (missing sw) | none => .ok ()

-- Commit a flag, or a value-taking option once its complete operand is known.
private def commit (s : State) (sw : Switch) (v : String) (longForm : Bool) : Except Out State := do
  if s.seenRev.any (·.key == sw.key) then
    let usage := rootUsage
    throw (diagnostic ("the argument '" ++ sw.label ++ "' cannot be used multiple times") usage)
  if !sw.choices.isEmpty && !sw.choices.contains v then throw (invalidChoice sw v)
  let o := s.opts
  let o' : Opts ← match sw.key with
    | .list => pure { o with list := true }
    | .tree => pure { o with tree := true }
    | .filter => pure { o with filter := some v }
    | .level => do let n ← uintValue sw.label v; pure { o with level := some n }
    | .output => pure { o with output := v }
    | .sect => pure { o with sect := some v }
    | .count => pure { o with count := true }
    | .setup => pure { o with setup := true }
    | .theme => pure { o with theme := some v }
    | .colorMode => pure { o with colorMode := some v }
    | .noImages => pure { o with noImages := true }
    | .images => pure { o with images := true }
    | .query => pure { o with query := some v }
    | .queryHelp => pure { o with queryHelp := true }
    | .queryOutput => pure { o with queryOutput := v }
    | .help => throw (helpOut (if longForm then longHelp else shortHelp))
    | .version => throw (helpOut Tmd.HelpText.version)
  return { s with opts := o', seenRev := sw :: s.seenRev, pending := none }

-- Only cross-switch conflicts wait until the end, so usage can include
-- other valid switches and positional arguments which followed the conflict.
private def finish (s : State) : Except Out Opts := do
  noPending s
  if s.opts.images && s.opts.noImages then
    let used := s.seenRev.reverse
    if let some first := used.find? (fun w => w.key == .images || w.key == .noImages) then
      let other := if first.key == .images then "no-images" else "images"
      throw (diagnostic ("the argument '" ++ first.label ++ "' cannot be used with '--" ++ other ++ "'")
        (smartUsage s (used.filter (·.name != other))))
  return { s.opts with files := s.filesRev.reverse }

private inductive Token where
  | word (v : String)
  | long (name : String) (attached : Option String)
  | short (first : Char) (rest : List Char)
  | endOptions

private def lex (s : String) : Token :=
  match s.toList with
  | ['-', '-'] => .endOptions
  | '-' :: '-' :: cs =>
    let name := String.ofList (cs.takeWhile (· != '='))
    match cs.dropWhile (· != '=') with
    | [] => .long name none
    | _ :: vs => .long name (some (String.ofList vs))
  | '-' :: c :: cs => .short c cs
  | _ => .word s

private def operand (s : State) (sw : Switch) (attached : Option String) : Except Out State :=
  match attached with
  | none => .ok { s with pending := some sw }
  | some v => commit s sw v true

private def longStep (s : State) (name : String) (attached : Option String) : Except Out State := do
  let some sw := switches.find? (·.name == name)
    | throw (unknownLong name switches rootUsage (withSwitch s))
  noPending s
  if !sw.metavar.isEmpty then operand s sw attached
  else match attached with
    | some v => throw (unexpectedValue sw.label v (withSwitch s sw))
    | none => commit s sw "" true

private def shortStep (s : State) (c : Char) (cs : List Char) : Except Out State := do
  let some sw := switches.find? (·.short == some c)
    | throw (unexpected ("-" ++ String.singleton c) rootUsage true)
  noPending s
  if !sw.metavar.isEmpty then
    operand s sw (match cs with
      | [] => none
      | '=' :: tail => some (String.ofList tail)
      | _ => some (String.ofList cs))
  else
    let s' ← commit s sw "" false
    match cs with
    | [] => pure s'
    | next :: tail => shortStep s' next tail

private def unrecognized (v usage : String) : Out :=
  diagnostic ("unrecognized subcommand '" ++ v ++ "'") usage

private def helpCommand : List String → Except Out Opts
  | [] => .error (helpOut longHelp)
  | ["at-line"] => .error (helpOut atHelp)
  | ["help"] => .error (helpOut helpHelp)
  | "at-line" :: v :: _ => .error (unrecognized v atUsage)
  | "help" :: v :: _ => .error {stderr := "error: unrecognized subcommand '"++v++"'\n\nUsage: executable help [COMMAND]...\n", code := 2}
  | v :: _ => .error (unrecognized v rootUsage)

private def atCommand (s : State) (literal : Bool) : List String → Except Out Opts
  | [] =>
    if s.opts.atLine.isNone then
      .error (diagnostic "the following required arguments were not provided:\n  <LINE>" atUsage)
    else finish s
  | arg :: rest => do
    match (if literal then .word arg else lex arg) with
    | .word v =>
      if s.opts.atLine.isSome then throw (unexpected v atUsage false)
      let n ← uintValue "<LINE>" v
      atCommand { s with opts := { s.opts with atLine := some n } } literal rest
    | .endOptions => atCommand s true rest
    | .short c _ =>
      if c == 'h' then throw (helpOut atShortHelp)
      else throw (unexpected ("-" ++ String.singleton c) atUsage true)
    | .long name attached =>
      let usage := "executable at-line --help <LINE>"
      if name == "help" then
        match attached with
        | some v => throw (unexpectedValue "--help" v usage)
        | none => throw (helpOut atHelp)
      else throw (unknownLong name (switches.filter (·.key == .help)) atUsage (fun _ => usage))

private def go (s : State) : List String → Except Out Opts
  | [] => finish s
  | arg :: rest => do
    match lex arg with
    | .endOptions =>
      noPending s
      finish { s with filesRev := rest.reverse ++ s.filesRev }
    | .long name attached => go (← longStep {s with positional := false} name attached) rest
    | .short c cs => go (← shortStep {s with positional := false} c cs) rest
    | .word v =>
      if let some sw := s.pending then go (← commit s sw v true) rest
      else if !s.positional && v == "help" then helpCommand rest
      else if !s.positional && v == "at-line" then atCommand s false rest
      else go { s with filesRev := v :: s.filesRev, positional := true } rest

/-- Parse argv after the executable name. An early exit carries both streams
    and the intended process status, including successful help/version exits. -/
def parse (args : List String) : Except Out Opts := go {} args

end Tmd.Args


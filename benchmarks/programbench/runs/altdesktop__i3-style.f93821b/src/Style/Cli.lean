import Style.Types
namespace Style.Cli
open Style.Types

def help : String := "i3-style 1.0\nMake your i3 config a bit more stylish\n\nUSAGE:\n    executable [FLAGS] [OPTIONS] [theme]\n\nFLAGS:\n    -h, --help        Prints help information\n    -l, --list-all    Print a list of all available themes\n    -r, --reload      Apply the theme by reloading the config\n    -s, --save        Set the output file to the path of the input file\n    -V, --version     Prints version information\n\nOPTIONS:\n    -c, --config <file>      The config file the theme should be applied to. Defaults to the default i3 location.\n    -o, --output <file>      Apply the theme, attempt to validate the result, and write it to <file>\n    -t, --to-theme <file>    Prints an i3-style theme based on the given config suitable for sharing with others\n                             [default: ]\n\nARGS:\n    <theme>    The theme to use\n"

private def names := ["config","help","list-all","output","reload","save","to-theme","version"]
private def takesValue (s : String) := ["config","output","to-theme"].contains s
private def display (name : String) := "--" ++ name ++ if takesValue name then " <file>" else ""
private def green (s : String) := "\x1b[32m" ++ s ++ "\x1b[0m"

private structure Seen where
  opts : Options := {}
  flags : List String := []
  pending : Option String := none
  positional : Bool := false
  deriving Inhabited

private def usage (items : List String) : String :=
  let chosen := names.filter items.contains
  "USAGE:\n    executable " ++
    (if chosen.isEmpty then "[FLAGS] [OPTIONS] [theme]" else String.intercalate " " (chosen.map display))

private def die (msg : String) (items : List String) : Command :=
  .exit 1 "" ("error: " ++ msg ++ "\n\n" ++ usage items ++ "\n\nFor more information try --help\n")

private def score (a b : String) : Nat := Id.run do
  if a.isEmpty || b.isEmpty then return 0
  let lhs := a.toList.zipIdx
  let rhs := b.toList.zipIdx
  let radius := max lhs.length rhs.length / 2 - 1
  let mut used : List Nat := []
  let mut trans := 0
  let mut previous := 0
  for (c,i) in lhs do
    if let some (_,j) := rhs.find? (fun (d,k) => c == d && k ≤ i + radius && i ≤ k + radius && !used.contains k) then
      used := j :: used
      if j < previous then trans := trans + 1
      previous := j
  let m := used.length
  if m == 0 then return 0
  let unit := 1000000
  let base := (unit*m/lhs.length + unit*m/rhs.length + unit*(m-trans)/m) / 3
  let pre := min 4 (((a.toList.zip b.toList).takeWhile (fun (c,d) => c == d)).length)
  return base + pre * (unit-base) / 10

private def suggest (bad : String) : Option String := Id.run do
  let mut best := 800000
  let mut ans := none
  for k in names do
    let sim := score bad k
    if best < sim then
      best := sim
      ans := some k
  return ans

private def unexpected (st : Seen) (arg : String) (hint : Option String := none) : Command :=
  let extra := match hint with
    | none => ""
    | some name => "\n\tDid you mean " ++ green "--" ++ green name ++ "?"
  die ("Found argument '" ++ arg ++ "' which wasn't expected, or isn't valid in this context" ++ extra)
    (hint.toList ++ st.flags)

private def setValue (st : Seen) (name val : String) : Seen :=
  let o := st.opts
  let o := match name with
    | "config" => {o with config := some val}
    | "output" => {o with output := some val}
    | "to-theme" => {o with toTheme := some val}
    | _ => o
  {st with pending := none, opts := o}

private def recordArg (st : Seen) (name : String) (v : Option String) : Except Command Seen := do
  match name with
  | "help" => throw (.exit 0 help "")
  | "version" => throw (.exit 0 "i3-style 1.0\n" "")
  | _ =>
    let o := st.opts
    let o := match name with
      | "list-all" => {o with listAll := true}
      | "save" => {o with save := true}
      | "reload" => {o with reload := true}
      | "to-theme" => {o with toTheme := some (o.toTheme.getD "")}
      | _ => o
    let wait := if takesValue name then some name else none
    let st := {st with opts := o, flags := name :: st.flags, pending := wait}
    return match v, wait with | some val, some k => setValue st k val | _,_ => st

private def shortName : Char → Option String
  | 'c' => some "config" | 'o' => some "output" | 't' => some "to-theme"
  | 'r' => some "reload" | 's' => some "save" | 'l' => some "list-all"
  | 'h' => some "help" | 'V' => some "version" | _ => none

private def shorts (st : Seen) : List Char → Except Command Seen
  | [] => .ok st
  | ch :: rest => do
    let some k := shortName ch | throw (unexpected st ("-" ++ String.singleton ch))
    if takesValue k then
      let v := if rest.isEmpty then none else some (String.ofList (rest.dropWhile (· == '=')))
      recordArg st k v
    else shorts (← recordArg st k none) rest

private def one (st : Seen) (arg : String) : Except Command Seen := do
  if !st.positional && arg == "--" then return {st with positional := true, pending := none}
  if !st.positional && arg.startsWith "--" then
    let raw := arg.toList.dropWhile (· == '-')
    let name := String.ofList (raw.takeWhile (· != '='))
    let rest := raw.dropWhile (· != '=')
    let v := if rest.isEmpty then none else some (String.ofList (rest.dropWhile (· == '=')))
    if names.contains name then recordArg st name v
    else throw (unexpected st ("--" ++ name) (suggest name))
  else if !st.positional && arg.startsWith "-" && arg != "-" then
    shorts st (arg.toList.drop 1)
  else match st.pending with
    | some k => return setValue st k arg
    | none =>
      if st.opts.theme.isSome then throw (unexpected st arg)
      return {st with opts := {st.opts with theme := some arg}}

private def missing (st : Seen) (name : String) :=
  (name == "config" && st.opts.config.isNone) || (name == "output" && st.opts.output.isNone)

private def finish (st : Seen) : Command := Id.run do
  let items := "to-theme" :: st.flags
  let order := st.pending.toList ++ st.flags.reverse
  for name in order do
    if missing st name then
      return die ("The argument '" ++ display name ++ "' requires a value but none was supplied") items
    if st.flags.count name > 1 then
      return die ("The argument '" ++ display name ++ "' was provided more than once, but cannot be used multiple times") items
  return .run st.opts

def parse (args : List String) : Command :=
  match args.foldlM one ({} : Seen) with
  | .ok st => finish st
  | .error cmd => cmd

end Style.Cli

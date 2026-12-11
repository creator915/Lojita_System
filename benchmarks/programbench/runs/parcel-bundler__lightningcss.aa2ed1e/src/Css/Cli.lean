import Css.Types
namespace Css.Cli

open Css.Types

private def version := "lightningcss 1.0.0-alpha.70\n"

private def usageLine := "executable [OPTIONS] [INPUT_FILE]..."

private def help : String :=
  version ++
  "Devon Govett <devongovett@gmail.com>\nA CSS parser, transformer, and minifier\n\n" ++
  "USAGE:\n    " ++ usageLine ++ "\n\n" ++
  "ARGS:\n    <INPUT_FILE>...    Target CSS file (default: stdin)\n\n" ++
  "OPTIONS:\n" ++
  "        --browserslist\n            \n\n" ++
  "        --bundle\n            \n\n" ++
  "        --css-modules [<CSS_MODULES>]\n" ++
  "            Enable CSS modules in output. If no filename is provided, <output_file>.json will be\n" ++
  "            used. If no --output-file is specified, code and exports will be printed to stdout as\n" ++
  "            JSON\n\n" ++
  "        --css-modules-dashed-idents\n            \n\n" ++
  "        --css-modules-pattern <CSS_MODULES_PATTERN>\n            \n\n" ++
  "        --custom-media\n            Enable parsing custom media queries\n\n" ++
  "    -d, --output-dir <OUTPUT_DIR>\n            Destination directory to output into\n\n" ++
  "        --error-recovery\n            \n\n" ++
  "    -h, --help\n            Print help information\n\n" ++
  "    -m, --minify\n            Minify the output\n\n" ++
  "    -o, --output-file <OUTPUT_FILE>\n            Destination file for the output\n\n" ++
  "        --sourcemap\n            Enable sourcemap, at <output_file>.map\n\n" ++
  "    -t, --targets <TARGETS>\n            \n\n" ++
  "    -V, --version\n            Print version information\n"

private inductive Key where
  | browsers | bundle | modules | dashed | pattern | custom | dir
  | recover | help | mini | out | sourcemap | targets | version
  deriving BEq

private def keys : List Key :=
  [.browsers, .bundle, .modules, .dashed, .pattern, .custom, .dir,
   .recover, .help, .mini, .out, .sourcemap, .targets, .version]

private def Key.long : Key → String
  | .browsers => "browserslist"
  | .bundle => "bundle"
  | .modules => "css-modules"
  | .dashed => "css-modules-dashed-idents"
  | .pattern => "css-modules-pattern"
  | .custom => "custom-media"
  | .dir => "output-dir"
  | .recover => "error-recovery"
  | .help => "help"
  | .mini => "minify"
  | .out => "output-file"
  | .sourcemap => "sourcemap"
  | .targets => "targets"
  | .version => "version"

private def shortKey : Char → Option Key
  | 'd' => some .dir
  | 'h' => some .help
  | 'm' => some .mini
  | 'o' => some .out
  | 't' => some .targets
  | 'V' => some .version
  | _ => none

private def Key.param : Key → String
  | .modules => " [<CSS_MODULES>]"
  | .pattern => " <CSS_MODULES_PATTERN>"
  | .dir => " <OUTPUT_DIR>"
  | .out => " <OUTPUT_FILE>"
  | .targets => " <TARGETS>"
  | _ => ""

private def Key.label (k : Key) : String := "--" ++ k.long ++ k.param

private inductive Group where
  | output | modules | targets
  deriving BEq

private def Group.label : Group → String
  | .output => "<" ++ Key.out.label ++ "|" ++ Key.dir.label ++ ">"
  | .modules => "<" ++ Key.modules.label ++ ">"
  | .targets => "<" ++ Key.targets.label ++ "|" ++ Key.browsers.label ++ ">"

private def Key.group : Key → Option Group
  | .out | .dir => some .output
  | .modules => some .modules
  | .targets | .browsers => some .targets
  | _ => none

private def Key.dependency : Key → Option Group
  | .dashed | .pattern => some .modules
  | .sourcemap => some .output
  | _ => none

-- Occurrences are distinct from final values (a supplied value may be empty).
private structure Args where
  opts : Css.Types.Options := {}
  seen : List Key := []
  filesRev : List String := []
  queriesRev : List String := []

private def Args.note (a : Args) (k : Key) : Args :=
  if a.seen.contains k then a else { a with seen := a.seen ++ [k] }

private def Args.groups (a : Args) := (a.seen.filterMap Key.group).eraseDups

private def Args.missing (a : Args) :=
  (a.seen.filterMap Key.dependency).eraseDups.filter fun g => !a.groups.contains g

private def Args.usage (a : Args) : String :=
  let flags := (a.seen.filter fun k => k.group.isNone).map Key.label
  let groups := (a.missing ++ a.groups).map Group.label
  let inputs := if a.filesRev.isEmpty then [] else ["<INPUT_FILE>..."]
  let parts := flags ++ groups ++ inputs
  let line := if parts.isEmpty then usageLine else "executable " ++ String.intercalate " " parts
  "\n\nUSAGE:\n    " ++ line

private def argError (msg : String) : Response :=
  { status := 2, stderr := "error: " ++ msg ++ "\n\nFor more information try --help\n" }

private def userError (msg : String) : Response :=
  { status := 1, stderr := msg ++ "\n" }

private def validateArgs (a : Args) : Except Response Unit := do
  for k in a.seen do
    if let some g := k.group then
      if let some other := a.seen.find? (fun j => j != k && j.group == some g) then
        throw (argError ("The argument '" ++ k.label ++ "' cannot be used with '" ++
          other.label ++ "'" ++ a.usage))
  unless a.missing.isEmpty do
    let required := String.intercalate "\n    " (a.missing.map Group.label)
    throw (argError ("The following required arguments were not provided:\n    " ++ required ++ a.usage))
  if a.filesRev.length > 1 then
    if a.seen.contains .out then
      throw (userError "Cannot use the --output-file option with multiple inputs. Use --output-dir instead.")
    unless a.seen.contains .dir do
      throw (userError "Cannot output to stdout with multiple inputs. Use --output-dir instead.")

-- Placeholder diagnostics are indexed by UTF-8 byte offset, not character count.
private def validatePattern (pattern : String) : Except Response Unit := do
  let intro := "Error parsing CSS modules pattern: "
  let mut offset := 0
  let mut start := none
  let mut token := ""
  for c in pattern.toList do
    match start with
    | none =>
      if c == '[' then
        start := some offset
        token := "["
    | some i =>
      token := token.push c
      if c == ']' then
        unless ["[local]", "[name]", "[hash]", "[content-hash]"].contains token do
          throw (userError (intro ++ "unknown placeholder \"" ++ token ++ "\" at index " ++ toString i))
        start := none
    offset := offset + c.utf8Size
  if let some i := start then
    throw (userError (intro ++ "unclosed brackets at index " ++ toString i))

-- Clap's long-name suggestions use Jaro-Winkler similarity. Match each
-- character at most once within its window, then compare the two orders.
private def similarity (s t : List Char) : Nat := Id.run do
  let n := s.length
  let m := t.length
  if n == 0 || m == 0 then return 0
  let window := max n m / 2 - 1
  let indexed := t.zipIdx
  let mut used := []
  let mut chars := []
  for (c, i) in s.zipIdx do
    let hit := indexed.find? fun (d, j) =>
      c == d && j + window >= i && i + window >= j && !used.contains j
    if let some (_, j) := hit then
      used := j :: used
      chars := c :: chars
  let h := used.length
  if h == 0 then return 0
  let ordered := (indexed.filter fun p => used.contains p.2).map Prod.fst
  let diff := ((chars.reverse.zip ordered).filter fun p => p.1 != p.2).length
  let common := (((s.zip t).take 4).takeWhile fun p => p.1 == p.2).length
  let unit := 1000000
  let score := (unit * h / n + unit * h / m + unit * (2 * h - diff) / (2 * h)) / 3
  if score <= 700000 then return score
  return score + (unit - score) * common / 10

private def suggest (s : String) : Option Key := Id.run do
  let input := s.toList
  let mut best := 800000
  let mut result := none
  for k in keys do
    let score := similarity input k.long.toList
    if score > best then
      result := some k
      best := score
  return result

private def unknown (a : Args) (bad : String) (hint : Option Key) : Response :=
  let (extra, state) := match hint with
    | none => ("", a)
    | some k => ("\n\n\tDid you mean '--" ++ k.long ++ "'?", a.note k)
  argError ("Found argument '" ++ bad ++ "' which wasn't expected, or isn't valid in this context" ++
    extra ++ "\n\n\tIf you tried to supply `" ++ bad ++ "` as a value rather than a flag, use `-- " ++
    bad ++ "`" ++ state.usage)

private def Args.set (a : Args) (k : Key) (v : String) : Except Response Args := do
  let b := a.note k
  let o := b.opts
  match k with
  | .help => throw { stdout := help }
  | .version => throw { stdout := version }
  | .mini => return { b with opts := { o with mini := true } }
  | .browsers => return { b with opts := { o with browsers := true } }
  | .bundle => return { b with opts := { o with bundle := true } }
  | .recover => return { b with opts := { o with recover := true } }
  | .custom => return { b with opts := { o with custom := true } }
  | .sourcemap => return { b with opts := { o with sourcemap := true } }
  | .dashed => return { b with opts := { o with dashed := true } }
  | .modules => return { b with opts := { o with modules := true, modPath := v } }
  | .out => return { b with opts := { o with out := v } }
  | .dir => return { b with opts := { o with dir := v } }
  | .pattern => return { b with opts := { o with pattern := v } }
  | .targets => return { b with queriesRev := v :: b.queriesRev }

-- The second component names a pending option whose value may be the next word.
private def longArg (a : Args) (word : String) : Except Response (Args × Option Key) := do
  let parts := word.splitOn "="
  let name := parts.headD ""
  let some k := keys.find? (fun x => x.long == name)
    | throw (unknown a ("--" ++ name) (suggest name))
  if parts.tail.isEmpty then
    if !k.param.isEmpty then return (a, some k)
    return (← a.set k "", none)
  let v := String.intercalate "=" parts.tail
  if k.param.isEmpty then
    throw (argError ("The value '" ++ v ++ "' was provided to '" ++ k.label ++
      "' but it wasn't expecting any more values\n\n" ++ usageLine))
  return (← a.set k v, none)

-- The first value-taking short option owns all remaining characters.
private def shortArgs (a : Args) : List Char → Except Response (Args × Option Key)
  | [] => .ok (a, none)
  | c :: cs => do
    let some k := shortKey c
      | throw (unknown a ("-" ++ String.singleton c) none)
    if k.param.isEmpty then
      shortArgs (← a.set k "") cs
    else
      match cs with
      | [] => return (a, some k)
      | '=' :: tail => return (← a.set k (String.ofList tail), none)
      | _ => return (← a.set k (String.ofList cs), none)

private def missingValue (a : Args) (k : Key) : Except Response Args :=
  if k == .modules then a.set k ""
  else .error (argError ("The argument '" ++ k.label ++ "' requires a value but none was supplied"))

private def scan (args : List String) : Except Response Args := do
  let mut state : Args := {}
  let mut pending : Option Key := none
  let mut literal := false
  for word in args do
    if let some k := pending then
      pending := none
      if !word.startsWith "-" || word == "-" then
        state ← state.set k word
        continue
      state ← missingValue state k
    if literal || word == "-" || !word.startsWith "-" then
      state := { state with filesRev := word :: state.filesRev }
    else if word == "--" then
      literal := true
    else
      let (next, key) ← if word.startsWith "--" then
          longArg state (word.drop 2).toString
        else shortArgs state word.toList.tail
      state := next
      pending := key
  match pending with
  | none => return state
  | some k => missingValue state k

/-- Parse arguments excluding argv[0]. Help and version are terminal responses
    with status zero. File access and query resolution belong to the caller. -/
def parse (args : List String) : Except Response Css.Types.Options := do
  let a ← scan args
  validateArgs a
  if a.opts.modules then validatePattern a.opts.pattern
  return { a.opts with
    files := a.filesRev.reverse
    query := String.intercalate "," a.queriesRev.reverse }

end Css.Cli

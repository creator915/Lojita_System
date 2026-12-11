import Amber.Types
import Amber.ConfigToml
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.BufferState
import LojitaCtx.Io.FsLib
namespace Amber.Cli
open Amber.Types LojitaCtx.Posix LojitaCtx.Io

private structure Switch where
  name : String
  description : String
  get : Opts → Bool
  put : Opts → Bool → Opts

private def actionFlags : List Switch := [
  ⟨"key-from-file", "Use file contents of KEYWORD as keyword for search", Opts.keyFromFile, fun o v => {o with keyFromFile := v}⟩,
  ⟨"rep-from-file", "Use file contents of REPLACEMENT as keyword for replacement", Opts.repFromFile, fun o v => {o with repFromFile := v}⟩,
  ⟨"verbose", "Verbose message", Opts.verbose, fun o v => {o with verbose := v}⟩]

private def toggles : List Switch := [
  ⟨"regex", "regular expression search", Opts.regex, fun o v => {o with regex := v}⟩,
  ⟨"column", "column output", Opts.column, fun o v => {o with column := v}⟩,
  ⟨"row", "row output", Opts.row, fun o v => {o with row := v}⟩,
  ⟨"binary", "binary file search", Opts.binary, fun o v => {o with binary := v}⟩,
  ⟨"statistics", "statistics output", Opts.statistics, fun o v => {o with statistics := v}⟩,
  ⟨"skipped", "skipped file output", Opts.skipped, fun o v => {o with skipped := v}⟩,
  ⟨"interactive", "interactive replace", Opts.interactive, fun o v => {o with interactive := v}⟩,
  ⟨"recursive", "recursive directory search", Opts.recursive, fun o v => {o with recursive := v}⟩,
  ⟨"symlink", "symbolic link follow", Opts.symlink, fun o v => {o with symlink := v}⟩,
  ⟨"color", "colored output", Opts.color, fun o v => {o with color := v}⟩,
  ⟨"file", "filename output", Opts.file, fun o v => {o with file := v}⟩,
  ⟨"skip-vcs", "vcs directory ( .hg/.git/.svn ) skip", Opts.skipVcs, fun o v => {o with skipVcs := v}⟩,
  ⟨"skip-gitignore", ".gitignore skip", Opts.skipGitignore, fun o v => {o with skipGitignore := v}⟩,
  ⟨"fixed-order", "output order guarantee", Opts.fixedOrder, fun o v => {o with fixedOrder := v}⟩,
  ⟨"parent-ignore", ".*ignore file search at parent directories", Opts.parentIgnore, fun o v => {o with parentIgnore := v}⟩,
  ⟨"preserve-time", "timestamp preserve", Opts.preserveTime, fun o v => {o with preserveTime := v}⟩]

private def experimental : List Switch := [
  ⟨"tbm", "[Experimental] Enable TBM matcher", Opts.tbm, fun o v => {o with tbm := v}⟩,
  ⟨"sse", "[Experimental] Enable SSE 4.2", Opts.sse, fun o v => {o with sse := v}⟩]

private structure NumberOpt where
  name : String
  unitName : String
  description : String
  get : Opts → Nat
  put : Opts → Nat → Opts

private def numbers : List NumberOpt := [
  ⟨"max-threads", "NUM", "Number of max threads", Opts.maxThreads, fun o n => {o with maxThreads := n}⟩,
  ⟨"size-per-thread", "BYTES", "File size per one thread", Opts.sizePerThread, fun o n => {o with sizePerThread := n}⟩,
  ⟨"bin-check-bytes", "BYTES", "Read size for checking binary", Opts.binCheckBytes, fun o n => {o with binCheckBytes := n}⟩,
  ⟨"mmap-bytes", "BYTES", "[Experimental] Minimum size for using mmap", Opts.mmapBytes, fun o n => {o with mmapBytes := n}⟩]

private def version := "ambr 0.6.0\n"
private def usage := "executable [FLAGS] [OPTIONS] <KEYWORD> <REPLACEMENT> [PATHS]..."

private def align (rows : List (String × String)) : String :=
  let width := rows.foldl (fun w p => max w p.1.length) 0 + 4
  String.join <| rows.map fun (left, right) =>
    left ++ String.ofList (List.replicate (width - left.length) ' ') ++ right ++ "\n"

private def helpText (o : Opts) : String :=
  let plain (sw : Switch) := ("        --" ++ sw.name, sw.description)
  let enabled := (toggles.filter (! ·.get o)).map fun sw =>
    ((if sw.name == "regex" then "    -r, --" else "        --") ++ sw.name,
      "Enable " ++ sw.description)
  let disabled := (toggles.filter (·.get o)).map fun sw =>
    ("        --no-" ++ sw.name, "Disable " ++ sw.description)
  let flagRows := actionFlags.map plain ++ enabled ++ disabled ++ experimental.map plain ++
    [("    -h, --help", "Prints help information"), ("    -V, --version", "Prints version information")]
  let optRows := numbers.map fun n =>
    ("        --" ++ n.name ++ " <" ++ n.unitName ++ ">", n.description ++ " [default: " ++ toString (n.get o) ++ "]")
  version ++ "\nUSAGE:\n    " ++ usage ++ "\n\nFLAGS:\n" ++ align flagRows ++ "\nOPTIONS:\n" ++ align optRows ++
    "\nARGS:\n    <KEYWORD>        Keyword for search\n    <REPLACEMENT>    Keyword for replace\n    <PATHS>...       Search paths\n"

private def numByName (name : String) := numbers.find? (·.name == name)

private def display (name : String) : String :=
  match numByName name with
  | some n => "--" ++ name ++ " <" ++ n.unitName ++ ">"
  | none => "--" ++ name

private def smartUsage (names : List String) : String :=
  if names.isEmpty then usage else
    let sorted := names.eraseDups.mergeSort (fun a b => decide (a ≤ b))
    "executable <KEYWORD> <REPLACEMENT> " ++ String.intercalate " " (sorted.map display)

private def failure (info : String) : ParseResult := .stop 1 "" ("error: " ++ info ++ "\n")
private def withUsage (info : String) (names : List String) : ParseResult :=
  failure (info ++ "\n\nUSAGE:\n    " ++ smartUsage names ++ "\n\nFor more information try --help")

private def findSwitch (name : String) : Option (Switch × Bool) :=
  if name.startsWith "no-" then
    (toggles.find? (·.name == (name.drop 3).toString)).map (·, false)
  else
    ((actionFlags ++ toggles ++ experimental).find? (·.name == name)).map (·, true)

private def knownNames : List String :=
  (actionFlags ++ toggles).map Switch.name ++ toggles.map (fun t => "no-" ++ t.name) ++
    experimental.map Switch.name ++ numbers.map NumberOpt.name ++ ["help", "version"]

-- Match characters in the Jaro window, preserving the order on each side.
private def matchLetters (right : List (Char × Nat)) (radius : Nat) :
    List Char → Nat → List Nat → List Char → List Nat × List Char
  | [], _, used, letters => (used, letters.reverse)
  | ch :: rest, i, used, letters =>
    match right.find? (fun (r, j) =>
      ch == r && j + radius ≥ i && i + radius ≥ j && !used.contains j) with
    | none => matchLetters right radius rest (i+1) used letters
    | some (_, j) => matchLetters right radius rest (i+1) (j::used) (ch::letters)

private def commonPrefix : List Char → List Char → Nat
  | x::xs, y::ys => if x == y then 1 + commonPrefix xs ys else 0
  | _, _ => 0

-- A scaled integer score keeps ranking independent of floating point.
private def similarity (left right : String) : Nat := Id.run do
  if left == right then return 1000000
  let a := left.toList
  let b := right.toList
  let indexed := b.zipIdx
  let (indices, la) := matchLetters indexed (max a.length b.length / 2 - 1) a 0 [] []
  let m := indices.length
  if m == 0 then return 0
  let lb := (indexed.filter (fun p => indices.contains p.2)).map Prod.fst
  let mismatches := ((la.zip lb).filter (fun (x,y) => x != y)).length
  let jaro := (1000000*m/a.length + 1000000*m/b.length + 1000000*(2*m-mismatches)/(2*m))/3
  let p := min 4 (commonPrefix a b)
  return if jaro > 700000 then jaro + p * (1000000 - jaro) / 10 else jaro

private def suggestion (word : String) : Option String :=
  let best := knownNames.foldl (fun (best : Nat × Option String) n =>
    let d := similarity word n
    if d > best.1 then (d, some n) else best) (800000, none)
  best.2

private def unexpected (arg : String) (names : List String) (hint : Option String := none) : ParseResult :=
  let msg := "Found argument '" ++ arg ++ "' which wasn't expected, or isn't valid in this context"
  match hint with
  | none => withUsage msg names
  | some n =>
    withUsage (msg ++ "\n\tDid you mean \x1b[32m--\x1b[0m\x1b[32m" ++ n ++ "\x1b[0m?") (n :: names)

private def uMax : Nat := 18446744073709551615

private def readDigits (n : Nat) : List Char → Except String Nat
  | [] => .ok n
  | c :: cs =>
    if !c.isDigit then .error "invalid digit found in string" else
      let v := n*10 + (c.toNat - '0'.toNat)
      if v > uMax then .error "number too large to fit in target type" else readDigits v cs

private def readUnsigned (x : String) : Except String Nat :=
  match x.toList with
  | [] => .error "cannot parse integer from empty string"
  | ['+'] => .error "invalid digit found in string"
  | '+'::cs => readDigits 0 cs
  | cs => readDigits 0 cs

private structure Occurrence where
  name : String
  value : Option String := none

private structure Scan where
  seen : List Occurrence := []   -- newest first
  pos : List String := []       -- newest first
  waiting : Bool := false
  literal : Bool := false

private def remember (s : Scan) (name : String) (val : Option String := none) (wait := false) : Scan :=
  {s with seen := ⟨name, val⟩ :: s.seen, waiting := wait}

private def shortArgs (defaults : Opts) : Scan → List Char → Except ParseResult Scan
  | st, [] => .ok st
  | st, c :: cs => match c with
    | 'r' => shortArgs defaults (remember st "regex") cs
    | 'V' => .error (.stop 0 version "")
    | 'h' => .error (.stop 0 (helpText defaults) "")
    | _ => .error (unexpected ("-" ++ String.singleton c) (st.seen.map Occurrence.name))

private def consume (defaults : Opts) (st : Scan) (word : String) : Except ParseResult Scan :=
  if st.literal || !word.startsWith "-" || word == "-" then
    match st.waiting, st.seen with
    | true, first :: rest => .ok {st with seen := {first with value := some word} :: rest, waiting := false}
    | _, _ => .ok {st with pos := word :: st.pos}
  else if word == "--" then .ok {st with literal := true, waiting := false}
  else if word.startsWith "--" then
    let cs := word.toList.drop 2
    let name := String.ofList (cs.takeWhile (· != '='))
    let val := (cs.dropWhile (· != '=')).tail?.map String.ofList
    if name == "help" then .error (.stop 0 (helpText defaults) "")
    else if name == "version" then .error (.stop 0 version "")
    else if (numByName name).isSome then .ok (remember st name val val.isNone)
    else if (findSwitch name).isSome then .ok (remember st name)
    else .error (unexpected ("--" ++ name) (st.seen.map Occurrence.name) (suggestion name))
  else shortArgs defaults {st with waiting := false} (word.toList.drop 1)

private def checkOne (defaults : Opts) (o : Opts) (a : Occurrence) : Except ParseResult Opts :=
  match numByName a.name with
  | some n => match a.value with
    | none => .ok o
    | some str => match readUnsigned str with
      | .ok v => .ok (n.put o v)
      | .error why => .error (failure ("Invalid value for '" ++ display a.name ++ "': " ++ why))
  | none => match findSwitch a.name with
    | some (sw, v) => .ok (if sw.get defaults == v then o else sw.put o v)
    | none => .ok o

private def finish (defaults : Opts) (s : Scan) : ParseResult := Id.run do
  let used := s.seen.reverse
  let keys := used.map Occurrence.name
  let names := keys ++ numbers.map NumberOpt.name
  let positions := s.pos.reverse
  let missing := (["<KEYWORD>", "<REPLACEMENT>"] : List String).drop positions.length
  if !missing.isEmpty then
    return withUsage ("The following required arguments were not provided:\n    " ++ String.intercalate "\n    " missing) names
  for k in keys do
    if keys.count k > 1 then
      return withUsage ("The argument '" ++ display k ++ "' was provided more than once, but cannot be used multiple times") names
  match used.foldlM (checkOne defaults) defaults with
  | .error r => return r
  | .ok o => match positions with
    | k :: r :: ps => return .run {o with key := k, rep := r, paths := ps}
    | _ => return withUsage "The following required arguments were not provided:\n    <REPLACEMENT>" names

/-- Parse argv after the config file has selected the defaults. -/
def parseArgs (args : List String) (defaults : Opts) : ParseResult :=
  match args.foldlM (consume defaults) ({} : Scan) with
  | .error result => result
  | .ok st => finish defaults st

private def applyField (o : Opts) (field : String × Amber.ConfigToml.Scalar) : Option Opts := do
  if field.1.contains "-" then return o
  let name := field.1.replace "_" "-"
  if let some sw := toggles.find? (·.name == name) then
    match field.2 with
    | .boolean b => some (sw.put o b)
    | _ => none
  else some o

/-- A malformed configuration is silent and never leaves half-applied defaults. -/
def configDefaults (data : Bytes) : Opts := Id.run do
  let some cfg := String.fromUTF8? data.toByteArray | return {}
  let some fields := Amber.ConfigToml.parse? cfg | return {}
  return (fields.reverse.foldlM applyField ({} : Opts)).getD {}

/-- The home dotfile takes precedence even when XDG_CONFIG_HOME is set. -/
def configPaths (env : List (String × String)) : List String :=
  let lookup (key : String) :=
    ((env.find? (·.1 == key)).map Prod.snd).filter (fun v => !v.isEmpty)
  let join (dir name : String) := dir ++ (if dir.endsWith "/" then "" else "/") ++ name
  let home := lookup "HOME"
  let config := (lookup "XDG_CONFIG_HOME").orElse (fun _ => home.map (join · ".config"))
  (home.map (join · ".ambr.toml")).toList ++
    (config.map (join · "amber/ambr.toml")).toList ++ ["/etc/amber/ambr.toml"]

private def loadDefaults (paths : List String) :
    PosixMachine CoreCaps (List String × Option (Fd × ReadProgress)) Opts :=
  ⟨(paths, none), fun
    | ([], _) => .pure (.inr {})
    | (p :: ps, reader) =>
      ((FsLib.readFileAll hIo hFs (b p)).step reader).bind fun
        | .inl next => .pure (.inl (p::ps, next))
        | .inr (.ok data) => .pure (.inr (configDefaults data))
        | .inr _ => .pure (.inl (ps, none))⟩

/-- Arguments exclude argv[0]; file-valued operands stay as filenames in .run. -/
def parse (args : List String) (env : List (String × String)) :=
  (loadDefaults (configPaths env)).map (parseArgs args)

end Amber.Cli

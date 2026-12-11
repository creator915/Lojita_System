import Nom.Types
namespace Nom.CLI

open Nom.Types

private inductive ValueKey where
  | dir | depth | generate | map | maxDepth | regex | sort
  deriving BEq

private inductive Switch where
  | noExtension | mkdir | quiet | test | overwrite
  deriving BEq

private inductive Key where
  | value (key : ValueKey)
  | flag (key : Switch)
  | help | version
  deriving BEq

private structure Info where
  short : Option Char
  name : String
  param : String
  blurb : String
  aliasName : Option String

private def info : Key → Info
  | .value .dir => ⟨some 'd', "dir", " <PATH>", "Sets the working directory", none⟩
  | .value .depth => ⟨none, "depth", " <DEPTH>", "Optional value to overwrite inferred subdirectory depth value in 'regex' mode", none⟩
  | .flag .noExtension => ⟨some 'E', "no-extension", "", "Does not preserve the extension of input files in 'sort' and 'regex' options", none⟩
  | .value .generate => ⟨some 'g', "generate", " <PATH>", "Stores a JSON map file in '<PATH>' after renaming files", none⟩
  | .help => ⟨some 'h', "help", "", "Print help", none⟩
  | .flag .mkdir => ⟨some 'k', "mkdir", "", "Recursively creates all parent directories of '<OUTPUT>' if they are missing", none⟩
  | .value .map => ⟨some 'm', "map", " <PATH>", "Sets the path of map file to be used for renaming files", some "from-file"⟩
  | .value .maxDepth => ⟨none, "max-depth", " <DEPTH>", "Optional value to set the maximum of subdirectory depth value in 'regex' mode", none⟩
  | .flag .quiet => ⟨some 'q', "quiet", "", "Does not print the map table to stdout", none⟩
  | .value .regex => ⟨some 'r', "regex", " <PATTERN>", "Regex pattern to match by filenames", none⟩
  | .value .sort => ⟨some 's', "sort", " <ORDER>", "Sets the order of natural sorting (by name) to rename files using enumerator", none⟩
  | .flag .test => ⟨some 't', "test", "", "Runs in test mode without renaming actual files", some "dry-run"⟩
  | .version => ⟨some 'V', "version", "", "Print version", none⟩
  | .flag .overwrite => ⟨some 'w', "overwrite", "", "Overwrites output files, otherwise, a '_' is prepended to filename", none⟩

private def keys : List Key := [
  .value .dir, .value .depth, .flag .noExtension, .value .generate, .help, .flag .mkdir,
  .value .map, .value .maxDepth, .flag .quiet, .value .regex, .value .sort, .flag .test,
  .version, .flag .overwrite]

private def label (k : Key) : String := "--" ++ (info k).name ++ (info k).param

private def allUsage := "executable [OPTIONS] [[SOURCE] OUTPUT]..."
private def sortChoices := "[possible values: asc, desc]"

private def optionHelp (long : Bool) (k : Key) : String :=
  let m := info k
  let lhs := (match m.short with
    | some c => "  -" ++ String.singleton c ++ ", "
    | none => "      ") ++ label k
  let desc := if k == .help then
      m.blurb ++ (if long then " (see a summary with '-h')" else " (see more with '--help')")
    else m.blurb
  let extra := match m.aliasName with
    | some a => (if long then "\n          \n          " else " ") ++ "[aliases: --" ++ a ++ "]"
    | none => if k == .value .sort then
          if long then "\n\n          Possible values:\n          - asc:  Sort in ascending order\n          - desc: Sort in descending order"
          else " " ++ sortChoices
        else ""
  lhs ++ (if long then "\n          " else String.ofList (List.replicate (27 - lhs.length) ' ')) ++ desc ++ extra

private def helpText (long : Bool) : String :=
  "Batch rename utility for developers\n\nUsage: " ++ allUsage ++ "\n\nArguments:\n  [[SOURCE] OUTPUT]..." ++
  (if long then "\n          " else "  ") ++
  "OUTPUT is the pattern to be used for renaming files, and SOURCE is the optional regex pattern to match by filenames. SOURCE has the same function as -r option\n\nOptions:\n" ++
  String.intercalate (if long then "\n\n" else "\n") (keys.map (optionHelp long)) ++
  "\n\nOUTPUT pattern accepts placeholders that have the format of '{G:P}' where 'G' is the captured group and 'P' is the padding of digits with `0`. Please refer to https://github.com/yaa110/nomino for more information.\n"

private def clapError (body : String) : Parsed :=
  .stop 2 "" ("error: " ++ body ++ "\n\nFor more information, try '--help'.\n")

private def missing (k : ValueKey) : Parsed :=
  clapError ("a value is required for '" ++ label (.value k) ++ "' but none was supplied" ++
    if k == .sort then "\n  " ++ sortChoices else "")

private def duplicate (k : Key) : Parsed :=
  clapError ("the argument '" ++ label k ++ "' cannot be used multiple times\n\nUsage: " ++ allUsage)

private def smartUsage (seenRev : List Key) (required : Bool) : String :=
  "executable" ++ String.join (seenRev.reverse.map fun k => " " ++ label k) ++
  (if required then " <[SOURCE] OUTPUT>..." else " [[SOURCE] OUTPUT]...")

-- Integer Jaro score for clap-style typo hints. The second string is always a short
-- name from the CLI vocabulary, so the used-index list is bounded by that vocabulary.
private def similarity (s t : String) : Nat := Id.run do
  let a := s.length
  let b := t.length
  -- Even matching every character of the shorter name cannot exceed 0.7 here.
  if max a b ≥ 10 * min a b then return 0
  let radius := (max a b) / 2 - 1
  let target := t.toList.zipIdx
  let step := fun (st : Nat × List (Char × Nat)) (c : Char) =>
    let i := st.1
    let found := target.find? fun (x,j) =>
      c == x && j ≤ i + radius && i ≤ j + radius && !(st.2.any fun p => p.2 == j)
    (i + 1, match found with | some p => p :: st.2 | none => st.2)
  let matched := (s.toList.foldl step (0, [])).2.reverse
  let m := matched.length
  if m == 0 then return 0
  let inTargetOrder := target.filter fun p => matched.any fun q => p.2 == q.2
  let unpaired := ((matched.zip inTargetOrder).filter fun p => p.1.1 != p.2.1).length
  return (100000 * (m*m*(a+b) + a*b*(m - unpaired/2))) / (3*a*b*m)

private def closest {α : Type} (s : String) (opts : List (String × α)) : Option (String × α) :=
  (opts.foldl (fun (st : Nat × Option (String × α)) p =>
    let score := similarity s p.1
    if st.1 < score then (score, some p) else st) (69999, none)).2

private def longNames : List (String × Key) :=
  keys.flatMap fun k =>
    ((info k).name, k) :: (match (info k).aliasName with | some a => [(a, k)] | none => [])

private def withKey (seenRev : List Key) (k : Key) : List Key :=
  if seenRev.contains k then seenRev else k :: seenRev

private def unexpected (tok : String) (hint : Option (String × Key)) (seenRev : List Key) : Parsed :=
  let (tip, usage) := match hint with
    | some (name, k) =>
      ("a similar argument exists: '--" ++ name ++ "'", smartUsage (withKey seenRev k) false)
    | none => ("to pass '" ++ tok ++ "' as a value, use '-- " ++ tok ++ "'", allUsage)
  clapError ("unexpected argument '" ++ tok ++ "' found\n\n  tip: " ++ tip ++ "\n\nUsage: " ++ usage)

private def extraValue (seenRev : List Key) (k : Key) (v : String) : Parsed :=
  clapError ("unexpected value '" ++ v ++ "' for '" ++ label k ++ "' found; no more were expected\n\nUsage: " ++
    smartUsage (withKey seenRev k) false)

private def invalidOrder (v : String) : Parsed :=
  let hint := match closest v [("asc", ()), ("desc", ())] with
    | some (name, _) => "\n\n  tip: a similar value exists: '" ++ name ++ "'"
    | none => ""
  clapError ("invalid value '" ++ v ++ "' for '" ++ label (.value .sort) ++ "'\n  " ++ sortChoices ++ hint)

private def readDigits (acc : Nat) : List Char → Except String Nat
  | [] => .ok acc
  | c :: cs =>
    if !c.isDigit then .error "invalid digit found in string"
    else
      let n := acc * 10 + (c.toNat - '0'.toNat)
      if n > 18446744073709551615 then .error "number too large to fit in target type"
      else readDigits n cs

private def readDepth (s : String) : Except String Nat :=
  match s.toList with
  | [] => .error "cannot parse integer from empty string"
  | ['+'] => .error "invalid digit found in string"
  | '+' :: cs => readDigits 0 cs
  | cs => readDigits 0 cs

private structure Scan where
  cfg : Config := {}
  posRev : List String := []
  seenRev : List Key := []
  pending : Option ValueKey := none

private def record (s : Scan) (k : Key) (cfg : Config) : Scan :=
  { s with cfg := cfg, seenRev := k :: s.seenRev, pending := none }

private def takeValue (s : Scan) (k : ValueKey) (v : String) : Except Parsed Scan :=
  if s.seenRev.contains (.value k) then .error (duplicate (.value k))
  else if v.isEmpty && [ValueKey.dir, .generate, .map].contains k then .error (missing k)
  else
  let c := s.cfg
  let save := fun c' => Except.ok (record s (.value k) c')
  match k with
  | .dir => save { c with dir := v }
  | .regex => save { c with regex := some v }
  | .generate => save { c with generate := some v }
  | .map => save { c with mapPath := some v }
  | .sort =>
    let order := v.toLower
    if order == "asc" || order == "desc" then save { c with sort := some order }
    else if v.isEmpty then .error (missing .sort)
    else .error (invalidOrder v)
  | .depth | .maxDepth =>
    match readDepth v with
    | .ok n => save (if k == .depth then { c with depth := some n } else { c with maxDepth := some n })
    | .error why => .error (clapError ("invalid value '" ++ v ++ "' for '" ++ label (.value k) ++ "': " ++ why))

private def setSwitch (c : Config) : Switch → Config
  | .noExtension => { c with noExtension := true }
  | .mkdir => { c with mkdir := true }
  | .quiet => { c with quiet := true }
  | .test => { c with test := true }
  | .overwrite => { c with overwrite := true }

-- A recognised new key closes any previous pending option. An unrecognised key
-- instead has its own "unexpected argument" diagnostic (notably --depth -1).
private def onKey (s : Scan) (k : Key) (attached : Option String) (long : Bool) : Except Parsed Scan :=
  if let some old := s.pending then .error (missing old) else
  match k, attached with
  | .value vk, some v => takeValue s vk v
  | .value vk, none => .ok { s with pending := some vk }
  | _, some v => .error (extraValue s.seenRev k v)
  | .help, none => .error (.stop 0 (helpText long) "")
  | .version, none => .error (.stop 0 "nomino 1.6.4\n" "")
  | .flag sw, none =>
    if s.seenRev.contains k then .error (duplicate k)
    else .ok (record s k (setSwitch s.cfg sw))

private def longKey (cs : List Char) (s : Scan) : Except Parsed Scan :=
  let name := String.ofList (cs.takeWhile (· != '='))
  match longNames.find? (fun p => p.1 == name) with
  | none => .error (unexpected ("--" ++ name) (closest name longNames) s.seenRev)
  | some (_, k) =>
    let attached := match cs.dropWhile (· != '=') with
      | [] => none
      | _ :: rest => some (String.ofList rest)
    onKey s k attached true

private def shortKeys : List Char → Scan → Except Parsed Scan
  | [], s => .ok s
  | c :: cs, s =>
    match keys.find? (fun k => (info k).short == some c) with
    | none => .error (unexpected ("-" ++ String.singleton c) none s.seenRev)
    | some k => match k with
      | .value _ =>
        let attached := match cs with
          | [] => none
          | '=' :: rest => some (String.ofList rest)
          | _ => some (String.ofList cs)
        onKey s k attached false
      | _ => do
        let s' ← onKey s k none false
        shortKeys cs s'

private def scan : List String → Scan → Except Parsed Scan
  | [], s => match s.pending with
    | some k => .error (missing k)
    | none => .ok s
  | arg :: args, s => do
    match arg.toList with
    | ['-', '-'] =>
      if let some k := s.pending then throw (missing k)
      return { s with posRev := args.reverse ++ s.posRev }
    | '-' :: '-' :: cs => scan args (← longKey cs s)
    | '-' :: c :: cs => scan args (← shortKeys (c :: cs) s)
    | _ => match s.pending with
      | some k => scan args (← takeValue s k arg)
      | none => scan args { s with posRev := arg :: s.posRev }

private def appError (why : String) : Parsed := .stop 1 "" ("error: " ++ why ++ "\n")

private def preflight (s : Scan) : Parsed :=
  let c := s.cfg
  let out := s.posRev.head?.getD ""
  let source := s.posRev[1]?
  if source.isSome && (c.regex.isSome || c.sort.isSome || c.mapPath.isSome) then
    appError "optional SOURCE must be used without setting regex, map or sort flags"
  else if let some r := c.regex.orElse (fun _ => source) then
    .run { c with regex := some r, sort := none, mapPath := none, output := out }
  else if c.sort.isSome then
    if s.posRev.isEmpty then appError "[output-format] output formatter must be set"
    else .run { c with mapPath := none, output := out }
  else if c.mapPath.isSome then .run { c with output := out }
  else appError "one of 'regex', 'sort', 'map' or 'SOURCE' options must be set.\nusage: run '/workspace/executable --help' for more information."

-- The IO caller can check/chdir to the directory before reporting code-1
-- preflight errors. Help, version and clap errors do not require directory IO.
def parseWithDir (args : List String) : Option String × Nom.Types.Parsed :=
  match scan args {} with
  | .error stop => (none, stop)
  | .ok s =>
    if s.cfg.regex.isSome && s.posRev.isEmpty then
      (none, clapError ("the following required arguments were not provided:\n  <[SOURCE] OUTPUT>...\n\nUsage: " ++
        smartUsage s.seenRev true))
    else (some s.cfg.dir, preflight s)

def parse (args : List String) : Nom.Types.Parsed := (parseWithDir args).2

end Nom.CLI

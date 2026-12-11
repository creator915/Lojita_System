import Rnr.Types
namespace Rnr.Cli

open Rnr.Types

abbrev CliAction := Action

private inductive Switch where
  | dryRun | force | backup | silent | color | dump | dumpPrefix | noDump
  | limit | transform | dirs | recur | depth | hidden | undo | help | version
  deriving BEq, Inhabited

private structure OptDoc where
  name : String
  short : Option Char
  metavar : String
  desc : String

private def Switch.doc : Switch → OptDoc
  | .dryRun    => ⟨"dry-run", some 'n', "", "Only show what would be done (default mode)"⟩
  | .force     => ⟨"force", some 'f', "", "Make actual changes to files"⟩
  | .backup    => ⟨"backup", some 'b', "", "Generate file backups before renaming"⟩
  | .silent    => ⟨"silent", some 's', "", "Do not print any information"⟩
  | .color     => ⟨"color", none, "COLOR", "Set color output mode [default: auto] [possible values: always, never, auto]"⟩
  | .dump      => ⟨"dump", none, "", "Force dumping operations into a file even in dry-run mode"⟩
  | .dumpPrefix => ⟨"dump-prefix", none, "DUMP_PREFIX", "Set the dump file prefix [default: rnr-]"⟩
  | .noDump    => ⟨"no-dump", none, "", "Do not dump operations into a file"⟩
  | .limit     => ⟨"replace-limit", some 'l', "LIMIT", "Limit of replacements, all matches if set to 0"⟩
  | .transform => ⟨"replace-transform", some 't', "REPLACE_TRANSFORM", "Apply a transformation to replacements including captured groups [possible values: upper, lower, ascii]"⟩
  | .dirs      => ⟨"include-dirs", some 'D', "", "Rename matching directories"⟩
  | .recur     => ⟨"recursive", some 'r', "", "Recursive mode"⟩
  | .depth     => ⟨"max-depth", some 'd', "LEVEL", "Set max depth in recursive mode"⟩
  | .hidden    => ⟨"hidden", some 'x', "", "Include hidden files and directories"⟩
  | .undo      => ⟨"undo", some 'u', "", "Undo the operations from the dump file"⟩
  | .help      => ⟨"help", some 'h', "", "Print help"⟩
  | .version   => ⟨"version", some 'V', "", "Print version"⟩

private def Switch.label (k : Switch) : String :=
  "--" ++ k.doc.name ++ (if k.doc.metavar.isEmpty then "" else " <" ++ k.doc.metavar ++ ">")

private def commonOpts : List Switch := [.dryRun, .force, .backup, .silent, .color, .dump, .dumpPrefix, .noDump]
private def matchOpts : List Switch := [.limit, .transform]
private def walkOpts : List Switch := [.dirs, .recur, .depth, .hidden]

private def opts (m : Mode) : List Switch :=
  commonOpts ++ (match m with
    | .regex => matchOpts ++ walkOpts
    | .fromFile => [.undo]
    | .toAscii => walkOpts) ++ [.help]

private def modeName : Mode → String
  | .regex => "regex" | .fromFile => "from-file" | .toAscii => "to-ascii"

private def asMode : String → Option Mode
  | "regex" => some .regex | "from-file" => some .fromFile | "to-ascii" => some .toAscii | _ => none

private def requiredPos : Mode → List String
  | .regex => ["<EXPRESSION>", "<REPLACEMENT>", "<PATH(S)>..."]
  | .fromFile => ["<DUMPFILE>"]
  | .toAscii => ["<PATH(S)>..."]

private def usageArgs (m : Mode) (flags positional : List String) : String :=
  String.intercalate " " (["Usage: executable", modeName m] ++ flags ++ positional)

private def plainUsage (m : Mode) : String := usageArgs m ["[OPTIONS]"] (requiredPos m)

private def rootUsage : String := "Usage: executable <COMMAND>"
private def helpUsage : String := "Usage: executable help [COMMAND]..."

private def rootHelp : String := "RnR is a command-line tool to rename multiple files and directories that\nsupports regular expressions\n\n\nUsage: executable <COMMAND>\n\nCommands:\n  regex      Rename files and directories using a regular expression\n  from-file  Read operations from a dump file\n  to-ascii   Replace file name UTF-8 chars with ASCII chars representation\n  help       Print this message or the help of the given subcommand(s)\n\nOptions:\n  -h, --help     Print help\n  -V, --version  Print version\n"
private def helpHelp : String := "Print this message or the help of the given subcommand(s)\n\nUsage: executable help [COMMAND]...\n\nArguments:\n  [COMMAND]...  Print help for the subcommand(s)\n"

private def summary : Mode → String
  | .regex => "Rename files and directories using a regular expression"
  | .fromFile => "Read operations from a dump file"
  | .toAscii => "Replace file name UTF-8 chars with ASCII chars representation"

private def argumentsHelp : Mode → String
  | .regex => "  <EXPRESSION>   Expression to match (can be a regex)\n  <REPLACEMENT>  Expression replacement (use single quotes for capture groups)\n  <PATH(S)>...   Target paths\n"
  | .fromFile => "  <DUMPFILE>  \n"
  | .toAscii => "  <PATH(S)>...  Target paths\n"

private def optionHelp (m : Mode) (k : Switch) : String :=
  let left := (match k.doc.short with
    | some c => "  -" ++ String.singleton c ++ ", "
    | none   => "      ") ++ k.label
  let gap := if m == .regex then "\n          " else String.ofList (List.replicate (35 - left.length) ' ')
  left ++ gap ++ k.doc.desc ++ "\n"

private def modeHelp (m : Mode) : String :=
  summary m ++ "\n\n" ++ plainUsage m ++ "\n\nArguments:\n" ++ argumentsHelp m ++
    "\nOptions:\n" ++ String.join ((opts m).map (optionHelp m))

private def ok (s : String) : Action := .exitWith 0 s ""
private def problem (s : String) : Action := .exitWith 2 "" s
private def q (s : String) : String := "'" ++ s ++ "'"
private def more : String := "\n\nFor more information, try '--help'.\n"
private def errorMsg (msg : String) (usage : String := "") : Action :=
  problem ("error: " ++ msg ++ (if usage.isEmpty then "" else "\n\n" ++ usage) ++ more)

-- Use binary64 for the Jaro confidence comparison: some exact 7/10
-- scores round just above the suggestion cutoff in the CLI.
private def similarity (a b : String) : Float := Id.run do
  let left := a.toList
  let right := b.toList.zipIdx
  let n := left.length
  let k := right.length
  let window := max n k / 2 - 1
  let mut used : List Nat := []
  let mut matched : List Char := []
  for (c,i) in left.zipIdx do
    if let some (_,j) := right.find? (fun p => p.1 == c && i ≤ p.2 + window && p.2 ≤ i + window && !used.contains p.2) then
      used := j :: used
      matched := c :: matched
  let m := used.length
  if m == 0 then return 0.0
  let ordered := (right.filter (fun p => used.contains p.2)).map Prod.fst
  let diff := ((matched.reverse.zip ordered).filter (fun p => p.1 != p.2)).length
  let x := m.toFloat
  return (x / n.toFloat + x / k.toFloat + (m - diff / 2).toFloat / x) / 3.0

private def ranked (s : String) (candidates : List String) : List String :=
  let scored := candidates.map (fun t => (t, similarity s t))
  let close := scored.filter (fun (_, v) => v > 0.7)
  (close.mergeSort (fun a b => a.2 ≤ b.2)).map Prod.fst

private def suggest (s : String) (candidates : List String) : Option String :=
  (ranked s candidates).getLast?

private def suggestOpt (ks : List Switch) (s : String) : Option Switch := do
  let name ← suggest s (ks.map (fun k => k.doc.name))
  ks.find? (fun k => k.doc.name == name)

-- An unattached option operand is pending until the next argument boundary.
-- This distinction matters: e.g. "--color bad --help" reports bad, but
-- "--color bad --unknown" reports the unrecognized option.
private inductive Pending where
  | clear
  | need (k : Switch)
  | got (k : Switch) (val : String)
  deriving Inhabited

private inductive DocGroup where
  | general | traversal | replacing
  deriving BEq

private def docGroup (k : Switch) : Option DocGroup :=
  if commonOpts.contains k then some .general
  else if walkOpts.contains k then some .traversal
  else if matchOpts.contains k then some .replacing
  else none

private def groupText (g : DocGroup) : String :=
  let items := match g with
    | .general => commonOpts.map Switch.label
    | .traversal => "PATH(S)" :: walkOpts.map Switch.label
    | .replacing => matchOpts.map Switch.label
  "<" ++ String.intercalate "|" items ++ ">"

private structure Scan where
  cfg : Config
  order : List Switch := []
  posRev : List String := []
  count : Nat := 0
  pending : Pending := .clear
  groups : List DocGroup := []
  openPaths : Bool := false
  trailing : Bool := false

private def appendNew {α : Type} [BEq α] (xs : List α) (x : α) : List α :=
  if xs.contains x then xs else xs ++ [x]

private def tip (s : String) : String := "\n\n  tip: " ++ s
private def unknown (val : String) : String := "unexpected argument " ++ q val ++ " found"
private def asValueTip (val : String) : String := tip ("to pass " ++ q val ++ " as a value, use " ++ q ("-- " ++ val))

private def possible : Switch → List String
  | .color => ["always", "never", "auto"]
  | .transform => ["upper", "lower", "ascii"]
  | _ => []

private def valuesLine (k : Switch) : String :=
  let vs := possible k
  if vs.isEmpty then "" else "\n  [possible values: " ++ String.intercalate ", " vs ++ "]"

private def missingValue (k : Switch) : Action :=
  errorMsg ("a value is required for " ++ q k.label ++ " but none was supplied" ++ valuesLine k)

private def readDigits : List Char → Nat → Except String Nat
  | [], acc => .ok acc
  | c :: cs, acc =>
    if '0' ≤ c && c ≤ '9' then
      let next := 10 * acc + (c.toNat - '0'.toNat)
      if next > 18446744073709551615 then .error "number too large to fit in target type"
      else readDigits cs next
    else .error "invalid digit found in string"

private def readCount (s : String) : Except String Nat :=
  match s.toList with
  | [] => .error "cannot parse integer from empty string"
  | ['+'] => .error "invalid digit found in string"
  | '+' :: cs => readDigits cs 0
  | cs => readDigits cs 0

private def withValue (cfg : Config) (k : Switch) (val : String) : Except Action Config := do
  let invalid := "invalid value " ++ q val ++ " for " ++ q k.label
  match k with
  | .color | .transform =>
    if !(possible k).contains val then
      if val.isEmpty then throw (missingValue k)
      let hint := match suggest val (possible k) with
        | some v => tip ("a similar value exists: " ++ q v)
        | none => ""
      throw (errorMsg (invalid ++ valuesLine k ++ hint))
    return if k == .color then {cfg with color := val} else {cfg with transform := val}
  | .limit | .depth =>
    match readCount val with
    | .error why => throw (errorMsg (invalid ++ ": " ++ why))
    | .ok n => return if k == .limit then {cfg with limit := n} else {cfg with maxDepth := some n}
  | .dumpPrefix => return {cfg with dumpPrefix := val}
  | _ => return cfg

private def withFlag (cfg : Config) : Switch → Config
  | .force => {cfg with force := true}
  | .backup => {cfg with backup := true}
  | .silent => {cfg with silent := true}
  | .dump => {cfg with dump := true}
  | .noDump => {cfg with noDump := true}
  | .dirs => {cfg with includeDirs := true}
  | .recur => {cfg with recursive := true}
  | .hidden => {cfg with hidden := true}
  | .undo => {cfg with undo := true}
  | _ => cfg

private def recordOpt (s : Scan) (k : Switch) (value : Option String) : Except Action Scan := do
  if s.order.contains k then
    throw (errorMsg ("the argument " ++ q k.label ++ " cannot be used multiple times") (plainUsage s.cfg.mode))
  let cfg ← match value with
    | some v => withValue s.cfg k v
    | none => pure (withFlag s.cfg k)
  let groups := match docGroup k with
    | none => s.groups
    | some g => appendNew s.groups g
  return {s with cfg, order := s.order ++ [k], groups}

private def flush (s : Scan) : Except Action Scan :=
  match s.pending with
  | .clear => .ok (if s.openPaths then {s with openPaths := false, groups := appendNew s.groups .traversal} else s)
  | .need k => .error (missingValue k)
  | .got k val => recordOpt {s with pending := .clear} k (some val)

private def malformedUsage (s : Scan) (k : Switch) : String :=
  let covered := fun a => (docGroup a).any (s.groups.contains ·)
  let standalone := (appendNew s.order k).filter (!covered ·)
  let pos := if s.groups.contains .traversal then (requiredPos s.cfg.mode).filter (· != "<PATH(S)>...") else requiredPos s.cfg.mode
  usageArgs s.cfg.mode (standalone.map Switch.label ++ s.groups.map groupText) pos

private def extraValue (k : Switch) (v usage : String) : Action :=
  errorMsg ("unexpected value " ++ q v ++ " for " ++ q k.label ++ " found; no more were expected") usage

private def beginOpt (s : Scan) (k : Switch) (inlineValue : Option String) : Except Action Scan := do
  if k.doc.metavar.isEmpty then
    if let some v := inlineValue then throw (extraValue k v (malformedUsage s k))
    let s ← flush s
    if k == .help then throw (ok (modeHelp s.cfg.mode))
    recordOpt s k none
  else
    let s ← flush s
    match inlineValue with
    | some v => recordOpt s k (some v)
    | none => return {s with pending := .need k}

private def unknownLong (s : Scan) (name : String) : Action :=
  let ks := match s.pending with
    | .got k _ => if s.order.contains k then s.order.erase k else s.order ++ [k]
    | _ => s.order
  let key := "--" ++ name
  let (ks,hint) := match suggestOpt (opts s.cfg.mode) name with
    | none => (ks, asValueTip key)
    | some k => (appendNew ks k, tip ("a similar argument exists: " ++ q ("--" ++ k.doc.name)))
  let use := if ks.isEmpty && s.count == 0 then plainUsage s.cfg.mode else usageArgs s.cfg.mode (ks.map Switch.label) (requiredPos s.cfg.mode)
  errorMsg (unknown key ++ hint) use

private def shortOpts (s : Scan) : List Char → Except Action Scan
  | [] => .ok s
  | c :: cs => do
    let some k := (opts s.cfg.mode).find? (fun k => k.doc.short == some c)
      | let key := "-" ++ String.singleton c
        throw (errorMsg (unknown key ++ asValueTip key) (plainUsage s.cfg.mode))
    if k.doc.metavar.isEmpty then
      let next ← beginOpt s k none
      shortOpts next cs
    else
      let operand := match cs with
        | [] => none
        | '=' :: rest => some (String.ofList rest)
        | _ => some (String.ofList cs)
      beginOpt s k operand

private def splitLong (cs : List Char) : String × Option String :=
  let (key, rest) := cs.span (· != '=')
  (String.ofList key, match rest with | [] => none | _ :: v => some (String.ofList v))

private def addPos (s : Scan) (word : String) : Except Action Scan := do
  match s.pending with
  | .need k => return {s with pending := .got k word}
  | _ =>
    if s.cfg.mode == .fromFile && s.count > 0 then throw (errorMsg (unknown word) (plainUsage s.cfg.mode))
    let isPath := s.cfg.mode == .toAscii || (s.cfg.mode == .regex && s.count ≥ 2)
    let s ← if s.openPaths then pure s else flush s
    return {s with posRev := word :: s.posRev, count := s.count + 1, openPaths := isPath}

private def argStep (s : Scan) (word : String) : Except Action Scan := do
  if s.trailing then return ← addPos s word
  match word.toList with
  | ['-', '-'] =>
    let s ← flush s
    return {s with trailing := true}
  | '-' :: '-' :: cs =>
    let (name, operand) := splitLong cs
    let some k := (opts s.cfg.mode).find? (fun k => k.doc.name == name) | throw (unknownLong s name)
    beginOpt s k operand
  | '-' :: c :: cs => shortOpts s (c :: cs)
  | _ => addPos s word

private def conflicts : Switch → Switch → Bool
  | .dryRun, .force | .force, .dryRun => true
  | .noDump, .dump | .dump, .noDump => true
  | .noDump, .dumpPrefix | .dumpPrefix, .noDump => true
  | _, _ => false

private def needsRecur (ks : List Switch) : Bool := ks.contains .hidden || ks.contains .depth

private def conflictError (s : Scan) (k : Switch) : Action :=
  let clash := s.order.filter (conflicts k)
  let allowed := s.order.filter (fun j => !conflicts k j)
  let ks := if needsRecur allowed && !allowed.contains .recur then .recur :: allowed else allowed
  let names := clash.map Switch.label
  let details := match names with
    | [x] => " " ++ q x
    | _ => ":\n  " ++ String.intercalate "\n  " names
  errorMsg ("the argument " ++ q k.label ++ " cannot be used with" ++ details)
    (usageArgs s.cfg.mode (ks.map Switch.label) (requiredPos s.cfg.mode))

private def finishArgs (s : Scan) : Action := Id.run do
  if s.order.isEmpty && s.count == 0 then return problem (modeHelp s.cfg.mode)
  if let some k := s.order.find? (fun a => s.order.any (conflicts a)) then
    return conflictError s k
  let pos := requiredPos s.cfg.mode
  let needR := needsRecur s.order
  let reqOpts := if needR && !s.cfg.recursive then ["--recursive"] else []
  let missing := reqOpts ++ pos.drop s.count
  if !missing.isEmpty then
    let ks := if needR then .recur :: s.order.erase .recur else s.order
    return errorMsg ("the following required arguments were not provided:\n  " ++ String.intercalate "\n  " missing)
      (usageArgs s.cfg.mode (ks.map Switch.label) pos)
  let words := s.posRev.reverse
  if s.cfg.mode == .regex then
    return .run {s.cfg with expression := words[0]?.getD "", replacement := words[1]?.getD "", paths := words.drop 2}
  return .run {s.cfg with paths := words}

private def modeArgs (m : Mode) (args : List String) : Action :=
  match args.foldlM argStep {cfg := {mode := m}} >>= flush with
  | .error action => action
  | .ok s => finishArgs s

private def commands := ["regex", "from-file", "to-ascii", "help"]

private def unrecognized (word : String) := "unrecognized subcommand " ++ q word

private def rootPosError (word : String) (trailing : Bool) : Action :=
  if trailing && commands.contains word then
    errorMsg (unknown word ++ tip ("subcommand " ++ q word ++ " exists; to use it, remove the '--' before it")) rootUsage
  else
    let hint := match ranked word commands with
      | [] => ""
      | [c] => tip ("a similar subcommand exists: " ++ q c)
      | cs => tip ("some similar subcommands exist: " ++ String.intercalate ", " (cs.map q))
    errorMsg (unrecognized word ++ hint) rootUsage

private def helpArgs : List String → Action
  | [] => ok rootHelp
  | "help" :: rest => match rest with
    | [] => ok helpHelp
    | word :: _ => problem ("error: " ++ unrecognized word ++ "\n\n" ++ helpUsage ++ "\n")
  | name :: rest => match asMode name with
    | none => errorMsg (unrecognized name) rootUsage
    | some m => match rest with
      | [] => ok (modeHelp m)
      | word :: _ => errorMsg (unrecognized word) (plainUsage m)

private def rootOptUsage (k : Switch) : String := "Usage: executable " ++ k.label ++ " <COMMAND>"

private def rootUnknownLong (name : String) (rest : List String) : Action :=
  let msg := unknown ("--" ++ name)
  match suggestOpt [.help, .version] name with
  | some k => errorMsg (msg ++ tip ("a similar argument exists: " ++ q ("--" ++ k.doc.name))) (rootOptUsage k)
  | none =>
    let sub := rest.findSome? fun word => do
      let m ← asMode word
      let k ← suggestOpt (opts m) name
      return word ++ " --" ++ k.doc.name
    let hint := match sub with
      | none => ""
      | some call => tip (q call ++ " exists")
    errorMsg (msg ++ hint) rootUsage

private def rootSwitch (k : Switch) (operand : Option String) : Action :=
  match operand with
  | some v => extraValue k v (rootOptUsage k)
  | none => ok (if k == .help then rootHelp else "rnr 0.5.1\n")

/-- Decode argv after the executable name. Successful parses contain only
    task configuration; all printing and filesystem decisions are left to the caller. -/
def parse : List String → Action
  | [] => problem rootHelp
  | "help" :: rest => helpArgs rest
  | "--" :: rest => match rest with
    | [] => problem rootHelp
    | word :: _ => rootPosError word true
  | word :: rest =>
    match asMode word with
    | some m => modeArgs m rest
    | none => match word.toList with
      | '-' :: '-' :: cs =>
        let (name, operand) := splitLong cs
        if name == "help" then rootSwitch .help operand
        else if name == "version" then rootSwitch .version operand
        else rootUnknownLong name rest
      | '-' :: 'h' :: _ => rootSwitch .help none
      | '-' :: 'V' :: _ => rootSwitch .version none
      | '-' :: c :: _ => errorMsg (unknown ("-" ++ String.singleton c)) rootUsage
      | _ => rootPosError word false

end Rnr.Cli

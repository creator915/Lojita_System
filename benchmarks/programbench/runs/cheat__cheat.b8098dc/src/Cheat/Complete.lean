import Cheat.Types
namespace Cheat.Complete
open Cheat.Types

-- Keep flag registration order lexicographic, emitting a flag's long spelling
-- first and its shorthand second, as in Cobra's flag-name completion.
private inductive Kind where
  | toggle | titles | tags | paths | freeValue
  deriving BEq

private structure Flag where
  name : String
  short : String
  kind : Kind
  descr : String

private def flags : List Flag := [
  ⟨"all", "a", .toggle, "Search among all cheatpaths"⟩,
  ⟨"brief", "b", .toggle, "List cheatsheets without file paths"⟩,
  ⟨"colorize", "c", .toggle, "Colorize output"⟩,
  ⟨"completion", "", .freeValue, "Generate shell completion script (`shell`: bash, zsh, fish, powershell)"⟩,
  ⟨"conf", "", .toggle, "Display the config file path"⟩,
  ⟨"directories", "d", .toggle, "List cheatsheet directories"⟩,
  ⟨"edit", "e", .titles, "Edit `cheatsheet`"⟩,
  ⟨"help", "h", .toggle, "help for cheat"⟩,
  ⟨"init", "", .toggle, "Write a default config file to stdout"⟩,
  ⟨"list", "l", .toggle, "List cheatsheets"⟩,
  ⟨"path", "p", .paths, "Return only sheets found on cheatpath `name`"⟩,
  ⟨"regex", "r", .toggle, "Treat search <phrase> as a regex"⟩,
  ⟨"rm", "", .titles, "Remove (delete) `cheatsheet`"⟩,
  ⟨"search", "s", .freeValue, "Search cheatsheets for `phrase`"⟩,
  ⟨"tag", "t", .tags, "Return only sheets matching `tag`"⟩,
  ⟨"tags", "T", .toggle, "List all tags in use"⟩,
  ⟨"update", "u", .toggle, "Update git-backed cheatpaths"⟩,
  ⟨"version", "v", .toggle, "Print the version number"⟩
]

private def longFlag (key : String) : Option Flag := flags.find? (fun f => f.name == key)
private def shortFlag (key : String) : Option Flag := flags.find? (fun f => !f.short.isEmpty && f.short == key)

private def splitEq (word : String) : String × Option String :=
  match word.splitOn "=" with
  | [] => ("", none)
  | k :: vs => (k, if vs.isEmpty then none else some ("=".intercalate vs))

private def boolFalse (v : String) : Bool :=
  ["0", "false", "False", "FALSE", "f", "F"].contains v

private def boolValid (v : String) : Bool :=
  boolFalse v || ["1", "true", "True", "TRUE", "t", "T"].contains v

private def quoted (v : String) : String :=
  let body := v.replace "\\" "\\\\" |>.replace "\"" "\\\"" |>.replace "\n" "\\n" |>.replace "\r" "\\r" |>.replace "\t" "\\t"
  "\"" ++ body ++ "\""

-- Parse only completed words. A pending flag consumes the entire following
-- token, including one that starts with '-' or equals "--".
private structure Parsed where
  seen : List String := []
  hasPos : Bool := false
  endFlags : Bool := false
  pending : Option String := none

private def mark (st : Parsed) (f : Flag) : Parsed :=
  { st with seen := f.name :: st.seen }

private def setBool (st : Parsed) (f : Flag) (v : String) : Except String Parsed :=
  if boolValid v then .ok (mark st f)
  else
    let shown := (if f.short.isEmpty then "" else "-" ++ f.short ++ ", ") ++ "--" ++ f.name
    .error ("invalid argument " ++ quoted v ++ " for " ++ quoted shown ++
      " flag: strconv.ParseBool: parsing " ++ quoted v ++ ": invalid syntax")

private def parseShort (st : Parsed) (letters : List Char) : Except String Parsed :=
  match letters with
  | [] => .ok st
  | c :: cs =>
    let key := String.singleton c
    let rest := String.ofList letters
    match shortFlag key with
    | none => .error ("unknown shorthand flag: '" ++ key ++ "' in -" ++ rest)
    | some f =>
      if f.kind == .toggle then
        match cs with
        | '=' :: v :: vs => setBool st f (String.ofList (v :: vs))
        | _ => parseShort (mark st f) cs
      else if cs.isEmpty then
        .ok { mark st f with pending := some ("flag needs an argument: '" ++ key ++ "' in -" ++ rest) }
      else .ok (mark st f)

private def parseLong (st : Parsed) (word : String) : Except String Parsed :=
  let (name, val?) := splitEq ((word.drop 2).toString)
  if name.isEmpty || name.startsWith "-" then .error ("bad flag syntax: " ++ word)
  else match longFlag name with
    | none => .error ("unknown flag: --" ++ name)
    | some f =>
      match f.kind, val? with
      | .toggle, some v => setBool st f v
      | .toggle, none => .ok (mark st f)
      | _, some _ => .ok (mark st f)
      | _, none => .ok { mark st f with pending := some ("flag needs an argument: --" ++ name) }

private def parseWord (st : Parsed) (word : String) : Except String Parsed :=
  if st.pending.isSome then .ok { st with pending := none }
  else if st.endFlags || word == "-" || !word.startsWith "-" then .ok { st with hasPos := true }
  else if word == "--" then .ok { st with endFlags := true }
  else if word.startsWith "--" then parseLong st word
  else parseShort st ((word.drop 1).toString.toList)

private def parseWords (words : List String) : Except String Parsed := do
  let st ← words.foldlM parseWord {}
  match st.pending with
  | some err => .error err
  | none => .ok st

private inductive Target where
  | positional | names | value (f : Flag) | unsupported (key : String)

private def flagTarget (word : String) : Target :=
  let key := if word.startsWith "--" then (word.drop 2).toString
             else String.ofList (word.toList.getLast?.toList)
  let flag? := if key.length == 1 then shortFlag key else longFlag key
  match flag? with
  | some f => .value f
  | none => .unsupported key

-- revPrev is reversed so that separating a pending, value-taking last flag
-- never requires scanning the argument prefix twice.
private def targetWords (cur : String) (revPrev : List String) : Target × List String :=
  if cur.startsWith "-" then
    let (lhs, val?) := splitEq cur
    (if val?.isSome then flagTarget lhs else .names, revPrev.reverse)
  else match revPrev with
    | prev :: more =>
      if prev != "-" && prev != "--" && prev.startsWith "-" && (splitEq prev).2.isNone then
        match flagTarget prev with
        | .value f => if f.kind != .toggle then (.value f, more.reverse) else (.positional, revPrev.reverse)
        | other => (other, revPrev.reverse)
      else (.positional, revPrev.reverse)
    | [] => (.positional, [])

private inductive Query where
  | missing | silent | fileDefault | titles | tags | paths
  | names (typed : String) (seen : List String)
  | debugError (msg : String)

private def argQuery (st : Parsed) : Query := if st.hasPos then .silent else .titles

private def queryParsed (st : Parsed) (cur : String) (target : Target) : Query :=
  let q := if st.endFlags then argQuery st else
    match target with
    | .unsupported key => .debugError ("Subcommand 'cheat' does not support flag '" ++ key ++ "'")
    | .positional => argQuery st
    | .names => .names cur st.seen
    | .value f => match f.kind with
      | .titles => argQuery st
      | .paths => .paths
      | .tags => .tags
      | _ => .fileDefault
  match q with
  | .debugError _ => q
  | _ => if st.seen.contains "help" then .silent else q

private def classify (args : List String) : Query :=
  match args.tail.reverse with
  | [] => .missing
  | cur :: revPrev =>
    let (target, words) := targetWords cur revPrev
    match parseWords words with
    | .error err => .debugError ("Error while parsing flags from args [" ++ " ".intercalate words ++ "]: " ++ err)
    | .ok st => queryParsed st cur target

/-- Does this completion need the resolved configuration? If loading it fails,
    pass `none` and an empty sheet list; never enter interactive setup. -/
def needsConfig (args : List String) : Bool :=
  match classify args with
  | .titles | .tags | .paths => true
  | _ => false

/-- Only title and tag queries inspect sheet files; a path query needs just
    the ordered, resolved cheatpaths. -/
def needsSheets (args : List String) : Bool :=
  match classify args with
  | .titles | .tags => true
  | _ => false

private def sortedUniq (items : List String) : List String :=
  let sorted := items.mergeSort (fun a b => decide (a ≤ b))
  (sorted.foldl (fun (acc : List String) s => if acc.head? == some s then acc else s :: acc) []).reverse

private def nameLines (typed : String) (seen : List String) : List String :=
  flags.flatMap fun f =>
    if seen.contains f.name then []
    else
      let names := ["--" ++ f.name] ++ (if f.short.isEmpty then [] else ["-" ++ f.short])
      (names.filter (fun n => n.startsWith typed)).map fun n => n ++ "\t" ++ f.descr

private def protocolLine (noDesc : Bool) (s : String) : String :=
  let line := (s.splitOn "\n").headD ""
  trim (if noDesc then (line.splitOn "\t").headD "" else line)

private def finish (noDesc noFiles : Bool) (items : List String) (debugMsg : String := "") : Reply :=
  let directive := if noFiles then ":4" else ":0"
  let name := if noFiles then "ShellCompDirectiveNoFileComp" else "ShellCompDirectiveDefault"
  { out := "\n".intercalate ((items.map (protocolLine noDesc)) ++ [directive, ""])
    err := (if debugMsg.isEmpty then "" else "[Debug] [Error] " ++ debugMsg ++ "\n") ++
           "Completion ended with directive: " ++ name ++ "\n" }

/-- Complete a Cobra request. The first word is the protocol command, the
    last is the current (possibly empty) shell word. Data callbacks return
    whole candidate lists and leave prefix filtering to the shell. -/
def run (args : List String) (env : Env) (cfg : Option Config) (sheets : List Sheet) : Reply :=
  let noDesc := args.head? == some "__completeNoDesc" || boolFalse (envVal env "COBRA_COMPLETION_DESCRIPTIONS")
  match classify args with
  | .missing => failMsg "requires at least 1 arg(s), only received 0"
  | .silent => finish noDesc true []
  | .fileDefault => finish noDesc false []
  | .debugError msg => finish noDesc false [] msg
  | .names typed seen => finish noDesc true (nameLines typed seen)
  | .titles => finish noDesc true (sortedUniq (sheets.map (·.title)))
  | .tags => finish noDesc true (sortedUniq (sheets.flatMap (fun s => s.tags ++ s.origin.tags)))
  | .paths => finish noDesc true ((cfg.map (fun c => c.paths.map (·.name))).getD [])

end Cheat.Complete

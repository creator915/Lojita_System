import Tex.Types
namespace Tex.Cli

open Tex.Types

def versionText : String := "tex-fmt 0.5.6\n"

def helpText : String :=
  String.intercalate "\n" [
    "tex-fmt 0.5.6",
    "",
    "LaTeX formatter written in Rust",
    "",
    "Usage: executable [OPTIONS] [files]...",
    "",
    "Arguments:",
    "  [files]...  List of files to be formatted",
    "",
    "Options:",
    "  -c, --check               Check formatting, do not modify files",
    "  -p, --print               Print to stdout, do not modify files",
    "  -f, --fail-on-change      Format files and return non-zero exit code if files are modified",
    "  -n, --nowrap              Do not wrap long lines",
    "  -l, --wraplen <N>         Line length for wrapping [default: 80]",
    "  -t, --tabsize <N>         Number of characters to use as tab size [default: 2]",
    "      --usetabs             Use tabs instead of spaces for indentation",
    "  -s, --stdin               Process stdin as a single file, output to stdout",
    "      --config <PATH>       Path to config file",
    "      --noconfig            Do not read any config file",
    "  -v, --verbose             Show info messages",
    "  -q, --quiet               Hide warning messages",
    "      --trace               Show trace messages",
    "      --completion <SHELL>  Generate shell completion script [possible values: bash, elvish, fish, powershell, zsh]",
    "      --man                 Generate man page",
    "      --args                Print arguments passed to tex-fmt and exit",
    "  -r, --recursive           Recursively search for files to format",
    "  -h, --help                Print help",
    "  -V, --version             Print version",
    ""]

private def padding (n : Nat) : String := String.ofList (List.replicate n ' ')

private def row (name value : String) : String :=
  "  " ++ name ++ ":" ++ padding (24 - name.length) ++ value ++ "\n"

private def rows (name : String) (values : List String) : String :=
  if values.isEmpty then ""
  else row name (String.intercalate ("\n" ++ padding 27) values)

/-- Render the already resolved options. The reference displays the print setting in
    its fail-on-change row; the actual fail option is stored independently. -/
def showOptions (o : Opts) : String :=
  "tex-fmt\n" ++
  row "check" (toString o.check) ++
  row "print" (toString o.print) ++
  row "fail-on-change" (toString o.print) ++
  row "wrap" (toString o.wrap) ++
  row "wraplen" (toString o.wraplen) ++
  row "wrapmin" (toString o.wrapmin) ++
  row "tabsize" (toString o.tabsize) ++
  row "tabchar" (if o.usetabs then "tab" else "space") ++
  row "stdin" (toString o.stdin) ++
  row "config" (o.config.getD "None") ++
  row "verbosity" o.verbosity ++
  rows "lists" o.lists ++ rows "verbatims" o.verbatims ++
  rows "no-indent-envs" o.noIndentEnvs ++ rows "wrap-chars" o.wrapChars ++ rows "files" o.files

private inductive DiagMode
  | plain | esc | intermediate | csi | osc | stringControl
  deriving BEq

-- Styled diagnostic arguments are rendered without terminal control sequences.
-- This is a display step only: matching, suggestions and file/config values
-- must use the original argument, not the stripped text.
private def diagText (s : String) : String := Id.run do
  let mut mode := DiagMode.plain
  let mut out := ""
  for c in s.toList do
    let n := c.toNat
    if n == 27 then mode := .esc
    else if n == 24 || n == 26 then mode := .plain
    else if mode == .osc || mode == .stringControl then
      if mode == .osc && n == 7 then mode := .plain
    else if n == 9 || n == 10 || n == 12 || n == 13 then
      out := out.push c
      mode := .plain
    else if mode == .plain then
      if n >= 32 && n != 127 then out := out.push c
    else if mode == .csi then
      if n >= 64 && n <= 126 then mode := .plain
    else if mode == .esc && c == '[' then mode := .csi
    else if mode == .esc && c == ']' then mode := .osc
    else if mode == .esc && (c == 'P' || c == 'X' || c == '^' || c == '_') then
      mode := .stringControl
    else if n >= 32 && n <= 47 then mode := .intermediate
    else if n >= 48 && n <= 126 then mode := .plain
  return out

private def errorReply (s : String) : Reply :=
  { err := "error: " ++ s ++ "\n\nFor more information, try '--help'.\n", code := 2 }

-- Compute the Jaro score on Unicode scalar values. Both the option list and the
-- shell list have short ASCII names, so keep the match mask on the candidate side.
private def score (letters : List Char) (len : Nat) (candidate : String) : Float := Id.run do
  let chars := candidate.toList.toArray
  let win := max len chars.size / 2 - 1
  let mut mask : Nat := 0
  let mut matched : Array Char := #[]
  let mut i := 0
  for c in letters do
    if i >= chars.size + win || matched.size == chars.size then break
    for j in [i-win : min chars.size (i+win+1)] do
      if !mask.testBit j && chars[j]? == some c then
        mask := mask ||| (1 <<< j)
        matched := matched.push c
        break
    i := i+1
  if matched.isEmpty then return 0
  let mut k := 0
  let mut mismatches := 0
  for j in [:chars.size] do
    if mask.testBit j then
      if matched[k]? != chars[j]? then mismatches := mismatches + 1
      k := k + 1
  let m := matched.size
  return (Float.ofNat m / Float.ofNat len + Float.ofNat m / Float.ofNat chars.size +
          Float.ofNat (m - mismatches / 2) / Float.ofNat m) / 3

private def similar (word : String) (names : List String) : Option String := Id.run do
  let letters := word.toList
  let len := letters.length
  let mut best : Float := 0.7
  let mut found := none
  for name in names do
    let s := score letters len name
    if s > 0.7 && s >= best then
      best := s
      found := some name
  return found

private inductive Param
  | wraplen | tabsize | config | completion
  deriving BEq

private def Param.name : Param → String
  | .wraplen => "wraplen"
  | .tabsize => "tabsize"
  | .config => "config"
  | .completion => "completion"

private def Param.label (p : Param) : String :=
  "--" ++ p.name ++ (match p with
    | .wraplen | .tabsize => " <N>"
    | .config => " <PATH>"
    | .completion => " <SHELL>")

private inductive Entry
  | flag (name : String) (set : Opts → Opts)
  | info (name output : String)
  | value (p : Param)

private def Entry.name : Entry → String
  | .flag n _ | .info n _ => n
  | .value p => p.name

private def Entry.label : Entry → String
  | .flag n _ | .info n _ => "--" ++ n
  | .value p => p.label

-- Keep declaration order for ties between spelling suggestions.
private def entries : List (Option Char × Entry) := [
  (some 'c', .flag "check" fun o => {o with check := true}),
  (some 'p', .flag "print" fun o => {o with print := true}),
  (some 'f', .flag "fail-on-change" fun o => {o with fail := true}),
  (some 'n', .flag "nowrap" fun o => {o with wrap := false}),
  (some 'l', .value .wraplen),
  (some 't', .value .tabsize),
  (none, .flag "usetabs" fun o => {o with usetabs := true}),
  (some 's', .flag "stdin" fun o => {o with stdin := true, print := true}),
  (none, .value .config),
  (none, .flag "noconfig" fun o => {o with noconfig := true}),
  (some 'v', .flag "verbose" fun o =>
    if o.verbosity == "trace" then o else {o with verbosity := "info"}),
  (some 'q', .flag "quiet" fun o =>
    if o.verbosity == "warn" then {o with verbosity := "error"} else o),
  (none, .flag "trace" fun o => {o with verbosity := "trace"}),
  (none, .value .completion),
  (none, .flag "man" fun o => {o with man := true}),
  (none, .flag "args" fun o => {o with showArgs := true}),
  (some 'r', .flag "recursive" fun o => {o with recursive := true}),
  (some 'h', .info "help" helpText),
  (some 'V', .info "version" versionText)]

private def byLong (n : String) : Option Entry :=
  (entries.find? (fun e => e.2.name == n)).map Prod.snd

private def byShort (c : Char) : Option Entry :=
  (entries.find? (fun e => e.1 == some c)).map Prod.snd

private def useOnce (seen : List String) (n : String) : List String :=
  if seen.contains n then seen else seen ++ [n]

private def usage (seen : List String := []) (hasFiles : Bool := false) : String :=
  let labels := seen.map fun n => ((byLong n).map Entry.label).getD ("--" ++ n)
  let opts := if labels.isEmpty && !hasFiles then ["[OPTIONS]"] else labels
  let files := if hasFiles then "<files>..." else "[files]..."
  "Usage: executable " ++ String.intercalate " " (opts ++ [files])

private def record (e : Entry) (o : Opts) : Except Reply Opts :=
  if o.seen.contains e.name then
    .error (errorReply ("the argument '" ++ e.label ++ "' cannot be used multiple times\n\n" ++ usage))
  else .ok {o with seen := o.seen ++ [e.name]}

private def shells : List String := ["bash", "elvish", "fish", "powershell", "zsh"]

private def possibleShells : String :=
  "\n  [possible values: " ++ String.intercalate ", " shells ++ "]"

private def missingValue (p : Param) : Reply :=
  errorReply ("a value is required for '" ++ p.label ++ "' but none was supplied" ++
    (if p == .completion then possibleShells else ""))

private def badVal (p : Param) (v : String) : String :=
  "invalid value '" ++ diagText v ++ "' for '" ++ p.label ++ "'"

private def badShell (v : String) : Reply :=
  let tip := match similar v shells with
    | some n => "\n\n  tip: a similar value exists: '" ++ n ++ "'"
    | none => ""
  errorReply (badVal .completion v ++ possibleShells ++ tip)

private def decimal (limit : Nat) (overflow : String) (acc : Nat) : List Char → Except String Nat
  | [] => .ok acc
  | c :: cs =>
    if c < '0' || c > '9' then .error "invalid digit found in string"
    else
      let n := acc * 10 + (c.toNat - '0'.toNat)
      if n > limit then .error overflow else decimal limit overflow n cs

private def magnitude (tab : Bool) (s : String) : Except String Nat := do
  if s.isEmpty then throw "cannot parse integer from empty string"
  let (neg, digits) := match s.toList with
    | '+' :: rest => (false, rest)
    | '-' :: rest => if tab then (true, rest) else (false, '-' :: rest)
    | rest => (false, rest)
  if digits.isEmpty then throw "invalid digit found in string"
  let limit := if tab then (if neg then 9223372036854775808 else 9223372036854775807)
               else 18446744073709551615
  let n ← decimal limit (if neg then "number too small to fit in target type"
                         else "number too large to fit in target type") 0 digits
  if tab && ((neg && n != 0) || n > 255) then
    throw ((if neg then "-" else "") ++ toString n ++ " is not in 0..=255")
  return n

private def number (p : Param) (v : String) : Except Reply Nat :=
  match magnitude (p == .tabsize) v with
  | .ok n => .ok n
  | .error msg => .error (errorReply (badVal p v ++ ": " ++ msg))

private def setValue (p : Param) (v : String) (o : Opts) : Except Reply Opts := do
  let o ← record (.value p) o
  match p with
  | .wraplen =>
    let n ← number p v
    return {o with wraplen := n, wrapmin := if n < 50 then n else n - 10}
  | .tabsize =>
    let n ← number p v
    return {o with tabsize := n}
  | .config =>
    if v.isEmpty then throw (missingValue p)
    return {o with config := some v}
  | .completion =>
    if v.isEmpty then throw (missingValue p)
    if !shells.contains v then throw (badShell v)
    return {o with completion := some v}

-- Positionals and space-separated values are pending until the next argument is
-- started. Attached values are validated immediately. This distinction affects
-- error precedence and the subset of options printed in a usage diagnostic.
private inductive Pending
  | idle
  | file (s : String)
  | value (p : Param) (arg : Option String)

private structure Scan where
  opts : Opts
  pending : Pending := .idle

-- Store committed files in reverse while scanning; reverse once at the boundary.
private def commit (st : Scan) : Except Reply Opts :=
  match st.pending with
  | .idle => .ok st.opts
  | .file s => .ok {st.opts with files := s :: st.opts.files}
  | .value p none => .error (missingValue p)
  | .value p (some v) => setValue p v st.opts

private def asValueTip (s : String) : String :=
  "to pass '" ++ s ++ "' as a value, use '-- " ++ s ++ "'"

private def unexpected (s tip synopsis : String) : Reply :=
  errorReply ("unexpected argument '" ++ s ++ "' found\n\n  tip: " ++ tip ++ "\n\n" ++ synopsis)

private def unknownLong (name : String) (st : Scan) : Reply :=
  let o := st.opts
  let s := "--" ++ diagText name
  let (seen, files) := match st.pending with
    | .file _ => (o.seen, true)
    | .value p (some _) =>
      (if o.seen.contains p.name then o.seen.erase p.name else o.seen ++ [p.name], !o.files.isEmpty)
    | _ => (o.seen, !o.files.isEmpty)
  match similar name (entries.map fun e => e.2.name) with
  | some n => unexpected s ("a similar argument exists: '--" ++ n ++ "'") (usage (useOnce seen n) files)
  | none => unexpected s (asValueTip s) (usage seen files)

private def accept (e : Entry) (attached : Option String) (st : Scan) : Except Reply Scan := do
  match e, attached with
  | .value p, none => return ⟨← commit st, .value p none⟩
  | .value p, some v => return ⟨← setValue p v (← commit st), .idle⟩
  | _, some v =>
    throw (errorReply ("unexpected value '" ++ diagText v ++ "' for '" ++ e.label ++
      "' found; no more were expected\n\n" ++ usage (useOnce st.opts.seen e.name) (!st.opts.files.isEmpty)))
  | .flag n f, none => return ⟨f (← record (.flag n f) (← commit st)), .idle⟩
  | .info _ msg, none =>
    let _ ← commit st
    throw {out := msg}

private def longOption (st : Scan) (body : List Char) : Except Reply Scan :=
  let name := String.ofList (body.takeWhile (· != '='))
  let arg := match body.dropWhile (· != '=') with
    | [] => none
    | _ :: val => some (String.ofList val)
  match byLong name with
  | some e => accept e arg st
  | none => .error (unknownLong name st)

private def shortOptions (st : Scan) : List Char → Except Reply Scan
  | [] => .ok st
  | c :: cs => do
    match byShort c with
    | none =>
      let n := "-" ++ diagText (String.singleton c)
      throw (unexpected n (asValueTip n) usage)
    | some (.value p) =>
      let arg := match cs with
        | [] => none
        | '=' :: val => some (String.ofList val)
        | _ => some (String.ofList cs)
      accept (.value p) arg st
    | some e => shortOptions (← accept e none st) cs

private def positional (st : Scan) (s : String) : Except Reply Scan := do
  match st.pending with
  | .value p none => return {st with pending := .value p (some s)}
  | _ => return ⟨← commit st, .file s⟩

private def finish (st : Scan) (trailing : List String) : Except Reply Opts := do
  let o ← commit st
  return {o with files := o.files.reverse ++ trailing}

private def scanArgs (st : Scan) : List String → Except Reply Opts
  | [] => finish st []
  | s :: rest => do
    match s.toList with
    | ['-', '-'] => finish st rest
    | '-' :: '-' :: body => scanArgs (← longOption st body) rest
    | '-' :: c :: cs => scanArgs (← shortOptions st (c :: cs)) rest
    | _ => scanArgs (← positional st s) rest

/-- Parse argv after the executable name. File resolution, config loading and the
    completion/man/args actions run outside this pure command-line boundary. -/
def parse (args : List String) : Except Reply Opts :=
  scanArgs {opts := {}} args

/-- The terminator protects its entire tail, without deduplication, extension
    substitution or any further option interpretation. -/
theorem terminator_preserves_files (files : List String) :
    parse ("--" :: files) = .ok ({files := files} : Opts) := rfl

end Tex.Cli

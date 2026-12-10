import Surgeon.Types
namespace Surgeon.Cli
open Surgeon.Types

private structure Opt where
  short : String
  name : String
  value : Bool
  descr : String

private def opt (short name descr : String) : Opt := ⟨short, name, true, descr⟩
private def sw (short name descr : String) : Opt := ⟨short, name, false, descr⟩

private def mainOpts : List Opt := [
  opt "f" "file" "File to extract information from",
  opt "" "add" "Adds a plugin from a GitHub repository (e.g ds --add https://github.com/Drew-Alleman/ds-winreg-plugin/)",
  opt "" "update" "Updates a plugin from a GitHub repository. You can also use `ds --update all` to update all plugins. (e.g ds --update https://github.com/DataSurgeon-ds/ds-cve-plugin/)",
  opt "" "remove" "Removes a plugin from a GitHub repository (e.g ds --remove https://github.com/Drew-Alleman/ds-winreg-plugin/)",
  sw "" "list" "List all added plugins",
  sw "C" "clean" "Only displays the matched result, rather than the entire line",
  opt "" "directory" "Process all files found in the specified directory",
  sw "" "ignore" "Silences error messages",
  sw "l" "line" "Displays the line number where the match occurred",
  sw "T" "thorough" "Doesn't stop at first match (useful for -C if multiple unique matches are on the same line",
  sw "D" "display" "Displays the filename assoicated with the content found (https://github.com/Drew-Alleman/DataSurgeon#reading-all-files-in-a-directory)",
  sw "S" "suppress" "Suppress the 'Reading standard input' message when not providing a file",
  opt "" "drop" "Specify a regular expression to exclude certain patterns from the search. (e.g --drop \"^.{1,10}$\" will hide all matches not under 10 characters)",
  opt "" "filter" "Include only lines that match the specified regex. (e.g: '--filter ^error' will only include lines that start with the word 'error'",
  sw "X" "hide" "Hides the identifier string infront of the desired content (e.g: 'hash: ', 'url: ', 'email: ' will not be displayed.",
  opt "o" "output" "Output's the results of the procedure to a local file (recommended for large files)",
  sw "t" "time" "Time how long the operation took",
  sw "e" "email" "Extract email addresses",
  sw "p" "phone" "Extracts phone numbers",
  sw "H" "hash" "Extract hashes (NTLM, LM, bcrypt, Oracle, MD5, SHA-1, SHA-224, SHA-256, SHA-384, SHA-512, SHA3-224, SHA3-256, SHA3-384, SHA3-512, MD4)",
  sw "i" "ip-addr" "Extract IP addresses",
  sw "6" "ipv6-addr" "Extract IPv6 addresses",
  sw "m" "mac-addr" "Extract MAC addresses",
  sw "c" "credit-card" "Extract credit card numbers",
  sw "u" "url" "Extract urls",
  sw "F" "files" "Extract filenames",
  sw "b" "bitcoin" "Extract bitcoin wallets",
  sw "a" "aws" "Extract AWS keys",
  sw "g" "google" "Extract Google service account private key ids (used for google automations services)",
  sw "d" "dns" "Extract Domain Name System records",
  sw "s" "social" "Extract social security numbers"
]

private def metaOpts : List Opt := [
  sw "h" "help" "Print help",
  sw "V" "version" "Print version"
]

private def options (plugins : List String) : List Opt :=
  let extra := plugins.foldl (fun (r : List Opt) raw =>
    let name := match raw.toList with
      | '-' :: '-' :: cs => String.ofList cs
      | _ => raw
    if name.isEmpty || (mainOpts ++ metaOpts ++ r).any (fun o => o.name == name)
    then r else sw "" name "" :: r) []
  mainOpts ++ extra.reverse ++ metaOpts

private def Opt.form (o : Opt) : String :=
  "--" ++ o.name ++ (if o.value then " <" ++ o.name ++ ">" else "")

private def Opt.leader (o : Opt) : String :=
  (if o.short.isEmpty then "      " else "  -" ++ o.short ++ ", ") ++ o.form

private def usageDefault := "Usage: executable [OPTIONS]"
private def helpFor (opts : List Opt) : String :=
  let width := opts.foldl (fun n o => max n o.leader.length) 0 + 2
  let rows := opts.map fun o =>
    let lhs := o.leader
    if o.descr.isEmpty then lhs else
      lhs ++ String.ofList (List.replicate (width - lhs.length) ' ') ++
        o.descr ++ (if o.value then " [default: \"\"]" else "")
  "Note: All extraction features (e.g: -i) work on a specified file (-f) or an output stream.\n\n" ++
    usageDefault ++ "\n\nOptions:\n" ++ String.intercalate "\n" rows ++ "\n"

def helpText : String := helpFor (options [])
def versionText : String := "DataSurgeon: https://github.com/Drew-Alleman/DataSurgeon 1.2.8\n"


-- A Jaro score as a rational; compare by cross-multiplication. Only a
-- sufficiently close *long* option gets a suggestion, never a positional.
private def similarity (xs : List Char) (name : String) : Nat × Nat :=
  let ys := name.toList
  let n := xs.length
  let k := ys.length
  -- Even matching the whole shorter word cannot exceed 7/10 in this case.
  if 10 * min n k ≤ max n k then (0, 1) else
    let radius := max n k / 2 - 1
    let target := ys.zipIdx
    let (taken, revCs) := xs.zipIdx.foldl (fun (p : List Nat × List Char) x =>
      let hit := target.find? fun y =>
        x.1 == y.1 && decide (x.2 ≤ y.2 + radius) && decide (y.2 ≤ x.2 + radius) &&
          !p.1.contains y.2
      match hit with
      | none => p
      | some y => (y.2 :: p.1, x.1 :: p.2)) ([], [])
    let m := taken.length
    if m == 0 then (0, 1) else
      let targetCs := (target.filter (fun y => taken.contains y.2)).map Prod.fst
      let diff := ((revCs.reverse.zip targetCs).filter (fun z => z.1 != z.2)).length
      (2 * m * m * (n + k) + (2 * m - diff) * n * k, 6 * n * k * m)

private def suggest (opts : List Opt) (word : String) : Option Opt :=
  let xs := word.toList
  let initial : (Nat × Nat) × Option Opt := ((7, 10), none)
  (opts.foldl (fun best o =>
    let s := similarity xs o.name
    if 10 * s.1 > 7 * s.2 && s.1 * best.1.2 ≥ best.1.1 * s.2 then (s, some o) else best) initial).2

private structure State where
  cfg : Config := {}
  used : List Opt := []
  lastSeparateValue : Bool := false

private def withOpt (used : List Opt) (o : Opt) : List Opt :=
  if used.any (fun a => a.name == o.name) then used else used ++ [o]

private def usageFor (used : List Opt) : String :=
  if used.isEmpty then usageDefault
  else "Usage: executable " ++ String.intercalate " " (used.map Opt.form)

private def problem (body : String) (usage : Option String) : Answer :=
  { status := 2, stderr := "error: " ++ body ++ "\n\n" ++
      (match usage with | none => "" | some u => u ++ "\n\n") ++
      "For more information, try '--help'.\n" }

private def unexpected (st : State) (word : String) (guess : Option Opt := none) : Answer :=
  let msg := "unexpected argument '" ++ word ++ "' found"
  match guess with
  | none => problem msg (some (usageFor st.used))
  | some o =>
    problem (msg ++ "\n\n  tip: a similar argument exists: '--" ++ o.name ++ "'")
      (some (usageFor (withOpt st.used o)))

private def missing (o : Opt) : Answer :=
  problem ("a value is required for '" ++ o.form ++ "' but none was supplied") none

private def extraValue (st : State) (o : Opt) (v : String) : Answer :=
  problem ("unexpected value '" ++ v ++ "' for '" ++ o.form ++ "' found; no more were expected")
    (some (usageFor (withOpt (if st.lastSeparateValue then st.used.dropLast else st.used) o)))

private def setValue (c : Config) (name v : String) : Config :=
  match name with
  | "file" => { c with file := v }
  | "directory" => { c with directory := v }
  | "output" => { c with output := v }
  | "drop" => { c with drop := v }
  | "filter" => { c with filter := v }
  | "add" => { c with add := v }
  | "update" => { c with update := v }
  | "remove" => { c with remove := v }
  | _ => c

private def record (st : State) (o : Opt) (v : String := "") : Except Answer State :=
  if st.used.any (fun a => a.name == o.name) then
    .error (problem ("the argument '" ++ o.form ++ "' cannot be used multiple times") (some usageDefault))
  else
    let cfg := if o.value then setValue st.cfg o.name v
      else { st.cfg with flags := st.cfg.flags ++ [if o.short.isEmpty then o.name else o.short] }
    .ok { cfg, used := st.used ++ [o] }

private def flag (opts : List Opt) (st : State) (o : Opt) : Except Answer State :=
  match o.name with
  | "help" => .error { stdout := helpFor opts }
  | "version" => .error { stdout := versionText }
  | _ => record st o

-- A switch takes effect immediately. A value option at the end of a token
-- stays pending until its next value (which may be the empty string or "-").
private def ready : Option Opt → Except Answer Unit
  | none => .ok ()
  | some o => .error (missing o)

private def longStep (opts : List Opt) (st : State) (pending : Option Opt)
    (cs : List Char) : Except Answer (State × Option Opt) := do
  let nm := String.ofList (cs.takeWhile (· != '='))
  let some o := opts.find? (fun a => a.name == nm)
    | throw (unexpected st ("--" ++ nm) (suggest opts nm))
  ready pending
  match cs.dropWhile (· != '=') with
  | [] =>
    if o.value then return (st, some o)
    else return ((← flag opts st o), none)
  | _ :: vs =>
    let v := String.ofList vs
    if o.value then return ((← record st o v), none)
    else throw (extraValue st o v)

private def shortStep (opts : List Opt) (st : State) (pending : Option Opt) :
    List Char → Except Answer (State × Option Opt)
  | [] => .ok (st, none)
  | c :: cs => do
    let key := String.ofList [c]
    let some o := opts.find? (fun a => a.short == key)
      | throw (unexpected {} ("-" ++ key))
    ready pending
    if o.value then
      match cs with
      | [] => return (st, some o)
      | '=' :: vs => return ((← record st o (String.ofList vs)), none)
      | _ => return ((← record st o (String.ofList cs)), none)
    else
      shortStep opts (← flag opts st o) none cs

private def parseArgs (opts : List Opt) (st : State) (pending : Option Opt) :
    List String → Except Answer Config
  | [] => do
    ready pending
    return st.cfg
  | word :: rest => do
    match word.toList with
    | ['-', '-'] =>
      -- No positional arguments are declared after the end-of-options marker.
      match rest with
      | [] => ready pending; return st.cfg
      | x :: _ => throw (unexpected {} x)
    | '-' :: '-' :: cs =>
      let (next, want) ← longStep opts st pending cs
      parseArgs opts next want rest
    | '-' :: c :: cs =>
      let (next, want) ← shortStep opts st pending (c :: cs)
      parseArgs opts next want rest
    | _ =>
      match pending with
      | none => throw (unexpected {} word)
      | some o =>
        let st' ← record st o word
        parseArgs opts {st' with lastSeparateValue := true} none rest

def parseWith (pluginFlags : List String) (args : List String) : Except Answer Config :=
  parseArgs (options pluginFlags) {} none args

def parse (args : List String) : Except Answer Config := parseWith [] args

end Surgeon.Cli

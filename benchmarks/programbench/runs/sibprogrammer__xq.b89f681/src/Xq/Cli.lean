import Std
import Xq.Types
import Xq.CompletionData
namespace Xq.Cli

open Xq.Types

private def helpText : String := "Command-line XML and HTML beautifier and content extractor\n\nUsage:\n  xq [flags]\n\nFlags:\n  -a, --attr string      Extract an attribute value instead of node content for provided CSS query\n  -c, --color            Force colorful output\n      --compact          Compact JSON output (no indentation)\n  -d, --depth int        Maximum nesting depth for JSON output (-1 for unlimited) (default -1)\n  -e, --extract string   Extract a single node from XML\n  -h, --help             Print this help message\n  -m, --html             Use HTML formatter\n  -i, --in-place         Format file in place\n      --indent int       Use the given number of spaces for indentation (default 2)\n  -j, --json             Output the result as JSON\n      --no-color         Disable colorful output\n  -n, --node             Return the node content instead of text\n  -q, --query string     Extract the node(s) using CSS selector\n      --tab              Use tabs for indentation\n  -v, --version          Print version information\n  -x, --xpath string     Extract the node(s) from XML\n"

private def cliError (msg : String) : Result :=
  { err := "Error: " ++ msg ++ "\n", code := 1 }

-- Parse base-zero integer literals. Keep the unsigned and signed overflow
-- checks separate: a bad digit can precede the signed range check.
private def digit (c : Char) : Nat :=
  if '0' ≤ c && c ≤ '9' then c.toNat - 48 else
  if 'a' ≤ c && c ≤ 'f' then c.toNat - 97 + 10 else
  if 'A' ≤ c && c ≤ 'F' then c.toNat - 65 + 10 else 16

private def readDigits (base : Nat) : List Char → Nat → Bool → Bool → Except String Nat
  | [], n, prev, sepOK =>
      if prev && sepOK then .ok n else .error "invalid syntax"
  | '_' :: cs, n, prev, sepOK => readDigits base cs n false (prev && sepOK)
  | c :: cs, n, _, sepOK =>
      let d := digit c
      if d ≥ base then .error "invalid syntax" else
      let m := n * base + d
      if m ≥ 18446744073709551616 then .error "value out of range"
      else readDigits base cs m true sepOK

private def afterPrefix (base : Nat) (cs : List Char) : Except String Nat :=
  if cs.isEmpty then .error "invalid syntax" else readDigits base cs 0 true true

private def unsigned : List Char → Except String Nat
  | '0' :: 'x' :: cs | '0' :: 'X' :: cs => afterPrefix 16 cs
  | '0' :: 'b' :: cs | '0' :: 'B' :: cs => afterPrefix 2 cs
  | '0' :: 'o' :: cs | '0' :: 'O' :: cs => afterPrefix 8 cs
  | '0' :: cs => readDigits 8 cs 0 true true
  | cs => readDigits 10 cs 0 false true

private def goInt (s : String) : Except String Int := do
  let (neg, cs) := match s.toList with
    | '-' :: cs => (true, cs)
    | '+' :: cs => (false, cs)
    | cs => (false, cs)
  let mag ← unsigned cs
  let bound := if neg then 9223372036854775808 else 9223372036854775807
  if mag > bound then throw "value out of range"
  return if neg then -(Int.ofNat mag) else Int.ofNat mag

private def goBool : String → Option Bool
  | "1" | "t" | "T" | "true" | "True" | "TRUE" => some true
  | "0" | "f" | "F" | "false" | "False" | "FALSE" => some false
  | _ => none

private def hexDigit (n : Nat) : Char :=
  Char.ofNat (if n < 10 then 48 + n else 87 + n)

private def hexChars : Nat → Nat → List Char → List Char
  | 0, _, cs => cs
  | k + 1, n, cs => hexChars k (n / 16) (hexDigit (n % 16) :: cs)

-- Unicode L/M/N/P/S are printable in double-quoted Go diagnostics. This
-- compact category table gives run lengths starting at U+0080, alternating
-- non-printable/printable. ASCII space and controls are handled separately.
private def printRuns : String :=
  "33 12 1 714 2 6 4 7 1 1 1 20 1 397 1 38 2 50 2 3 1 55 8 27 4 6 17 22 1 192 1 48 2 59 2 101 14 59" ++
  " 2 49 2 15 1 28 2 1 1 11 5 32 7 75 1 161 1 8 2 2 2 22 1 7 1 1 3 4 2 9 2 2 2 4 8 1 4 2 1 5 2 25 2" ++
  " 3 1 6 4 2 2 22 1 7 1 2 1 2 1 2 2 1 1 5 4 2 2 3 3 1 7 4 1 1 7 17 10 3 1 9 1 3 1 22 1 7 1 2 1 5 2" ++
  " 10 1 3 1 3 2 1 15 4 2 12 7 7 1 3 1 8 2 2 2 22 1 7 1 2 1 5 2 9 2 2 2 3 7 3 4 2 1 5 2 18 10 2 1 6" ++
  " 3 3 1 4 3 2 1 1 1 2 3 2 3 3 3 12 4 5 3 3 1 4 2 1 6 1 14 21 5 13 1 3 1 23 1 16 2 9 1 3 1 4 7 2 1" ++
  " 3 1 2 2 4 2 10 7 22 1 3 1 23 1 10 1 5 2 9 1 3 1 4 7 2 5 3 1 4 2 10 1 3 12 13 1 3 1 51 1 3 1 6 4" ++
  " 16 2 26 1 3 1 18 3 24 1 9 1 1 2 7 3 1 4 6 1 1 1 8 6 10 2 3 12 58 4 29 37 2 1 1 1 5 1 24 1 1 1" ++
  " 23 2 5 1 1 1 7 1 10 2 4 32 72 1 36 4 39 1 36 1 15 1 13 37 198 1 1 5 1 2 377 1 4 2 7 1 1 1 4 2" ++
  " 41 1 4 2 33 1 4 2 7 1 1 1 4 2 15 1 57 1 4 2 67 2 32 3 26 6 86 2 6 2 640 1 28 3 89 7 22 9 24 9" ++
  " 20 12 13 1 3 1 2 12 94 2 10 6 10 6 14 1 11 6 89 7 43 5 70 10 31 1 12 4 12 4 1 3 42 2 5 11 44 4" ++
  " 26 6 11 3 62 2 65 1 29 2 11 6 10 6 14 2 46 2 12 20 77 1 166 8 60 3 15 3 62 5 43 2 11 8 43 5 534" ++
  " 2 6 2 38 2 6 2 8 1 1 1 1 1 1 1 31 2 53 1 15 1 14 2 6 1 19 2 3 1 9 17 24 8 47 17 2 2 27 1 13 3" ++
  " 34 14 33 15 140 4 666 22 11 21 1812 2 382 5 45 1 1 5 1 2 56 7 2 14 24 9 7 1 7 1 7 1 7 1 7 1 7 1" ++
  " 7 1 7 1 126 34 26 1 89 12 214 26 16 1 63 1 86 2 103 5 43 1 94 1 86 9 48 1 29293 3 55 9 348 20" ++
  " 184 8 221 20 60 3 10 6 56 8 70 8 12 6 116 11 30 3 78 1 11 4 33 1 55 9 14 2 10 2 103 24 28 10 6" ++
  " 2 6 2 6 9 7 1 7 1 60 4 126 2 10 6 11172 12 23 4 49 8452 366 2 106 38 7 12 5 5 26 1 5 1 1 1 2 1" ++
  " 2 1 650 32 42 6 51 1 19 1 4 4 5 1 135 4 190 3 6 2 6 2 6 2 3 3 7 1 7 13 2 2 12 1 26 1 19 1 2 1" ++
  " 15 2 14 34 123 5 3 4 45 3 88 1 13 3 1 47 46 130 29 3 49 15 28 4 36 9 30 5 43 5 30 1 37 4 14 42" ++
  " 158 2 10 6 36 4 36 4 40 8 52 11 12 1 15 1 7 1 2 1 11 1 15 1 7 1 2 3 52 12 311 9 22 10 8 24 6 1" ++
  " 42 1 9 69 6 2 1 1 44 1 2 3 1 2 23 1 72 8 9 48 19 1 2 5 33 3 27 5 27 38 56 4 20 2 50 1 2 5 8 1 3" ++
  " 1 29 2 3 4 10 7 9 7 64 32 39 4 12 9 54 3 29 2 27 5 26 7 4 12 7 80 73 55 51 13 51 7 46 8 10 6 38" ++
  " 3 29 8 2 208 31 1 42 1 3 2 2 16 6 8 9 33 46 8 42 22 26 38 28 20 23 9 78 4 36 9 62 1 5 13 25 7" ++
  " 10 6 53 1 18 8 39 9 96 1 20 11 18 1 47 62 7 1 1 1 4 1 15 1 11 6 59 5 10 6 4 1 8 2 2 2 22 1 7 1" ++
  " 2 1 5 1 10 2 2 2 3 2 1 6 1 5 7 2 7 3 5 11 10 1 1 2 1 1 38 1 10 1 1 2 1 1 4 1 10 1 2 8 2 29 92 1" ++
  " 5 30 72 8 10 166 54 2 38 34 69 11 10 6 13 19 58 6 10 6 20 28 27 2 15 4 23 185 60 100 83 12 8 2" ++
  " 1 2 8 1 2 1 30 1 2 2 12 9 10 70 8 2 46 2 11 27 72 8 83 13 73 7 10 86 8 88 34 14 10 6 9 1 45 1" ++
  " 14 10 29 3 32 2 22 1 14 73 7 1 2 1 44 3 1 1 2 1 9 8 10 6 6 1 2 1 37 1 2 1 6 7 10 6 44 4 10 246" ++
  " 25 7 17 1 41 3 29 85 1 15 50 13 923 102 111 1 5 11 196 2636 99 13 1072 16 22 10 3995 5 583 6841" ++
  " 58 1734 569 7 31 1 10 4 81 1 10 6 30 2 6 10 70 10 10 1 7 1 21 5 19 432 58 198 91 5 25 2 25 44" ++
  " 75 4 57 7 17 64 5 11 7 9 7382 41 32 97 115 8701 4 1 7 1 2 1 291 15 1 29 3 2 1 14 4 8 396 2308" ++
  " 107 5 13 3 9 7 10 2 4 3936 253 3 436 6 23 15 17 15 46 2 23 9 116 60 246 10 39 2 74 8 112 21 70" ++
  " 122 20 12 20 12 87 9 25 135 85 1 71 1 2 2 1 2 2 2 4 1 12 1 1 1 7 1 65 1 4 2 8 1 7 1 28 1 4 1 5" ++
  " 1 1 3 7 1 340 2 292 2 702 15 5 1 15 1104 31 6 6 213 7 1 17 2 7 1 2 1 5 5 62 33 1 112 45 3 14 2" ++
  " 10 4 2 320 31 17 58 5 1 464 42 214 43 4 1 192 31 1 22 8 2 224 7 1 4 1 2 1 15 1 197 2 16 41 76 4" ++
  " 10 4 2 785 68 76 61 194 4 1 27 1 2 1 1 2 1 1 10 1 4 1 1 1 1 6 1 4 1 1 1 1 1 1 3 1 2 1 1 2 1 1 1" ++
  " 1 1 1 1 1 1 1 2 1 1 2 4 1 7 1 4 1 4 1 1 1 10 1 17 5 3 1 5 1 17 52 2 270 44 4 100 12 15 2 15 1" ++
  " 15 1 37 10 174 56 29 13 44 4 9 7 2 14 6 154 985 3 17 3 13 3 218 6 12 4 1 15 12 4 56 8 10 6 40 8" ++
  " 30 2 12 4 2 14 9 39 344 8 14 2 13 3 11 3 57 1 1 4 16 2 12 4 10 7 147 1 103 1029 42720 32 4382 2" ++
  " 5774 2 7473 15 622 2466 542 1506 4939 5 8490 707718 240 196112"

private def printEnds : Array Nat :=
  ((printRuns.splitOn " ").foldl (fun (a : Nat × Array Nat) s =>
    let k := a.1 + s.toNat?.getD 0
    (k, a.2.push k)) (128, #[])).2

-- Upper bound: the first run whose exclusive end is greater than n.
private def runAt (n : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | k+1, lo, hi =>
    if lo ≥ hi then lo else
    let mid := (lo + hi) / 2
    if n < printEnds[mid]?.getD 0 then runAt n k lo mid
    else runAt n k (mid+1) hi

private def escapeChar (delim c : Char) : String :=
  let n := c.toNat
  if c == delim || c == '\\' then String.ofList ['\\', c] else
  match n with
  | 7  => "\\a" | 8 => "\\b" | 9 => "\\t" | 10 => "\\n" | 11 => "\\v"
  | 12 => "\\f" | 13 => "\\r"
  | _ =>
    if n < 32 || n == 127 then "\\x" ++ String.ofList (hexChars 2 n []) else
    if n < 128 || (runAt n printEnds.size 0 printEnds.size) % 2 == 1 then String.singleton c
    else if n < 65536 then "\\u" ++ String.ofList (hexChars 4 n [])
    else "\\U" ++ String.ofList (hexChars 8 n [])

private def quoted (s : String) : String :=
  "\"" ++ String.join (s.toList.map (escapeChar '"')) ++ "\""

private def stateChar (c : Char) : String :=
  -- Shorthands are looked up by byte even when a positional word is UTF-8.
  let b := (String.singleton c).toUTF8.data.toList.headD 0
  "'" ++ escapeChar '\'' (Char.ofNat b.toNat) ++ "'"

private structure Cursor where
  opts : Opts := {}
  help : Bool := false
  version : Bool := false
  noDescriptions : Bool := false
  changed : List String := []
  revPos : List String := []
  afterDash : Bool := false

private inductive Setter where
  | switch (set : Cursor → Bool → Cursor)
  | string (set : Opts → String → Opts)
  | integer (set : Opts → Int → Opts)

private structure Flag where
  name : String
  short : Option Char
  usage : String
  setter : Setter

private def switchOpt (set : Opts → Bool → Opts) : Setter :=
  .switch fun st b => {st with opts := set st.opts b}

-- Parse and suggest from the same descriptors. Order matters: completion
-- visits inherited flags first, then the local flags of the selected command.
private def flags : List Flag := [
  ⟨"attr", some 'a', "Extract an attribute value instead of node content for provided CSS query",
    .string fun s v => {s with attr := v}⟩,
  ⟨"color", some 'c', "Force colorful output",
    switchOpt fun s v => {s with color := v}⟩,
  ⟨"compact", none, "Compact JSON output (no indentation)",
    switchOpt fun s v => {s with compact := v}⟩,
  ⟨"depth", some 'd', "Maximum nesting depth for JSON output (-1 for unlimited)",
    .integer fun s v => {s with depth := v}⟩,
  ⟨"extract", some 'e', "Extract a single node from XML",
    .string fun s v => {s with extract := v}⟩,
  ⟨"help", some 'h', "Print this help message",
    .switch fun s v => {s with help := v}⟩,
  ⟨"html", some 'm', "Use HTML formatter",
    switchOpt fun s v => {s with html := v}⟩,
  ⟨"in-place", some 'i', "Format file in place",
    switchOpt fun s v => {s with inPlace := v}⟩,
  ⟨"indent", none, "Use the given number of spaces for indentation",
    .integer fun s v => {s with indent := v}⟩,
  ⟨"json", some 'j', "Output the result as JSON",
    switchOpt fun s v => {s with json := v}⟩,
  ⟨"no-color", none, "Disable colorful output",
    switchOpt fun s v => {s with noColor := v}⟩,
  ⟨"node", some 'n', "Return the node content instead of text",
    switchOpt fun s v => {s with node := v}⟩,
  ⟨"query", some 'q', "Extract the node(s) using CSS selector",
    .string fun s v => {s with query := v}⟩,
  ⟨"tab", none, "Use tabs for indentation",
    switchOpt fun s v => {s with tab := v}⟩,
  ⟨"version", some 'v', "Print version information",
    .switch fun s v => {s with version := v}⟩,
  ⟨"xpath", some 'x', "Extract the node(s) from XML",
    .string fun s v => {s with xpath := v}⟩
]

private def globals := flags.filter fun f => f.name != "help" && f.name != "version"

private inductive Shell where
  | bash | fish | powershell | zsh

private def Shell.name : Shell → String
  | .bash => "bash" | .fish => "fish" | .powershell => "powershell" | .zsh => "zsh"

private def shells : List Shell := [.bash, .fish, .powershell, .zsh]

private def Shell.help : Shell → String
  | .bash => Xq.CompletionData.bashHelp
  | .fish => Xq.CompletionData.fishHelp
  | .powershell => Xq.CompletionData.powershellHelp
  | .zsh => Xq.CompletionData.zshHelp

private def Shell.script : Shell → String
  | .bash => Xq.CompletionData.bashScript
  | .fish => Xq.CompletionData.fishScript
  | .powershell => Xq.CompletionData.powershellScript
  | .zsh => Xq.CompletionData.zshScript

private inductive Place where
  | root | group | shell (sh : Shell)

private def localHelp (cmd : String) : Flag :=
  ⟨"help", some 'h', "help for " ++ cmd, .switch fun s v => {s with help := v}⟩

private def noDescFlag : Flag :=
  ⟨"no-descriptions", none, "disable completion descriptions",
   .switch fun s v => {s with noDescriptions := v}⟩

private def Place.flagSet : Place → List Flag
  | .root => flags
  | .group => globals ++ [localHelp "completion"]
  | .shell sh => globals ++ [localHelp sh.name, noDescFlag]

private def invalidValue (f : Flag) (s parser why : String) : String :=
  let flag := match f.short with
    | none => "--" ++ f.name
    | some c => "-" ++ String.singleton c ++ ", --" ++ f.name
  let q := quoted s
  "invalid argument " ++ q ++ " for \"" ++ flag ++ "\" flag: strconv." ++
    parser ++ ": parsing " ++ q ++ ": " ++ why

private def assign (st : Cursor) (f : Flag) (v : String) : Except String Cursor :=
  let st := if st.changed.contains f.name then st else {st with changed := f.name :: st.changed}
  match f.setter with
  | .string set => .ok {st with opts := set st.opts v}
  | .integer set =>
      match goInt v with
      | .ok n => .ok {st with opts := set st.opts n}
      | .error why => .error (invalidValue f v "ParseInt" why)
  | .switch set =>
      match goBool v with
      | some b => .ok (set st b)
      | none => .error (invalidValue f v "ParseBool" "invalid syntax")

-- Keep the pending operand explicit: it is an error when executing the
-- command but may be the very word being completed in a completion request.
private inductive Step where
  | done (st : Cursor)
  | needs (st : Cursor) (f : Flag) (display : String)

private def longFlag (fs : List Flag) (st : Cursor) (cs : List Char) : Except String Step := do
  let name := String.ofList (cs.takeWhile (· != '='))
  if cs.head? == some '-' || name.isEmpty then
    throw ("bad flag syntax: --" ++ String.ofList cs)
  let some f := fs.find? (·.name == name)
    | throw ("unknown flag: --" ++ name)
  match cs.dropWhile (· != '=') with
  | _ :: value => return .done (← assign st f (String.ofList value))
  | [] =>
    match f.setter with
    | .switch _ => return .done (← assign st f "true")
    | _ => return .needs st f ("--" ++ name)

private def shorts (fs : List Flag) (st : Cursor) : List Char → Except String Step
  | [] => .ok (.done st)
  | c :: cs => do
    let some f := fs.find? (·.short == some c)
      | throw ("unknown shorthand flag: " ++ stateChar c ++ " in -" ++ String.ofList (c :: cs))
    match cs with
    | '=' :: v :: value => return .done (← assign st f (String.ofList (v :: value)))
    | _ =>
      match f.setter with
      | .switch _ => shorts fs (← assign st f "true") cs
      | _ =>
        if cs.isEmpty then return .needs st f (stateChar c ++ " in -" ++ String.singleton c)
        else return .done (← assign st f (String.ofList cs))

private def scan (fs : List Flag) (st : Cursor) : List String → Except String Step
  | [] => .ok (.done st)
  | a :: rest => do
    if a == "--" then return .done {st with revPos := rest.reverse ++ st.revPos, afterDash := true}
    let step ← match a.toList with
      | '-' :: '-' :: cs => longFlag fs st cs
      | '-' :: c :: cs => shorts fs st (c :: cs)
      | _ => pure (.done {st with revPos := a :: st.revPos})
    match step with
    | .done s => scan fs s rest
    | .needs s f display =>
      match rest with
      | [] => return .needs s f display
      | v :: tail => scan fs (← assign s f v) tail

private def missing (display : String) := "flag needs an argument: " ++ display

private def parseFlags (p : Place) (argv : List String) : Except Result Cursor :=
  match scan p.flagSet {} argv with
  | .error why => .error (cliError why)
  | .ok (.needs _ _ display) => .error (cliError (missing display))
  | .ok (.done st) => .ok st

-- Command discovery happens before flag parsing. In the discovery pass a
-- bare long flag or lone shorthand that is not a known switch skips its
-- operand. Local child help flags are installed after this pass.
private def wantsOperand : Option Flag → Bool
  | some ⟨_, _, _, .switch _⟩ => false
  | _ => true

private def skipOperand (fs : List Flag) (a : String) : Bool :=
  match a.toList with
  | '-' :: '-' :: cs => !cs.contains '=' && wantsOperand (fs.find? (·.name == String.ofList cs))
  | ['-', c] => wantsOperand (fs.find? (·.short == some c))
  | _ => false

-- Return the first positional word and argv with just that occurrence
-- removed. Never search beyond a filename or the end-of-options marker.
private def firstWord (fs : List Flag) (rev : List String) :
    List String → Option (String × List String)
  | [] => none
  | a :: rest =>
    if a == "--" then none
    else if a != "-" && a.startsWith "-" then
      if skipOperand fs a then
        match rest with
        | [] => none
        | v :: tail => firstWord fs (v :: a :: rev) tail
      else firstWord fs (a :: rev) rest
    else some (a, rev.reverse ++ rest)

private def shellPlace (rest : List String) : Place × List String :=
  match firstWord globals [] rest with
  | some (name, tail) =>
      match shells.find? (·.name == name) with
      | some sh => (.shell sh, tail)
      | none => (.group, rest)
  | none => (.group, rest)

private inductive Route where
  | run (p : Place) (args : List String)
  | request (withDesc : Bool) (words : List String)

private def route (args : List String) : Route :=
  match firstWord flags [] args with
  | some ("completion", rest) =>
      let (p, tail) := shellPlace rest
      .run p tail
  | some ("__complete", rest) => .request true rest
  | some ("__completeNoDesc", rest) => .request false rest
  | _ => .run .root args

private def runCommand (p : Place) (argv : List String) : Except Result (Opts × List String) := do
  let st ← parseFlags p argv
  let files := st.revPos.reverse
  match p with
  | .root =>
    if st.help then throw (ok helpText)
    if st.version then throw (ok "xq version 1.4.0\n")
    let o := st.opts
    if o.indent < 0 || o.indent > 8 then
      throw (cliError "indent should be between 0-8 spaces")
    return (o, files)
  | .group => throw (ok Xq.CompletionData.baseHelp)
  | .shell sh =>
    if st.help then throw (ok sh.help)
    if let a :: _ := files then
      throw (cliError ("unknown command " ++ quoted a ++ " for \"xq completion " ++ sh.name ++ "\""))
    throw (ok (if st.noDescriptions then sh.script.replace "__complete" "__completeNoDesc" else sh.script))

private abbrev Candidate := String × String

private def flagChoices (fs : List Flag) (st : Cursor) (cur : String) : List Candidate :=
  fs.flatMap fun f =>
    if st.changed.contains f.name then [] else
    let long := "--" ++ f.name
    let words := match f.short with
      | some c => [long, "-" ++ String.singleton c]
      | none => [long]
    (words.filter (·.startsWith cur)).map (fun w => (w, f.usage))

private def shellChoices (cur : String) : List Candidate :=
  ((shells.map Shell.name).filter (·.startsWith cur)).map fun n =>
    (n, "Generate the autocompletion script for " ++ n)

-- A shell completion response has two independent streams, even when there
-- are no candidates: the integer on stdout and its symbolic name on stderr.
private def response (withDesc noFile : Bool) (choices : List Candidate) (debugMsg : String := "") :
    Result :=
  let lines := choices.map fun (word, desc) =>
    word ++ (if withDesc then "\t" ++ desc else "") ++ "\n"
  { out := String.join lines ++ (if noFile then ":4\n" else ":0\n")
    err := debugMsg ++ "Completion ended with directive: " ++
      (if noFile then "ShellCompDirectiveNoFileComp\n" else "ShellCompDirectiveDefault\n") }

private def parseDebug (args : List String) (why : String) : String :=
  "[Debug] [Error] Error while parsing flags from args [" ++ String.intercalate " " args ++
    "]: " ++ why ++ "\n"

private def completeIn (p : Place) (withDesc : Bool) (args : List String) (cur : String) : Result :=
  let fs := p.flagSet
  match scan fs {} args with
  | .error why => response withDesc false [] (parseDebug args why)
  | .ok (.needs _ _ display) =>
    if cur.startsWith "-" then response withDesc false [] (parseDebug args (missing display))
    else response withDesc false []
  | .ok (.done st) =>
    if st.afterDash then response withDesc false []
    else if cur.startsWith "-" then
      if cur.toList.contains '=' then response withDesc false []
      else response withDesc true (flagChoices fs st cur)
    else
      match p with
      | .group =>
        let offers := if st.revPos.isEmpty then shellChoices cur else []
        response withDesc (!offers.isEmpty) offers
      | _ => response withDesc false []

private def requestResult (withDesc : Bool) (words : List String) : Result :=
  match words.reverse with
  | [] => cliError "requires at least 1 arg(s), only received 0"
  | cur :: rev =>
    let prev := rev.reverse
    match route prev with
    | .run p args => completeIn p withDesc args cur
    | .request _ args => completeIn .root withDesc args cur

-- argv excludes the executable name. The error arm contains all terminal
-- results (including successful help, version, scripts and requests).
def parse (argv : List String) : Except Result (Opts × List String) :=
  match route argv with
  | .run p args => runCommand p args
  | .request withDesc words => .error (requestResult withDesc words)

-- After the explicit boundary no suffix can select a subcommand, alter an
-- option, or trigger a CLI validation, regardless of the words it contains.
theorem parse_after_terminator (suffix : List String) :
    parse ("--" :: suffix) = .ok (({} : Opts), suffix) := by
  cases suffix with
  | nil => simp [parse, route, firstWord, runCommand, parseFlags, scan] <;> rfl
  | cons a rest =>
    simp [parse, route, firstWord, runCommand, parseFlags, scan]
    change Except.ok (({} : Opts), (rest.reverse ++ [a]).reverse) = _
    simp

end Xq.Cli

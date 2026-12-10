import CapsLog.Types
import Std.Data.TreeMap.Basic
namespace CapsLog.Options

open CapsLog.Types

/- Help text reproduced from the supplied Caps-Log README.
MIT License

Copyright (c) 2022 Nikola Dućak

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
def helpText : String := String.intercalate "\n" [
  "Allowed options:",
  "  -h [ --help ]                         Show this message.",
  "  -c [ --config ] arg                   Override the default config file path",
  "                                        (~/.caps-log/config.ini).",
  "  --log-dir-path arg (=~/.caps-log/day/)",
  "                                        Path where log files are stored.",
  "  --log-name-format arg (=d%y_%m_%d.md) Format in which log entry markdown",
  "                                        files are saved.",
  "  --sunday-start                        Display Sunday as the first day of the",
  "                                        week.",
  "  --first-line-section                  Treat the first line of a log entry as a",
  "                                        section title instead of ignoring it.",
  "  --password arg                        Password for encrypted log repositories",
  "                                        or to be used with --encrypt/--decrypt.",
  "  --encrypt                             Apply encryption to all logs in the log",
  "                                        directory path (requires --password).",
  "  --decrypt                             Apply decryption to all logs in the log",
  "                                        directory path (requires --password).",
  ""]

private def trim (s : String) : String := s.trimAscii.toString

-- Only the first '=' is structural. In particular, a password may contain '='.
private def assignment (s : String) : String × Option String :=
  let key := s.takeWhile (· != '=')
  let tail_ := s.dropWhile (· != '=')
  (key.toString, if tail_.isEmpty then none else some (tail_.drop 1).toString)

private def readBool (key value : String) : Except String Bool :=
  match value.toLower with
  | "true" | "yes" | "1" | "on" => .ok true
  | "false" | "no" | "0" | "off" => .ok false
  | _ => .error s!"invalid boolean for {key} (expected true or false)"

private inductive Field where
  | text (put : Config → String → Config)
  | flag (put : Config → Bool → Config)

private def Field.assign (field : Field) (c : Config) (key value : String) : Except String Config := do
  if value.isEmpty then throw s!"missing value for {key}"
  match field with
  | .text put => return put c value
  | .flag put => return put c (← readBool key value)

private def sharedField : String → Option Field
  | "log-dir-path" => some (.text fun c v => { c with logDir := v })
  | "log-filename-format" | "log-name-format" => some (.text fun c v => { c with nameFormat := v })
  | "password" => some (.text fun c v => { c with password := some v })
  | "sunday-start" => some (.flag fun c b => { c with sundayStart := b })
  | "first-line-section" => some (.flag fun c b => { c with firstLineSection := b })
  | _ => none

private def argField : String → Option Field
  | "-h" | "--help" => some (.flag fun c b => { c with help := b })
  | "-c" | "--config" => some (.text fun c v => { c with configPath := v })
  | "--encrypt" => some (.flag fun c b => { c with encrypt := b })
  | "--decrypt" => some (.flag fun c b => { c with decrypt := b })
  | key => if key.startsWith "--" then sharedField (key.drop 2).toString else none

/-- Apply arguments left to right. A bare switch enables it. The attached form
can supply a boolean explicitly, or a string even when it looks like an option. -/
def parseArgs (args : List String) (base : Config) : Except String Config := go args base
where
  go : List String → Config → Except String Config
    | [], c => .ok c
    | arg :: rest, c => do
      let (key, inlineVal) := assignment arg
      let some field := argField key | throw s!"unknown option: {key}"
      match inlineVal, field with
      | some value, f => go rest (← f.assign c key value)
      | none, .flag put => go rest (put c true)
      | none, .text put =>
        match rest with
        | [] => throw s!"missing value for {key}"
        | value :: more =>
          if value.isEmpty || (value.startsWith "-" && value != "-") then
            throw s!"missing value for {key} (use {key}=VALUE for a value beginning with '-')"
          go more (put c value)

-- Command actions (help, encrypt, decrypt) and config-file selection are CLI-only.
private def iniField : String → Option Field
  | "git.enable-git-log-repo" => some (.flag fun c b => { c with gitEnabled := b })
  | "git.ssh-key-path" => some (.text fun c v => { c with sshKey := v })
  | "git.ssh-pub-key-path" => some (.text fun c v => { c with sshPubKey := v })
  | "git.repo-root" => some (.text fun c v => { c with repoRoot := v })
  | "git.remote-name" => some (.text fun c v => { c with remoteName := v })
  | "git.main-branch-name" => some (.text fun c v => { c with branchName := v })
  | key => sharedField key

-- Split at whitespace followed by a comment marker. At the start of
-- a value, keep compact tokens such as #00ffaa even after padding. A
-- standalone marker after padding ("key=  # note") supplies no value.
private def withoutComment (s : String) : String := Id.run do
  let t := trim s
  if !(s.takeWhile Char.isWhitespace).isEmpty then
    let first := (t.takeWhile fun c => !c.isWhitespace).toString
    if first == "#" || first == ";" then return ""
  let mut out := ""
  let mut space := false
  for c in t do
    if space && (c == '#' || c == ';') then break
    out := out.push c
    space := c.isWhitespace
  return trim out

private def validPath (s : String) : Bool :=
  (s.splitOn ".").all fun part =>
    !part.isEmpty && part == trim part &&
      !(part.toList.any fun c => c == '[' || c == ']' || c == '=')

private def themePath (path : String) : Bool :=
  path.startsWith "view.annual-view.theme." || path.startsWith "view.scratchpad-view.theme."

private def bounded (s : String) (limit : Nat) : Bool :=
  match s.toNat? with
  | none => false
  | some n => decide (n ≤ limit)

private def ansiName (s : String) : Bool :=
  let base := if s.startsWith "bright" then (s.drop 6).toString else s
  ["black", "red", "green", "yellow", "blue", "magenta", "cyan", "white"].contains base

private def validColor (value : String) : Bool := Id.run do
  let v := value.toLower
  if v == "default" then return true
  if v.startsWith "#" then
    let digits := (v.drop 1).toString.toList
    return digits.length == 6 && digits.all fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')
  let [fnName, tail_] := v.splitOn "(" | return false
  if !tail_.endsWith ")" then return false
  let args := ((tail_.dropEnd 1).toString.splitOn ",").map trim
  match trim fnName, args with
  | "ansi16", [x] => return bounded x 15 || ansiName x
  | "ansi256", [x] => return bounded x 255
  | "rgb", [_, _, _] | "rgba", [_, _, _, _] => return args.all (bounded · 255)
  | _, _ => return false

-- Store the original strings, not renderer-specific objects. Validate the
-- documented typed properties without dropping extra keys under either theme.
private def checkTheme (path value : String) : Except String Unit := do
  let parts := path.splitOn "."
  let leaf := parts.getLastD ""
  if ["bold", "italic", "underlined", "dim", "inverted", "strikethrough", "blink"].contains leaf then
    let _ ← readBool path value
  else if ["border", "calendar-border", "calendar-month-border"].contains leaf then
    unless ["light", "dashed", "heavy", "double", "rounded", "empty"].contains value.toLower do
      throw s!"invalid border style for {path}"
  else if ["fgcolor", "bgcolor"].contains leaf ||
      (parts.contains "markdown-theme" && ["header1", "header2", "header3", "header4",
        "header5", "header6", "list", "quote", "code-fg"].contains leaf) then
    unless validColor value do throw s!"invalid color for {path}"

-- Keep first-seen order, but replace an overridden binding (including any
-- shadow bindings for that key in the base). Unmentioned keys are unchanged.
private def putTheme (key value : String) : List (String × String) → List (String × String)
  | [] => [(key, value)]
  | (k, v) :: xs =>
    if k == key then (key, value) :: xs.filter (fun p => p.1 != key)
    else (k, v) :: putTheme key value xs

private def monthLimit : Nat → Nat
  | 2 => 29
  | 4 | 6 | 9 | 11 => 30
  | 1 | 3 | 5 | 7 | 8 | 10 | 12 => 31
  | _ => 0

private def readDate (key value : String) : Except String (Nat × Nat) := do
  let bad := s!"invalid date for {key} (expected day.month or day.month.)"
  match value.splitOn "." with
  | [ds, ms] | [ds, ms, ""] =>
    let some d := ds.toNat? | throw bad
    let some m := ms.toNat? | throw bad
    if 0 < d ∧ d ≤ monthLimit m then return (m, d) else throw bad
  | _ => throw bad

private structure EventDraft where
  line : Nat
  name : Option String := none
  date : Option (Nat × Nat) := none

private structure IniState where
  cfg : Config
  sectionPath : String := ""
  drafts : Std.TreeMap String EventDraft := {}

-- The group is the entire path between calendar-events and name/date;
-- it need not be named "birthdays", nor must its keys occur contiguously.
private def applyIni (st : IniState) (line : Nat) (path value : String) : Except String IniState := do
  if value.isEmpty then throw s!"missing value for {path}"
  if let some field := iniField path then
    return { st with cfg := ← field.assign st.cfg path value }
  if path == "calendar-events.recent-events-window" then
    let some n := value.toNat? | throw s!"invalid nonnegative integer for {path}"
    return { st with cfg := { st.cfg with recentWindow := n } }
  if themePath path then
    checkTheme path value
    return { st with cfg := { st.cfg with theme := putTheme path value st.cfg.theme } }
  if path.startsWith "calendar-events." then
    if let leaf :: mid :: rest := (path.splitOn ".").reverse then
      let id_ := String.intercalate "." (mid :: rest).reverse
      if id_.startsWith "calendar-events." then
        let draft := st.drafts.getD id_ { line := line }
        match leaf with
        | "name" => return { st with drafts := st.drafts.insert id_ { draft with name := some value } }
        | "date" =>
          let date ← readDate path value
          return { st with drafts := st.drafts.insert id_ { draft with date := some date } }
        | _ => throw s!"unknown option: {path}"
  throw s!"unknown option: {path}"

private def readLine (st : IniState) (n : Nat) (raw : String) : Except String IniState := do
  let line := trim raw
  if line.isEmpty || line.startsWith "#" || line.startsWith ";" then return st
  if line.startsWith "[" then
    let header := withoutComment line
    unless header.endsWith "]" do throw "malformed section header"
    let sectionPath := trim ((header.drop 1).dropEnd 1).toString
    unless validPath sectionPath do throw "invalid section name"
    return { st with sectionPath := sectionPath }
  let (left, val?) := assignment line
  let some right := val? | throw "expected key=value"
  let key := trim left
  unless validPath key do throw "invalid option name"
  let path := if st.sectionPath.isEmpty then key else st.sectionPath ++ "." ++ key
  applyIni st n path (withoutComment right)

private def readLines : List String → Nat → IniState → Except String IniState
  | [], _, st => .ok st
  | l :: ls, n, st =>
    match readLine st n l with
    | .ok st' => readLines ls (n + 1) st'
    | .error e => .error s!"config line {n}: {e}"

private def finishEvent (p : String × EventDraft) : Except String AnnualEvent := do
  let (key, draft) := p
  let some name := draft.name | throw s!"config line {draft.line}: missing {key}.name"
  let some (month, day) := draft.date | throw s!"config line {draft.line}: missing {key}.date"
  let groupName := String.intercalate "." ((key.splitOn ".").drop 1).dropLast
  return { name := name, month := month, day := day, groupName }

/-- Read the documented settings, composing section and key into one dotted
path. New annual events follow existing ones, in first-appearance order.
Neither parser performs filesystem operations or validates cross-option rules. -/
def parseIni (s : String) (base : Config) : Except String Config := do
  if s.isEmpty then return base
  let st ← readLines (s.splitOn "\n") 1 { cfg := base }
  if st.drafts.isEmpty then return st.cfg
  let ordered := st.drafts.toList.mergeSort fun a b => a.2.line ≤ b.2.line
  let events ← ordered.mapM finishEvent
  return { st.cfg with events := st.cfg.events ++ events }

end CapsLog.Options

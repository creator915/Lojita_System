import CapsLog.Types
namespace CapsLog.Options
open CapsLog.Types

def helpText : String :=
  String.join [
    "Allowed options:\n",
    "  -h [ --help ]                         Show this message.\n",
    "  -c [ --config ] arg                   Override the default config file path\n",
    "                                        (~/.caps-log/config.ini).\n",
    "  --log-dir-path arg (=~/.caps-log/day/)\n",
    "                                        Path where log files are stored.\n",
    "  --log-name-format arg (=d%y_%m_%d.md) Format in which log entry markdown\n",
    "                                        files are saved.\n",
    "  --sunday-start                        Display Sunday as the first day of the\n",
    "                                        week.\n",
    "  --first-line-section                  Treat the first line of a log entry as a\n",
    "                                        section title instead of ignoring it.\n",
    "  --password arg                        Password for encrypted log repositories\n",
    "                                        or to be used with --encrypt/--decrypt.\n",
    "  --encrypt                             Apply encryption to all logs in the log\n",
    "                                        directory path (requires --password).\n",
    "  --decrypt                             Apply decryption to all logs in the log\n",
    "                                        directory path (requires --password).\n"]

private abbrev Settings := List (String × String)

-- CLI/INI both accept the spelling in the help and the spelling in the INI example.
private def canonical (k : String) : String :=
  if k == "log-filename-format" then "log-name-format" else k

private def trim (s : String) : String := s.trimAscii.toString

-- Split only once. In particular the RHS of --password=a=b is a=b.
private def splitEq (s : String) : String × Option String :=
  let (lhs, rest) := s.toList.span (· != '=')
  (String.ofList lhs, match rest with
    | [] => none
    | _ :: rhs => some (String.ofList rhs))

private structure CliState where
  help : Bool := false
  path : Option String := none
  rev : Settings := []

private def valueKeys : List String :=
  ["config", "log-dir-path", "log-name-format", "password"]

private def switchKeys : List String :=
  ["help", "sunday-start", "first-line-section", "encrypt", "decrypt"]

private def splitOption (arg : String) : Except String (String × Option String) :=
  if arg.startsWith "--" then
    let (name, attached) := splitEq (arg.drop 2).toString
    .ok (canonical name, attached)
  else if arg == "-h" then .ok ("help", none)
  else if arg == "-c" then .ok ("config", none)
  else if arg.startsWith "-c=" then .ok ("config", some (arg.drop 3).toString)
  else if arg.startsWith "-c" then .ok ("config", some (arg.drop 2).toString)
  else if arg.startsWith "-" then .error "unknown command-line option"
  else .error "unexpected positional argument"

-- The caller has recognized k before building any diagnostic containing it.
private def addCli (s : CliState) (k v : String) : Except String CliState :=
  if k == "help" then .ok { s with help := true }
  else if v.isEmpty && k != "password" then .error ("empty value for --" ++ k)
  else if k == "config" then
    if s.path.isSome then .error "duplicate --config option"
    else .ok { s with path := some v }
  else if s.rev.any (fun p => p.1 == k) then .error ("duplicate --" ++ k ++ " option")
  else if (k == "encrypt" && s.rev.any (fun p => p.1 == "decrypt")) ||
          (k == "decrypt" && s.rev.any (fun p => p.1 == "encrypt")) then
    .error "--encrypt and --decrypt are mutually exclusive"
  else .ok { s with rev := (k, v) :: s.rev }

private def scanArgs : List String → CliState → Except String CliState
  | [], s => .ok s
  | arg :: more, s => do
    if arg == "--" then
      if more.isEmpty then return s
      else throw "unexpected positional argument"
    let (k, attached) ← splitOption arg
    if switchKeys.contains k then
      if attached.isSome then throw ("--" ++ k ++ " does not take a value")
      scanArgs more (← addCli s k "true")
    else if valueKeys.contains k then
      match attached with
      | some v => scanArgs more (← addCli s k v)
      | none =>
        match more with
        | [] => throw ("missing value for --" ++ k)
        | v :: tail =>
          if v != "-" && v.startsWith "-" then throw ("missing value for --" ++ k)
          scanArgs tail (← addCli s k v)
    else throw "unknown command-line option"

/-- Parse argv without the program name. Defaults (including the default config path)
    are not overrides. Use the attached form for values beginning with an option prefix. -/
def parseArgs (args : List String) : Except String (Bool × Option String × List (String × String)) := do
  let s ← scanArgs args {}
  return (s.help, s.path, s.rev.reverse)

private def commentStart (c : Char) : Bool := c == '#' || c == ';'

private def commentLine (s : String) : Bool := s.startsWith "#" || s.startsWith ";"

private def blankOrComment (s : String) : Bool :=
  let t := trim s
  t.isEmpty || commentLine t

-- A comment inside an unquoted value needs a preceding space. The first
-- non-space character belongs to the value (e.g. #00ffaa or a password).
private def uncomment (afterSpace : Bool) : List Char → List Char
  | [] => []
  | c :: cs =>
    if afterSpace && commentStart c then [] else c :: uncomment c.isWhitespace cs

private def iniValue (rhs : String) : Except String String :=
  let v := trim rhs
  match v.toList with
  | [] => .ok ""
  | q :: cs =>
    if q == '"' || q == '\'' then
      let (body, rest) := cs.span (· != q)
      match rest with
      | [] => .error "unterminated quoted value"
      | _ :: afterQuote =>
        if blankOrComment (String.ofList afterQuote) then .ok (String.ofList body)
        else .error "unexpected text after quoted value"
    else .ok (trim (String.ofList (uncomment false (q :: cs))))

private def validKey (s : String) : Bool :=
  !s.isEmpty && (s.splitOn ".").all (fun part => !(trim part).isEmpty)

private def sectionName (s : String) : Except String String :=
  let (body, rest) := (s.drop 1).toString.toList.span (· != ']')
  let sect := trim (String.ofList body)
  match rest with
  | _ :: tail =>
    if validKey sect && blankOrComment (String.ofList tail) then .ok sect
    else .error "invalid section header"
  | [] => .error "unterminated section header"

private structure Setting where
  key : String
  val : String
  line : Option Nat -- none denotes an explicit override

private def parseIniLine (sect line : String) (n : Nat) :
    Except String (String × Option Setting) := do
  let s := trim line
  if s.isEmpty || commentLine s then return (sect, none)
  if s.startsWith "[" then return (← sectionName s, none)
  let (lhs, some rhs) := splitEq s | throw "expected key=value"
  let key := trim lhs
  if !validKey key then throw "invalid option name"
  let full := canonical (if sect.isEmpty then key else sect ++ "." ++ key)
  return (sect, some ⟨full, ← iniValue rhs, some n⟩)

private def located (line : Option Nat) (msg : String) : String :=
  match line with
  | none => "override: " ++ msg
  | some n => "config line " ++ toString n ++ ": " ++ msg

private def readIni : List String → Nat → String → List Setting → Except String (List Setting)
  | [], _, _, acc => .ok acc.reverse
  | line :: ls, n, sect, acc =>
    match parseIniLine sect line n with
    | .error msg => .error (located (some n) msg)
    | .ok (next, item) => readIni ls (n+1) next (match item with | none => acc | some s => s :: acc)

private def readBool (s : String) : Except String Bool :=
  match (trim s).toLower with
  | "true" | "yes" | "on" | "1" => .ok true
  | "false" | "no" | "off" | "0" => .ok false
  | _ => .error "expected a boolean (true or false)"

private def nonempty (s msg : String) : Except String String :=
  if s.isEmpty then .error msg else .ok s

private def readDate (s : String) : Except String (Nat × Nat) := do
  let bad := "expected a valid annual date (DD.MM or DD.MM.)"
  let (dd, mm) ← match (trim s).splitOn "." with
    | [dd, mm] | [dd, mm, ""] => pure (dd, mm)
    | _ => throw bad
  if dd.length > 2 || mm.length > 2 then throw bad
  let some d := dd.toNat? | throw bad
  let some m := mm.toNat? | throw bad
  -- A recurring anniversary may fall on February 29.
  if validDate ⟨2000, m, d⟩ then return (d, m) else throw bad

private def ansiNames : List String :=
  ["black", "red", "green", "yellow", "blue", "magenta", "cyan", "white",
   "brightblack", "brightred", "brightgreen", "brightyellow", "brightblue",
   "brightmagenta", "brightcyan", "brightwhite"]

private def below (limit : Nat) (s : String) : Bool :=
  match s.toNat? with | some n => n < limit | none => false

private def isHexDigit (c : Char) : Bool := c.isDigit || ('a' ≤ c && c ≤ 'f')

private def isColor (value : String) : Bool :=
  let s := (trim value).toLower
  if s == "default" then true
  else if s.startsWith "#" then s.length == 7 && (s.drop 1).toString.toList.all isHexDigit
  else
    let (name, rest) := s.toList.span (· != '(')
    match rest with
    | '(' :: tail =>
      if tail.getLast? != some ')' then false
      else
        let fields := ((String.ofList tail.dropLast).splitOn ",").map trim
        match String.ofList name, fields with
        | "rgb", [r, g, b] => [r, g, b].all (below 256)
        | "rgba", [r, g, b, a] => [r, g, b, a].all (below 256)
        | "ansi16", [x] => below 16 x || ansiNames.contains x
        | "ansi256", [x] => below 256 x
        | _, _ => false
    | _ => false

private def styleProperties : List String :=
  ["italic", "bold", "underlined", "dim", "inverted", "strikethrough", "blink"]

private def dateComponents : List String :=
  ["log-date", "empty-date", "highlighted-date", "weekend-date", "event-date", "todays-date"]

private def markdownColors : List String :=
  ["header1", "header2", "header3", "header4", "header5", "header6", "list", "quote", "code-fg"]

private inductive ThemeField | color | border | style

private def themeField? (view : String) (path : List String) : Option ThemeField :=
  let annual := view == "annual-view"
  let scratch := view == "scratchpad-view"
  match path with
  | [k] =>
    if annual && ["calendar-border", "calendar-month-border"].contains k then some .border else none
  | [component, k] =>
    let panel :=
      (annual && ["tags-menu", "sections-menu", "events-list", "log-entry-preview"].contains component) ||
      (scratch && ["menu", "preview"].contains component)
    if panel && k == "border" then some .border
    else if panel || (annual && dateComponents.contains component) then
      if k == "fgcolor" || k == "bgcolor" then some .color
      else if styleProperties.contains k then some .style else none
    else none
  | [component, "markdown-theme", k] =>
    if ((annual && component == "log-entry-preview") || (scratch && component == "preview")) &&
        markdownColors.contains k then some .color else none
  | _ => none

-- Validate without throwing away either the full key or the color notation.
private def checkTheme (view : String) (path : List String) (v : String) : Except String Unit := do
  match themeField? view path with
  | none => throw "unknown theme option"
  | some .style => let _ ← readBool v; return ()
  | some .color => if isColor v then return () else throw "invalid theme color"
  | some .border =>
    if ["light", "dashed", "heavy", "double", "rounded", "empty"].contains (trim v).toLower then return ()
    else throw "invalid theme border style"

private def readGit (g : GitConfig) (k v : String) : Except String GitConfig := do
  match k with
  | "enable-git-log-repo" => return { g with enabled := ← readBool v }
  | "repo-root" => return { g with root := v }
  | "remote-name" => return { g with remote := v }
  | "main-branch-name" => return { g with branch := v }
  | "ssh-key-path" => return { g with key := v }
  | "ssh-pub-key-path" => return { g with pubKey := v }
  | _ => throw "unknown git option"

private inductive Anchor | absolute | home | cwd
  deriving BEq

private def pathPart (anchor : Anchor) (rev : List String) (part : String) : List String :=
  if part.isEmpty || part == "." then rev
  else if part != ".." then part :: rev
  else match rev with
    | [] => if anchor == .absolute then [] else [".."]
    | last :: more => if last == ".." then ".." :: rev else more

private def pathParts (s : String) : Anchor × List String :=
  let parts := s.splitOn "/"
  let (a, rest) := if s.startsWith "/" then (Anchor.absolute, parts)
    else if parts.head? == some "~" then (.home, parts.drop 1) else (.cwd, parts)
  (a, (rest.foldl (pathPart a) []).reverse)

-- Compare components, not byte prefixes (/a/repo2 is not inside /a/repo).
-- Equal anchors and equal leading parent counts refer to the same base.
-- Other bases may need HOME/cwd, and physical checks may need symlink
-- resolution. These cases belong to the filesystem caller.
private def dirAllowed (dir root : String) : Bool :=
  let (a, ds) := pathParts dir
  let (b, rs) := pathParts root
  let (du, d) := ds.span (· == "..")
  let (ru, r) := rs.span (· == "..")
  a != b || du.length != ru.length || r.isPrefixOf d

private def finishGit (g : GitConfig) (dir : String) : Except String GitConfig := do
  if !g.enabled then return {}
  if g.root.isEmpty then throw "git.repo-root is required when git is enabled"
  if g.key.isEmpty then throw "git.ssh-key-path is required when git is enabled"
  if g.pubKey.isEmpty then throw "git.ssh-pub-key-path is required when git is enabled"
  if g.remote.isEmpty || g.branch.isEmpty then throw "git remote and branch names must be nonempty"
  if !dirAllowed dir g.root then throw "log-dir-path must be inside git.repo-root"
  return g

private structure EventFields where
  name : Option String := none
  date : Option (Nat × Nat) := none

private structure Draft where
  cfg : Config := {}
  groups : List (String × EventFields) := []

-- Replacement keeps the position of the first assignment. This gives events
-- declaration order even if name/date arrive in different orders or layers.
private def changeAt (keyOf : α → String) (k : String) (f : Option α → α) : List α → List α
  | [] => [f none]
  | x :: xs =>
    if keyOf x == k then f (some x) :: xs else x :: changeAt keyOf k f xs

private def merged (ini : List Setting) (overrides : Settings) : List Setting :=
  let extra : List Setting := overrides.map (fun (k, v) => ⟨canonical k, v, none⟩)
  (ini ++ extra).foldl (fun rows s => changeAt Setting.key s.key (fun _ => s) rows) []

private def addEventField (d : Draft) (group idx field v : String) : Except String Draft := do
  if (trim group).isEmpty || idx.isEmpty || !idx.toList.all Char.isDigit then
    throw "expected an annual event group and numeric index"
  let update ← match field with
    | "name" => do
      let name ← nonempty v "annual event name must be nonempty"
      pure (fun (e : EventFields) => { e with name := some name })
    | "date" => do
      let date ← readDate v
      pure (fun (e : EventFields) => { e with date := some date })
    | _ => throw "unknown annual event option"
  let id := group ++ "." ++ idx
  let groups := changeAt Prod.fst id
    (fun row => (id, update ((row.map Prod.snd).getD {}))) d.groups
  return { d with groups }

private def finishEvent (row : String × EventFields) : Except String Event :=
  match row.2.name, row.2.date with
  | some name, some (day, month) => .ok ⟨name, day, month, ((row.1.splitOn ".").head?.getD "")⟩
  | _, _ => .error "each annual event requires both name and date"

private def applySetting (d : Draft) (s : Setting) : Except String Draft := do
  let c := d.cfg
  let v := s.val
  let put (cfg : Config) : Except String Draft := .ok { d with cfg }
  match s.key with
  | "log-dir-path" => put { c with dir := ← nonempty v "log-dir-path must be nonempty" }
  | "log-name-format" => put { c with format := ← nonempty v "log-name-format must be nonempty" }
  | "sunday-start" => put { c with sundayStart := ← readBool v }
  | "first-line-section" => put { c with firstLineSection := ← readBool v }
  | "password" => put { c with password := v }
  | "encrypt" => put { c with encrypt := ← readBool v }
  | "decrypt" => put { c with decrypt := ← readBool v }
  | "calendar-events.recent-events-window" =>
    let some n := (trim v).toNat? | throw "recent-events-window must be a nonnegative integer"
    put { c with recentEventsWindow := n }
  | _ =>
    match s.key.splitOn "." with
    | ["git", key] => put { c with git := ← readGit c.git key v }
    | ["calendar-events", group, idx, field] => addEventField d group idx field v
    | "view" :: view :: "theme" :: path =>
      checkTheme view path v
      put { c with theme := (s.key, v) :: c.theme }
    | _ => throw "unknown configuration option"

private def assemble (iniText : String) (overrides : Settings) : Except String Config := do
  let source := if iniText.startsWith "\uFEFF" then (iniText.drop 1).toString else iniText
  let ini ← readIni (source.splitOn "\n") 1 "" []
  let rows := merged ini overrides
  let d ← rows.foldlM (init := ({} : Draft)) fun acc s =>
    match applySetting acc s with
    | .error msg => throw (located s.line msg)
    | .ok next => pure next
  let events ← d.groups.mapM finishEvent
  let git ← finishGit d.cfg.git d.cfg.dir
  return { d.cfg with events, git, theme := d.cfg.theme.reverse }

private def checkModes (c : Config) : Except String Config :=
  if c.encrypt && c.decrypt then .error "--encrypt and --decrypt are mutually exclusive"
  else if (c.encrypt || c.decrypt) && c.password.isEmpty then
    .error "encrypt/decrypt requires a nonempty password"
  else .ok c

/-- INI supplies defaults for explicit overrides. Repeated INI assignments use
    their last value. Cross-option requirements apply only to the merged config.
    Paths are returned unexpanded; no files are opened. -/
def configure (iniText : String) (overrides : List (String × String)) : Except String Config :=
  match assemble iniText overrides with
  | .error msg => .error msg
  | .ok cfg => checkModes cfg

/-- Even when switches and credentials come from different layers, any
    successful parse has at most one operation, and that operation has a password. -/
theorem configure_modes {iniText : String} {overrides : List (String × String)} {c : Config}
    (ok : configure iniText overrides = .ok c) :
    (c.encrypt && c.decrypt) = false ∧ ((c.encrypt || c.decrypt) = true → c.password.isEmpty = false) := by
  unfold configure at ok
  cases a : assemble iniText overrides with
  | error msg => rw [a] at ok; contradiction
  | ok candidate =>
    rw [a] at ok
    change checkModes candidate = .ok c at ok
    cases both : candidate.encrypt && candidate.decrypt <;>
      cases op : candidate.encrypt || candidate.decrypt <;>
      cases empty : candidate.password.isEmpty <;>
      simp [checkModes, both, op, empty] at ok <;>
      subst c <;> simp [both, op, empty]

theorem parseArgs_empty : parseArgs [] = .ok (false, none, []) := rfl

end CapsLog.Options

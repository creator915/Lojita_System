import Caps.Types
namespace Caps.Cli
open Caps.Types

private def defaultConfig (home : String) : String :=
  joinPath home ".caps-log/config.ini"

-- The description column begins at column 25; wrapped words retain the
-- preceding separator on the old line, as in the printed options table.
private def helpLines : Nat → List Char → List String
  | 0, cs => [String.ofList cs]
  | n + 1, cs =>
    if (cs.drop 55).isEmpty then [String.ofList cs] else
    let first := cs.take 55
    let atSpace := first.reverse.dropWhile (· != ' ')
    let cut := if atSpace.isEmpty then first else atSpace.reverse
    String.ofList cut :: helpLines n (cs.drop cut.length)

def help (home : String) : String :=
  let desc := "override the default config file path (" ++ defaultConfig home ++ ")"
  "Captain's Log (caps-log)! A CLI journalig tool.\nVersion: commit-e3efeaa30714750f300e0d885d80a6c0fc3ff0b2\nAllowed options:\n  -h [ --help ]         show this message\n  -c [ --config ] arg   " ++
    String.intercalate "\n                        " (helpLines desc.length desc.toList) ++
    "\n  --log-dir-path arg    path where log files are stored\n  --log-name-format arg format in which log entry markdown files are saved\n  --sunday-start        have the calendar display sunday as first day of the \n                        week\n  --first-line-section  override the default behaviour of ignoring sections \n                        (lines starting with `#`) in the first line of a log \n                        entry file\n  --password arg        password for encrypted log repositories or to be used \n                        with --encrypt/--decrypt\n  --encrypt             apply encryption to all logs in log dir path (needs \n                        --password)\n  --decrypt             apply decryption to all logs in log dir path (needs \n                        --password)\n"

private def names : List String :=
  ["help", "config", "log-dir-path", "log-name-format", "sunday-start",
   "first-line-section", "password", "encrypt", "decrypt"]

private def takesValue (k : String) : Bool :=
  ["config", "log-dir-path", "log-name-format", "password"].contains k

-- The delimiter is optional; keep all following delimiters in the value.
private def splitFirst (s : String) (sep : Char) : String × Option String :=
  let cs := s.toList
  let stop := fun c => c != sep
  (String.ofList (cs.takeWhile stop),
    match cs.dropWhile stop with
    | [] => none
    | _ :: rest => some (String.ofList rest))

private def unknown (token : String) : String :=
  "unrecognised option '" ++ token ++ "'"

private def quotedName (k : String) : String := "'--" ++ k ++ "'"

private def resolveName (k token : String) : Except String String :=
  if k == "-h" then .ok "help"
  else if k == "-c" then .ok "config"
  else match names.filter (fun s => s.startsWith k) with
    | [] => .error (unknown token)
    | [one] => .ok one
    | many => .error ("option '" ++ token ++ "' is ambiguous and matches " ++
                        String.intercalate ", and " (many.map quotedName))

private def emptyAdjacent (spelling : String) : String :=
  let ctx := if spelling.isEmpty then "" else " '" ++ spelling ++ "'"
  "the argument for option" ++ ctx ++ " should follow immediately after the equal sign"

private def showLongSpelling (s : String) : String :=
  if s.isEmpty then "" else
    let base := String.ofList (s.toList.dropWhile (fun c => c == '-' || c == '/'))
    "--" ++ (if base.isEmpty then s else base)

-- Return the reversed accumulator and, if present, the name of an option
-- which still needs to consume a separate argv element.
private abbrev Pending := Pairs × Option String

private def shortOptions (original : String) : List Char → Pairs → Except String Pending
  | [], acc => .ok (acc, none)
  | 'h' :: tail, acc => shortOptions original tail (("help", "true") :: acc)
  | 'c' :: [], acc => .ok (acc, some "config")
  | 'c' :: rest, acc => .ok (("config", String.ofList rest) :: acc, none)
  | _ :: _, _ => .error (unknown original)

private def parseToken (token : String) (acc : Pairs) : Except String Pending := do
  match token.toList with
  | '-' :: '-' :: cs =>
    let (k, attached) := splitFirst (String.ofList cs) '='
    if attached == some "" then throw (emptyAdjacent (showLongSpelling k))
    if k.isEmpty then return (acc, none)
    let name ← resolveName k token
    if takesValue name then
      match attached with
      | some v => return ((name, v) :: acc, none)
      | none => return (acc, some name)
    else
      if attached.isSome then throw ("option " ++ quotedName name ++ " does not take any arguments")
      return ((name, "true") :: acc, none)
  | '-' :: cs => shortOptions token cs acc
  | _ => return (acc, none)

private def missingArg (k : String) : String :=
  "the required argument for option " ++ quotedName k ++ " is missing"

private def scan : List String → Pairs → Except String Pairs
  | [], acc => .ok acc.reverse
  | token :: rest, acc => do
    if token == "--" then return acc.reverse
    let (acc', pending) ← parseToken token acc
    match pending with
    | none => scan rest acc'
    | some k =>
      match rest with
      | [] => throw (missingArg k)
      | v :: tail =>
        if v == "-h" || v == "-c" then throw (missingArg k)
        if v.startsWith "--" && (splitFirst v '=').2 == some "" then
          throw (emptyAdjacent ("--" ++ k))
        scan tail ((k, v) :: acc')

private def checkUnique : Pairs → List String → Except String Unit
  | [], _ => .ok ()
  | (k, _) :: xs, seen =>
    if seen.contains k then .error ("option " ++ quotedName k ++ " cannot be specified more than once")
    else checkUnique xs (k :: seen)

/-- Parse argv (without argv[0]). Keys are canonical long names without
    dashes, in input order. Presence-only flags carry the string "true". -/
def cli (home : String) (args : List String) : Except String (Bool × String × Pairs) := do
  let opts ← scan args []
  checkUnique opts []
  return ((lookup opts "help").isSome, (lookup opts "config").getD (defaultConfig home), opts)

-- Keep the root slots separate from the flattened list: e.g. a literal
-- dotted key does not collide with a key in a section for parsing purposes.
private structure IniReader where
  entriesRev : Pairs := []
  rootSlots : Pairs := []
  sectionName : Option String := none
  sectionKeys : List String := []

private def iniSpace (c : Char) : Bool :=
  c == ' ' || (9 ≤ c.toNat && c.toNat ≤ 13)

private def iniTrim (s : String) : String :=
  let cs := s.toList.dropWhile iniSpace
  String.ofList ((cs.reverse.dropWhile iniSpace).reverse)

private def iniProblem (lineNo : Nat) (msg : String) : String :=
  "Failed to parse configuration file: <unspecified file>(" ++ toString lineNo ++ "): " ++ msg

private def iniLine (st : IniReader) (lineNo : Nat) (raw : String) : Except String IniReader := do
  let s := iniTrim raw
  if s.isEmpty || s.startsWith ";" || s.startsWith "#" then return st
  if s.startsWith "[" then
    let (before, after) := splitFirst (String.ofList (s.toList.drop 1)) ']'
    if after.isNone then throw (iniProblem lineNo "unmatched '['")
    let sec := iniTrim before
    if (lookup st.rootSlots sec).isSome then throw (iniProblem lineNo "duplicate section name")
    return { st with sectionName := some sec, sectionKeys := [] }
  let (before, after) := splitFirst s '='
  let some right := after | throw (iniProblem lineNo "'=' character not found in line")
  let key := iniTrim before
  if key.isEmpty then throw (iniProblem lineNo "key expected")
  let val := iniTrim right
  match st.sectionName with
  | none =>
    if (lookup st.rootSlots key).isSome then throw (iniProblem lineNo "duplicate key name")
    return { st with entriesRev := (key, val) :: st.entriesRev, rootSlots := (key, val) :: st.rootSlots }
  | some sec =>
    if st.sectionKeys.contains key then throw (iniProblem lineNo "duplicate key name")
    -- Empty sections are dropped by the reader, so reserve the root slot
    -- only as we insert its first child.
    let slots := if st.sectionKeys.isEmpty then (sec, "") :: st.rootSlots else st.rootSlots
    return { st with entriesRev := (sec ++ "." ++ key, val) :: st.entriesRev,
                     rootSlots := slots, sectionKeys := key :: st.sectionKeys }

private def readIni : List String → Nat → IniReader → Except String IniReader
  | [], _, st => .ok st
  | raw :: tail, n, st => do
    let st' ← iniLine st n raw
    readIni tail (n + 1) st'

private def configBool (s : String) : Bool :=
  -- The reader accepts lowercase "true" or an integer representation of 1.
  -- Invalid spellings use the default false; there is no inline-comment pass.
  let cs := s.toList
  let digits := match cs with | '+' :: xs => xs | _ => cs
  s == "true" || digits.dropWhile (· == '0') == ['1']

private def expandDir (home s : String) : Except String String :=
  match s.toList with
  | ['~'] => .error "basic_string::substr: __pos (which is 2) > this->size() (which is 1)"
  | '~' :: _ :: cs =>
    let tail := String.ofList cs
    .ok (if tail.startsWith "/" then tail else joinPath home tail)
  | _ => .ok s

/-- Read the config contents first, then apply command-line overrides. The
    returned INI pairs retain their file order and original trimmed values.
    Filesystem checks and validation of a requested action happen elsewhere. -/
def configure (home configPath : String) (cliPairs : Pairs) (iniText : String) :
    Except String Options := do
  let st ← readIni (iniText.splitOn "\n") 1 {}
  let root := lookup st.rootSlots
  let opt := lookup cliPairs
  let fromIni ← expandDir home ((root "log-dir-path").getD "~/.caps-log/day")
  let dir ← match opt "log-dir-path" with
    | some d => expandDir home d
    | none => pure fromIni
  let flag := fun k => (opt k).isSome || configBool ((root k).getD "")
  return {
    home := home, config := configPath, dir := dir,
    fmt := (opt "log-name-format").getD ((root "log-filename-format").getD "d%Y_%m_%d.md"),
    sunday := flag "sunday-start", firstSection := flag "first-line-section",
    password := (opt "password").getD ((root "password").getD ""),
    encrypt := (opt "encrypt").isSome, decrypt := (opt "decrypt").isSome,
    ini := st.entriesRev.reverse
  }

end Caps.Cli

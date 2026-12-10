import Jot.Types
import Jot.Manual
namespace Jot.Cli

open Jot.Types

def help (prog name : String) : Reply :=
  { out := (Jot.Manual.helpText name).replace "executable" prog }

private structure Command where
  name : String
  abbrevName : String
  params : List String
  required : Nat
  choices : List String  -- possible values of the first positional, if restricted

private def noteKinds := ["note", "nt", "folder", "fd"]
private def allKinds := ["vault", "vl"] ++ noteKinds

private def commands : List Command := [
  ⟨"vault",  "vl", ["<vault name>", "<vault location>"], 0, []⟩,
  ⟨"note",   "nt", ["<note name>"], 1, []⟩,
  ⟨"folder", "fd", ["<folder name>"], 1, []⟩,
  ⟨"enter",  "en", ["<vault name>"], 1, []⟩,
  ⟨"open",   "op", ["<note name>"], 1, []⟩,
  ⟨"opdir",  "od", [], 0, []⟩,
  ⟨"chdir",  "cd", ["<folder path>"], 1, []⟩,
  ⟨"list",   "ls", ["<item type>"], 0, noteKinds⟩,
  ⟨"remove", "rm", ["<item type>", "<name>"], 2, allKinds⟩,
  ⟨"rename", "rn", ["<item type>", "<name>", "<new name>"], 3, allKinds⟩,
  ⟨"move",   "mv", ["<item type>", "<name>", "<new location>"], 3, allKinds⟩,
  ⟨"vmove",  "vm", ["<item type>", "<name>", "<vault name>"], 3, noteKinds⟩,
  ⟨"config", "cf", ["<config type>", "<config value>"], 0, ["editor", "conflict"]⟩
]

private def command? (word : String) : Option Command :=
  commands.find? fun c => word == c.name || word == c.abbrevName

private def commandNames := commands.flatMap (fun c => [c.name, c.abbrevName]) ++ ["help"]

-- Greedily pair equal characters within the Jaro window, consuming each right
-- index at most once. Strings are compared by Unicode scalar, not UTF-8 byte.
private def matching (a b : List Char) (radius : Nat) : Nat × Nat :=
  let right := b.zipIdx
  let acc := a.zipIdx.foldl (init := ((right, 0, 0, 0) : List (Char × Nat) × Nat × Nat × Nat)) fun (free, last, m, t) (x, i) =>
    match free.find? (fun (y,j) => x == y && j ≤ i + radius && i ≤ j + radius) with
    | none => (free, last, m, t)
    | some (_, j) => (free.filter (fun p => p.2 != j), j, m+1, t + (if j < last then 1 else 0))
  (acc.2.2.1, acc.2.2.2)

private def asFloat (n : Nat) : Float := n.toUInt64.toFloat

private def similarity (a b : List Char) : Float :=
  let na := a.length
  let nb := b.length
  if na == 0 && nb == 0 then 1 else
    let (m, t) := matching a b (max na nb / 2 - 1)
    if m == 0 then 0 else
      let score := (asFloat m / asFloat na + asFloat m / asFloat nb + asFloat (m-t) / asFloat m) * (1 / 3)
      if score ≤ 0.7 then score else
        let p := (((a.take 4).zip b).takeWhile (fun (x,y) => x == y)).length
        score + 0.1 * asFloat p * (1 - score)

private def suggestions (word : String) (choices : List String) : List String :=
  let a := word.toList
  let hits := choices.filterMap fun cand =>
    let s := similarity a cand.toList
    if s > 0.8 then some (s, cand) else none
  (hits.mergeSort (fun (a, _) (b, _) => a ≤ b)).map Prod.snd

-- Use the manual's usage body, preserving both fixed "jt" examples and
-- program-dependent usage. The root poster has no diagnostic usage block.
private def usage (prog name : String) : String :=
  if name == "" then prog ++ " <SUBCOMMAND>" else
    let block := ((Jot.Manual.helpText name).splitOn "\n\nUSAGE:\n    ").getD 1 ""
    ((block.splitOn "\n\n").head?.getD "").replace "executable" prog

private def diagnostic (body : String) : Reply :=
  { code := 2, err := "error: " ++ body ++ "\n\nFor more information try --help\n" }

private def withUsage (prog name body : String) : Reply :=
  diagnostic (body ++ "\n\nUSAGE:\n    " ++ usage prog name)

private def missingCommand (prog : String) : Reply :=
  { code := 2, err := (help prog "").out }

private def quoted (s : String) := "'" ++ s ++ "'"

private def alternatives (ss : List String) : String :=
  String.intercalate " or " (ss.map quoted)

private def badCommand (prog word : String) (nearby : List String) : Reply :=
  withUsage prog "" ("The subcommand " ++ quoted word ++ " wasn't recognized\n\n\tDid you mean " ++
    alternatives nearby ++ "?\n\nIf you believe you received this message in error, try re-running with " ++
    quoted (prog ++ " -- " ++ word))

private def badHelpPath (prog name word : String) : Reply :=
  withUsage prog name ("The subcommand " ++ quoted word ++ " wasn't recognized")

private def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48+n) else Char.ofNat (87+n)

private def debugValue (word : String) : String :=
  String.join (word.toList.map fun c =>
    match c with
    | '"' => "\\\"" | '\\' => "\\\\" | '\n' => "\\n" | '\r' => "\\r" | '\t' => "\\t"
    | _ =>
      let n := c.toNat
      if n < 32 || (n ≥ 127 && n ≤ 160) then
        "\\u{" ++ String.ofList (if n < 16 then [hexDigit n] else [hexDigit (n/16),hexDigit (n%16)]) ++ "}"
      else String.singleton c)

private def badValue (c : Command) (word : String) : Reply :=
  let hint := match (suggestions word c.choices).getLast? with
    | some s => "\n\n\tDid you mean \"" ++ s ++ "\"?"
    | none => ""
  diagnostic ("\"" ++ debugValue word ++ "\" isn't a valid value for " ++ quoted (c.params.head?.getD "") ++
    "\n\t[possible values: " ++ String.intercalate ", " c.choices ++ "]" ++ hint)

private def unexpected (prog name word : String) (similar : Option String := none)
    (subAfterDash : Bool := false) : Reply :=
  let suggestion := match similar with
    | some s => "\n\n\tDid you mean " ++ quoted s ++ "?"
    | none => ""
  let hint :=
    if subAfterDash then
      "\n\n\tIf you tried to supply `" ++ word ++ "` as a subcommand, remove the '--' before it."
    else if word.startsWith "-" then
      "\n\n\tIf you tried to supply `" ++ word ++ "` as a value rather than a flag, use `-- " ++ word ++ "`"
    else ""
  withUsage prog name ("Found argument " ++ quoted word ++
    " which wasn't expected, or isn't valid in this context" ++ suggestion ++ hint)

private inductive Token where
  | separator
  | longOpt (flag : String) (value : Option String)
  | cluster (first : Char) (rest : List Char)
  | positional (word : String)

private def classify (s : String) : Token :=
  if s == "--" then .separator
  else if s.startsWith "--" then
    match s.splitOn "=" with
    | flag :: x :: xs => .longOpt flag (some (String.intercalate "=" (x :: xs)))
    | _ => .longOpt s none
  else if s.startsWith "-" then
    match s.toList with
    | _ :: c :: cs => .cluster c cs
    | _ => .positional s
  else .positional s

private def longOption (prog name flag : String) (value : Option String) (seen : Nat := 0) : Reply :=
  if flag == "--help" then
    match value with
    | none => help prog name
    | some v => diagnostic ("The value " ++ quoted v ++
        " was provided to '--help' but it wasn't expecting any more values\n\n" ++ usage prog name)
  else
    let close := (suggestions (String.ofList (flag.toList.drop 2)) ["help"]).head?
    let r := unexpected prog name flag (close.map ("--" ++ ·))
    let defaultUsage := usage prog name
    if ["vault", "folder", "note", "config"].contains name then r
    else if close.isSome || (name == "list" && seen > 0) then
      let ps := match command? name with
        | none => []
        | some c => c.params.take (max seen c.required)
      let expanded := String.intercalate " "
        ([prog] ++ (if name.isEmpty then [] else [name]) ++ (if close.isSome then ["--help"] else []) ++ ps)
      {r with err := r.err.replace ("USAGE:\n    " ++ defaultUsage ++ "\n\n") ("USAGE:\n    " ++ expanded ++ "\n\n")}
    else r

private def shortOptions (prog name : String) : List Char → Nat → Except Reply Nat
  | [], count => .ok count
  | 'h' :: _, _ => .error (help prog name)
  | c :: cs, count =>
    if c == 'l' && name == "vault" then shortOptions prog name cs (count + 1)
    else .error (unexpected prog name (String.ofList ['-', c]))

private def finish (prog : String) (c : Command) (revArgs : List String) (locCount : Nat) :
    Except Reply Cmd :=
  let args := revArgs.reverse
  let required := if c.name == "vault" && !args.isEmpty then 2 else c.required
  let missing := (c.params.take required).drop args.length
  if !missing.isEmpty then
    .error (withUsage prog c.name ("The following required arguments were not provided:\n    " ++
      String.intercalate "\n    " missing))
  else if locCount > 1 then
    .error (withUsage prog c.name "The argument '-l' was provided more than once, but cannot be used multiple times")
  else .ok { name := c.name, args := args, locations := locCount != 0 }

private def pendingError (c : Command) : List String → Option Reply
  | [""] => if c.name == "chdir" then some (diagnostic "The argument '<folder path>' requires a value but none was supplied")
              else if !c.choices.isEmpty then some (badValue c "") else none
  | ["", _, _] => if c.name == "move" then some (diagnostic "The argument '<new location>' requires a value but none was supplied") else none
  | [word] => if c.choices.isEmpty || c.choices.contains word then none else some (badValue c word)
  | ["", _] => if c.name == "vault" then some (diagnostic "The argument '<vault location>' requires a value but none was supplied") else none
  | _ => none

-- Scan in argv order: help is an early reply, not a pre-pass that masks an
-- invalid token to its left. Only end-of-input checks required positionals.
private def scan (prog : String) (c : Command) :
    List String → List String → Nat → Bool → Except Reply Cmd
  | [], revArgs, locCount, _ =>
    match pendingError c revArgs with
    | some e => .error e
    | none => finish prog c revArgs locCount
  | a :: rest, revArgs, locCount, literal =>
    match (if literal then .positional a else classify a : Token) with
    | .separator => scan prog c rest revArgs locCount true
    | .longOpt flag v =>
      let r := longOption prog c.name flag v revArgs.length
      .error (if flag == "--help" && v.isNone then (pendingError c revArgs).getD r else r)
    | .cluster fst cs =>
      if (fst == 'h' || (fst == 'l' && c.name == "vault")) && (pendingError c revArgs).isSome then
        .error ((pendingError c revArgs).getD {})
      else
        match shortOptions prog c.name (fst :: cs) locCount with
        | .error r => .error r
        | .ok n => scan prog c rest revArgs n literal
    | .positional word =>
      if revArgs.length ≥ c.params.length then .error (unexpected prog c.name word)
      else
        match pendingError c revArgs with
        | some e => .error e
        | none => scan prog c rest (word :: revArgs) locCount literal

private def helpPath (prog : String) : List String → Reply
  | [] => help prog ""
  | word :: rest =>
    let target := if word == "help" then some "help" else (command? word).map Command.name
    match target with
    | none => badHelpPath prog "" word
    | some name => match rest with
      | [] => help prog name
      | bad :: _ => badHelpPath prog name bad

def parse (prog : String) (args : List String) : Except Reply Cmd :=
  match args with
  | [] => .error (missingCommand prog)
  | a :: rest =>
    match classify a with
    | .separator =>
      match rest with
      | [] => .error (missingCommand prog)
      | w :: _ =>
        if commandNames.contains w then .error (unexpected prog "" w none true)
        else
          let nearby := suggestions w commandNames
          .error (if nearby.isEmpty then unexpected prog "" w else badCommand prog w nearby)
    | .longOpt flag v => .error (longOption prog "" flag v)
    | .cluster fst _ =>
      if fst == 'h' then .error (help prog "")
      else .error (unexpected prog "" (String.ofList ['-', fst]))
    | .positional word =>
      if word == "help" then .error (helpPath prog rest) else
      match command? word with
      | some c => scan prog c rest [] 0 false
      | none =>
        let nearby := suggestions word commandNames
        .error (if nearby.isEmpty then unexpected prog "" word else badCommand prog word nearby)

end Jot.Cli

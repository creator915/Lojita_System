import Pier.Types
import Pier.Help
namespace Pier.Args
open Pier.Types

-- The command matcher compares Jaro-Winkler scores, including the
-- abbreviated names. Fixed point units here are millionths.
def score (word target : String) : Nat := Id.run do
  let m := word.length
  let n := target.length
  let d := max m n / 2 - 1
  let ys := target.toList.zipIdx
  let mut used : List Nat := []
  let mut matched : List Char := []
  for (c,i) in word.toList.zipIdx do
    if let some (_,j) := ys.find? fun (e,j) =>
        c == e && i ≤ j + d && j ≤ i + d && !used.contains j then
      used := j :: used
      matched := c :: matched
  let k := used.length
  if k == 0 then return 0
  let dst := (ys.filter (fun p => used.contains p.2)).map Prod.fst
  let t := ((matched.reverse.zip dst).filter (fun p => p.1 != p.2)).length / 2
  let common := (((word.toList.take 4).zip target.toList).takeWhile (fun p => p.1 == p.2)).length
  let jaro := (k*1000000/m + k*1000000/n + (k-t)*1000000/k)/3
  return jaro + common * (1000000 - jaro) / 10

def suggest (word : String) (choices : List String) : Option String :=
  (choices.foldl (fun (best : Nat × Option String) name =>
    let s := score word name
    if s > best.1 then (s, some name) else best) (800000, none)).2

def switches (cmd : String) : List (Char × String) :=
  [('h',"help"), ('V',"version")] ++ match cmd with
  | "" => [('c',"config-file"), ('v',"verbose")]
  | "list" => [('l',"cmd_full"), ('q',"list_aliases"), ('t',"tag"), ('c',"cmd_width")]
  | "add" => [('a',"alias"), ('d',"description"), ('t',"tag"), ('f',"force")]
  | "move" => [('f',"force")]
  | _ => []

def spec (name : String) : String :=
  "--" ++ name ++ match name with
  | "tag" => " <tags>..."
  | "alias" => " <alias>"
  | "description" => " <description>"
  | "cmd_width" => " <cmd-width>"
  | "config-file" => " <path>"
  | _ => ""

def wantsArg (s : String) : Bool := (spec s).contains " "

def required : String → List String
  | "list" | "config-init" => []
  | "add" => ["--alias <alias>"]
  | "copy" | "move" => ["<from-alias>", "<to-alias>"]
  | _ => ["<alias>"]

structure Scan where
  cmd : String := ""
  term : String := ""
  seen : List String := []
  vals : List (String × String) := []
  pos : List String := []
  waiting : String := ""
  trailing : Bool := false
  deriving Inhabited, Repr

def usage (s : Scan) : String :=
  let fields := ((s.seen.eraseDups.filter (· != "alias")).map spec).mergeSort
  if fields.isEmpty then Help.usage s.cmd
  else "    executable" ++ (if s.cmd.isEmpty then "" else " " ++ s.cmd) ++ " " ++
    String.intercalate " " (required s.cmd ++ fields)

def Scan.color (s : Scan) (colorCode msg : String) : String :=
  if s.term.isEmpty then msg else "\x1b[" ++ colorCode ++ "m" ++ msg ++ "\x1b[0m"

def syntaxFail (s : Scan) (msg : String) : Report :=
  {err := s.color "1;31" "error:" ++ " " ++ msg ++ "\n", code := 1}

def problem (s : Scan) (msg u : String) : Report :=
  let title := if u.startsWith "\t" then s.color "33" "USAGE:" else "USAGE:"
  syntaxFail s (msg ++ "\n\n" ++ title ++ "\n" ++ u ++ "\n\nFor more information try " ++ s.color "32" "--help")

def unexpected (s : Scan) (arg : String) (guess : Option String := none) : Report :=
  let msg := "Found argument '" ++ s.color "33" arg ++ "' which wasn't expected, or isn't valid in this context"
  match guess with
  | none => problem s msg (usage s)
  | some g =>
    problem s (msg ++ "\n\tDid you mean \x1b[32m--\x1b[0m\x1b[32m" ++ g ++ "\x1b[0m?")
      (usage { s with seen := g :: s.seen })

def helpSub (s : Scan) (args : List String) (env : String) : Report :=
  let cmd := (args.head?.bind Help.canonical).getD ""
  let bad := if cmd.isEmpty then args.head? else args[1]?
  match bad with
  | some a => problem s ("The subcommand '" ++ s.color "33" a ++ "' wasn't recognized") "\texecutable help <subcommands>..."
  | none => { out := Help.render cmd false env }

def consume (s : Scan) (name : String) (val : Option String)
    (byEq long : Bool) (env : String) : Except Report Scan := do
  if name == "help" then throw { out := Help.render s.cmd long env }
  if name == "version" then throw { out := Help.version s.cmd }
  let s := {s with seen := name :: s.seen, waiting := ""}
  if !wantsArg name then return s
  let wait := if val.isNone || (name == "tag" && !byEq) then name else ""
  let vals := match val with
    | some x => (name,x)::s.vals
    | none => s.vals
  return { s with waiting := wait, vals }

def parseFlags (s : Scan) (arg env : String) : Except Report Scan := do
  let opts := switches s.cmd
  if arg.startsWith "--" then
    let parts := ((arg.drop 2).toString.splitOn "=")
    let key := parts.headD ""
    let val := if parts.length > 1 then some (String.intercalate "=" parts.tail) else none
    let keys := opts.map Prod.snd
    if !keys.contains key then throw (unexpected s ("--" ++ key) (suggest key keys))
    return ← consume s key val val.isSome true env
  let rest := arg.toList.tail
  let mut st := s
  for (c,i) in rest.zipIdx do
    let some name := opts.lookup c | throw (unexpected st ("-" ++ String.singleton c))
    if wantsArg name then
      let tail := rest.drop (i+1)
      let eq := tail.head? == some '='
      let val := if tail.isEmpty then none else some (String.ofList (if eq then tail.tail else tail))
      return ← consume st name val eq false env
    st ← consume st name none false false env
  return st

def positional (s : Scan) (arg : String) : Except Report Scan := do
  if s.cmd == "" then
    let names := (Help.commands ++ Help.aliases).map Prod.fst
    if let some near := suggest arg names then
      throw (problem s ("The subcommand '" ++ s.color "33" arg ++ "' wasn't recognized\n\tDid you mean '" ++
        s.color "32" near ++ "'?\n\nIf you believe you received this message in error, try re-running with 'executable " ++ s.color "32" "--" ++ " " ++
        arg ++ "'") (usage s))
  else if s.cmd != "run" && s.pos.length >= (required s.cmd).length then
    throw (unexpected s arg)
  return {s with pos := arg :: s.pos, trailing := s.trailing || (s.cmd == "" && !s.pos.isEmpty)}

def parseWidth (s : Scan) (v : String) : Except Report Nat := do
  let base := "Invalid value for '" ++ s.color "33" "--cmd_width <cmd-width>" ++ "': "
  if v.isEmpty then throw (syntaxFail s (base ++ "cannot parse integer from empty string"))
  let digits := if v.startsWith "+" then (v.drop 1).toString else v
  let some n := digits.toNat? | throw (syntaxFail s (base ++ "invalid digit found in string"))
  if n > 18446744073709551615 then throw (syntaxFail s (base ++ "number too large to fit in target type"))
  return n

def validate (s : Scan) (isSub : Bool) : Except Report Unit := do
  let missing := if isSub then [] else if s.cmd == "add" then
    (if s.seen.contains "alias" then [] else required s.cmd)
    else (required s.cmd).drop s.pos.length
  if !missing.isEmpty then
    throw (problem s ("The following required arguments were not provided:\n    " ++
      String.intercalate "\n    " (missing.map (s.color "1;31"))) (usage s))
  for key in s.seen.reverse.eraseDups do
    let msg := "The argument '" ++ s.color "33" (spec key) ++ "' "
    if key == "cmd_width" then
      for (k,v) in s.vals.reverse do
        if k == key then
          let _ ← parseWidth s v
    if key != "tag" then
      if (s.seen.filter (· == key)).length > 1 then
        throw (problem s (msg ++ "was provided more than once, but cannot be used multiple times") (usage s))
      if wantsArg key && (s.vals.lookup key).isNone then
        throw (problem s (msg ++ "requires a value but none was supplied") (usage s))

def action (s : Scan) : Except Report Action := do
  let args := s.pos.reverse
  let src := args.headD ""
  let dest := args[1]?.getD ""
  let force := s.seen.contains "force"
  let tags := (s.vals.reverse.filter (fun p => p.1 == "tag")).map Prod.snd
  match s.cmd with
  | "config-init" => return .init
  | "list" =>
    let width ← (s.vals.lookup "cmd_width").mapM (parseWidth s)
    return .list { full := s.seen.contains "cmd_full", quiet := s.seen.contains "list_aliases", width, tags, filterTags := s.seen.contains "tag", term := s.term }
  | "add" =>
    return .add ((s.vals.lookup "alias").getD "") args.head? (s.vals.lookup "description")
      (if s.seen.contains "tag" then some tags else none) force
  | "show" => return .showScript src
  | "edit" => return .edit src
  | "remove" => return .remove src
  | "copy" => return .copy src dest
  | "move" => return .move src dest force
  | _ => return .run src args.tail

def parse (args : List String) (configPath : Option String) (term : String) : Except Report Options := do
  let env := configPath.getD ""
  let mut root : Scan := {}
  let mut s : Scan := {term}
  for (arg,i) in args.zipIdx do
    if s.trailing then
      s ← positional s arg
    else if arg == "--" then
      s := {s with trailing := true, waiting := ""}
    else if arg.startsWith "-" && arg != "-" then
      s ← parseFlags s arg env
    else if !s.waiting.isEmpty then
      s := { s with vals := (s.waiting,arg) :: s.vals, waiting := if s.waiting == "tag" then "tag" else "" }
    else if s.cmd.isEmpty && (Help.canonical arg).isSome then
      let cmd := (Help.canonical arg).getD ""
      if cmd == "help" then throw (helpSub s (args.drop (i+1)) env)
      root := s
      s := { cmd, term }
    else
      s ← positional s arg
  let sub := !s.cmd.isEmpty
  if sub then validate s false else root := s
  if let some path := configPath then
    if (root.vals.lookup "config-file").isNone then
      let seen := if root.seen.contains "config-file" then root.seen else "config-file"::root.seen
      root := {root with seen, vals := ("config-file",path) :: root.vals}
  validate root sub
  return { file := root.vals.lookup "config-file", verbose := root.seen.contains "verbose",
           action := ← action s }

end Pier.Args

import Eth.Request
import Eth.Help
namespace Eth.Cli

open Eth.Request Eth.Help

private def stdout (s : String) : Cmd := .emit 0 s ""

private def failure (msg usage : String) : Cmd :=
  .emit 1 "" ("error: " ++ msg ++ "\n\nUSAGE:\n" ++ usage ++ "\n\nFor more information try --help\n")

private def failAt (p : Page) (used : List String) (msg : String) : Cmd :=
  failure msg ("    " ++ p.usage used)

-- The command line only has a few possible words at each level. Match characters
-- inside a half-word window, taking each character of the candidate at most once.
private def align (target : List (Nat × Char)) (radius : Nat) :
    List Char → Nat → List Nat → List Char → List Nat × List Char
  | [], _, used, revHits => (used, revHits.reverse)
  | x :: xs, i, used, revHits =>
    match target.find? (fun (j, y) =>
        x == y && j ≤ i + radius && i ≤ j + radius && !used.contains j) with
    | none => align target radius xs (i+1) used revHits
    | some (j, _) => align target radius xs (i+1) (j :: used) (x :: revHits)

private def similarity (a b : String) : Nat :=
  if a == b then 1000000 else
    let xs := a.toList
    let ys := b.toList
    let numbered := (List.range ys.length).zip ys
    let (used, hits) := align numbered (max xs.length ys.length / 2 - 1) xs 0 [] []
    let count := hits.length
    if count == 0 then 0 else
      let ordered := numbered.filterMap (fun (i, y) => if used.contains i then some y else none)
      let mismatches := ((hits.zip ordered).filter (fun (x,y) => x != y)).length
      let unit := 1000000
      let score := (unit * count / xs.length + unit * count / ys.length +
        unit * (count - mismatches/2) / count) / 3
      let common := (((xs.take 4).zip (ys.take 4)).takeWhile (fun (x,y) => x == y)).length
      if score > 700000 then score + common * (unit-score) / 10 else score

private def suggestion (s : String) (words : List String) : Option String :=
  (words.foldl (fun (acc : Nat × Option String) word =>
    let score := similarity s word
    if score > acc.1 then (score, some word) else acc) (800000, none)).2

private def unexpectedMsg (arg : String) : String :=
  "Found argument '" ++ arg ++ "' which wasn't expected, or isn't valid in this context"

private def badWord (p : Page) (used : List String) (arg : String) : Cmd :=
  if p.isGroup then
    match suggestion arg (p.children.map Prod.fst ++ ["help"]) with
    | some other => failAt p used ("The subcommand '" ++ arg ++ "' wasn't recognized\n\tDid you mean '" ++
        other ++ "'?\n\nIf you believe you received this message in error, try re-running with '" ++
        p.command ++ " -- " ++ arg ++ "'")
    | none => failAt p used (unexpectedMsg arg)
  else failAt p used (unexpectedMsg arg)

private def helpFailure (base : Page) (bad : String) : Cmd :=
  failure ("The subcommand '" ++ bad ++ "' wasn't recognized") ("\t" ++ base.command ++ " help <subcommands>...")

private def helpOfHelp (p : Page) : String :=
  p.command.replace " " "-" ++ "-help \nPrints this message or the help of the given subcommand(s)\n\nUSAGE:\n    " ++
    p.command ++ " help [subcommand]...\n\nARGS:\n    <subcommand>...    The subcommand whose help message to display\n"

private def lookupChild (p : Page) (name : String) : Option Page :=
  (p.children.find? (fun entry => entry.1 == name)).map Prod.snd

private def helpPath (base p : Page) : List String → Cmd
  | [] => stdout (Eth.Help.text p false)
  | name :: more =>
    match lookupChild p name with
    | some child => helpPath base child more
    | none =>
      if name == "help" && base == p && p.isGroup then
        match more with
        | [] => stdout (helpOfHelp p)
        | bad :: _ => helpFailure base bad
      else helpFailure base name

private structure Scan where
  positions : List String := [] -- reversed
  values : List String := []    -- reversed, one value-taking option per page
  used : List String := []      -- spellings for the contextual USAGE line
  lenients : Nat := 0
  pending : Nat := 0            -- remaining slots in the current occurrence
  positionalOnly : Bool := false
  deriving Inhabited

private def Scan.mark (s : Scan) (arg : String) : Scan :=
  if s.used.contains arg then s else { s with used := s.used ++ [arg] }

private def Scan.lenient (s : Scan) : Scan :=
  { s.mark "--lenient" with lenients := s.lenients + 1 }

private def Scan.value (s : Scan) (v : String) : Scan :=
  { s with values := v :: s.values, pending := s.pending - 1 }

private def slotCount : ValOpt → Nat | .pair => 2 | _ => 1

private def startOption (s : Scan) (k : ValOpt) (attached : List Char) : Scan :=
  let fresh := { s.mark k.display with pending := slotCount k - s.values.length % (slotCount k) }
  match attached with
  | [] => fresh
  | '=' :: rest => { fresh.value (String.ofList rest) with pending := 0 }
  | rest => fresh.value (String.ofList rest)

private def withPairs : List String → List (String × String)
  | ty :: v :: tail => (ty,v) :: withPairs tail
  | _ => []

private def missing (p : Page) (s : Scan) : Cmd :=
  let names := p.required.drop s.positions.length
  failAt p s.used ("The following required arguments were not provided:\n    " ++
    String.intercalate "\n    " names)

private def finish (p : Page) (s : Scan) : Cmd := Id.run do
  if p.isGroup then
    return .emit 1 "" (Eth.Help.text p false)
  if s.positions.length < p.required.length then return missing p s
  if let some k := p.opt then
    if s.used.contains k.display then
      if s.values.isEmpty then
        return failAt p s.used ("The argument '" ++ k.display ++ "' requires a value but none was supplied")
      if k == .pair && s.values.length % 2 == 1 then
        return failAt p s.used ("The argument '" ++ k.display ++ "' requires 2 values, but 1 was provided")
  if s.lenients > 1 then
    return failAt p s.used "The argument '--lenient' was provided more than once, but cannot be used multiple times"
  let vals := s.values.reverse
  let lenient := s.lenients != 0
  match p, s.positions.reverse with
  | .encParams, _ => return .encParams (withPairs vals) lenient
  | .encFun, [path, name] => return .encFunction path name vals lenient
  | .decParams, [dataStr] => return .decParams vals dataStr
  | .decFun, [path, name, dataStr] => return .decFunction path name dataStr
  | .decLog, [path, name, dataStr] => return .decLog path name vals dataStr
  | _, _ => return missing p s

private def unknownLong (p : Page) (s : Scan) (key : String) : Cmd :=
  let names := ["help", "version"] ++ (if p.hasLenient then ["lenient"] else [])
  let msg := unexpectedMsg ("--" ++ key)
  match suggestion key names with
  | some other =>
    let green := fun word => String.singleton (Char.ofNat 27) ++ "[32m" ++ word ++ String.singleton (Char.ofNat 27) ++ "[0m"
    failAt p (s.mark ("--" ++ other)).used (msg ++ "\n\tDid you mean " ++ green "--" ++ green other ++ "?")
  | none => failAt p s.used msg

private def shortFlags (p : Page) : List Char → Scan → Except Cmd Scan
  | [], s => .ok s
  | c :: more, s =>
    if c == 'h' then .error (stdout (Eth.Help.text p false))
    else if c == 'V' then .error (stdout (p.version ++ "\n"))
    else if c == 'l' && p.hasLenient then shortFlags p more s.lenient
    else
      match p.opt with
      | some k =>
        if c == k.key then .ok (startOption s k more)
        else .error (failAt p s.used (unexpectedMsg ("-" ++ String.singleton c)))
      | none => .error (failAt p s.used (unexpectedMsg ("-" ++ String.singleton c)))

private def longFlag (p : Page) (s : Scan) (cs : List Char) : Except Cmd Scan :=
  let key := String.ofList ((cs.dropWhile (· == '-')).takeWhile (fun c => c != '='))
  if key == "help" then .error (stdout (Eth.Help.text p true))
  else if key == "version" then .error (stdout (p.version ++ "\n"))
  else if key == "lenient" && p.hasLenient then .ok s.lenient
  else .error (unknownLong p s key)

private def isSwitch : List Char → Bool
  | '-' :: _ :: _ => true
  | _ => false

private def scan (p : Page) (s : Scan) : List String → Cmd
  | [] => finish p s
  | arg :: more =>
    let cs := arg.toList
    if s.pending > 0 && (p == .encParams || !isSwitch cs) then
      scan p (s.value arg) more
    else if s.positionalOnly then
      if s.positions.length < p.required.length then
        scan p { s with positions := arg :: s.positions } more
      else badWord p s.used arg
    else
      match cs with
      | ['-', '-'] => scan p { s with pending := 0, positionalOnly := true } more
      | '-' :: '-' :: key =>
        match longFlag p { s with pending := 0 } key with
        | .ok next => scan p next more
        | .error result => result
      | '-' :: flags@(_ :: _) =>
        match shortFlags p flags { s with pending := 0 } with
        | .ok next => scan p next more
        | .error result => result
      | _ =>
        if p.isGroup && arg == "help" then helpPath p p more
        else match lookupChild p arg with
        | some child => scan child {} more
        | none =>
          if s.positions.length < p.required.length then
            scan p { s with positions := arg :: s.positions } more
          else badWord p s.used arg

/-- Parse arguments after the executable name. Parsing stops at help, version,
or the first syntactic failure; successful requests retain their original strings. -/
def parse (args : List String) : Eth.Request.Cmd := scan .root {} args

end Eth.Cli

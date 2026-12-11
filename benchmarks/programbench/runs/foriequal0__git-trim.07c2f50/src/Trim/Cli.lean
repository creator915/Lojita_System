import Trim.Types
namespace Trim.Cli

open Trim.Types

def usage : String := "Usage: executable [OPTIONS]"

def groupUsage : String :=
  "Usage: executable <--bases <BASES>|--protected <PROTECTED>|--no-update|--update|--update-interval <UPDATE_INTERVAL>|--no-confirm|--confirm|--no-detach|--detach|--delete <DELETE>|--dry-run>"

def help (long : Bool) : String :=
  let intro := "Automatically trims your tracking branches whose upstream branches are merged or stray."
  let more := if long then
    "\n`git-trim` is a missing companion to the `git fetch --prune` and a proper, safer, faster alternative to your `<bash oneliner HERE>`."
    else ""
  let paragraph := "\n          \n          "
  let bases := "Comma separated multiple names of branches. All the other branches are compared with the upstream branches of those branches. [default: branches that tracks `git symbolic-ref refs/remotes/*/HEAD`] [config: trim.bases]"
  let basesMore := if long then paragraph ++
    "The default value is a branch that tracks `git symbolic-ref refs/remotes/*/HEAD`. They might not be reflected correctly when the HEAD branch of your remote repository is changed. You can see the changed HEAD branch name with `git remote show <remote>` and apply it to your local repository with `git remote set-head <remote> --auto`."
    else ""
  let delete := "Comma separated values of `<delete range>[:<remote name>]`. Delete range is one of the `merged, merged-local, merged-remote, stray, diverged, local, remote`. `:<remote name>` is only necessary to a `<delete range>` when the range is applied to remote branches. You can use `*` as `<remote name>` to delete a range of branches from all remotes. [default : `merged:origin`] [config: trim.delete]"
  let deleteMore := if long then paragraph ++
    "`merged` implies `merged-local,merged-remote`." ++ paragraph ++
    "`merged-local` will delete merged tracking local branches. `merged-remote:<remote>` will delete merged upstream branches from `<remote>`. `stray` will delete tracking local branches, which is not merged, but the upstream is gone. `diverged:<remote>` will delete merged tracking local branches, and their upstreams from `<remote>` even if the upstreams are not merged and diverged from local ones. `local` will delete non-tracking merged local branches. `remote:<remote>` will delete non-upstream merged remote tracking branches. Use with caution when you are using other than `merged`. It might lose changes, and even nuke repositories."
    else ""
  let hint := if long then "see a summary with '-h'" else "see more with '--help'"
  intro ++ more ++ "\n\n" ++ usage ++ "\n\nOptions:\n" ++
    String.intercalate (if long then "\n\n" else "\n") [
      "  -b, --bases <BASES>\n          " ++ bases ++ basesMore,
      "  -p, --protected <PROTECTED>\n          Comma separated multiple glob patterns (e.g. `release-*`, `feature/*`) of branches that should never be deleted. [config: trim.protected]",
      "      --no-update\n          Do not update remotes [config: trim.update]",
      "      --update-interval <UPDATE_INTERVAL>\n          Prevents too frequent updates. Seconds between updates in seconds. 0 to disable. [default: 5] [config: trim.updateInterval]",
      "      --no-confirm\n          Do not ask confirm [config: trim.confirm]",
      "      --no-detach\n          Do not detach when HEAD is about to be deleted [config: trim.detach]",
      "  -d, --delete <DELETE>\n          " ++ delete ++ deleteMore,
      "      --dry-run\n          Do not delete branches, show what branches will be deleted",
      "  -h, --help\n          Print help (" ++ hint ++ ")",
      "  -V, --version\n          Print version"
    ] ++ "\n"

def diagnostic (msg : String) : Result :=
  { code := 2, err := "error: " ++ msg ++ "\n\nFor more information, try '--help'.\n" }

def unexpected (arg : String) : Result :=
  diagnostic ("unexpected argument '" ++ arg ++ "' found\n\n" ++ usage)

def repeated (arg : String) : Result :=
  diagnostic ("the argument '" ++ arg ++ "' cannot be used multiple times\n\n" ++ usage)

-- The candidate names are short. Match each character to the first still
-- available position in its Jaro window, then compare both matched sequences.
-- Keep scores as fractions, including the effective 7/10 cutoff.
def jaro (input candidate : String) : Nat × Nat := Id.run do
  let n := input.length
  let k := candidate.length
  let radius := max n k / 2 - 1
  let targets := candidate.toList.zipIdx
  let mut seen : List Nat := []
  let mut matched : List Char := []
  for (c, i) in input.toList.zipIdx do
    if i >= k + radius then break
    if let some (_, j) := targets.find? (fun (d, j) =>
        c == d && i <= j + radius && j <= i + radius && !seen.contains j) then
      seen := j :: seen
      matched := c :: matched
  let m := matched.length
  if m == 0 then return (0, 1)
  let ordered := targets.filterMap fun (c, j) => if seen.contains j then some c else none
  let swaps := ((matched.reverse.zip ordered).filter fun p => p.1 != p.2).length / 2
  return (m * m * (n + k) + (m - swaps) * n * k, 3 * m * n * k)

def names : List String :=
  ["bases", "base", "protected", "no-update", "update", "update-interval",
   "no-confirm", "confirm", "no-detach", "detach", "delete", "dry-run", "help", "version"]

def suggest (name : String) : Option String := Id.run do
  let mut best := (7, 10)
  let mut pick := none
  for candidate in names do
    let (num, den) := jaro name candidate
    -- The last name wins a tie among qualifying suggestions.
    if 10 * num >= 7 * den && num * best.2 >= best.1 * den then
      best := (num, den)
      pick := some candidate
  return pick

def unknownLong (name : String) (used : Bool) : Result :=
  let suggestion := suggest name
  let tip := match suggestion with
    | none => ""
    | some key => "\n\n  tip: a similar argument exists: '--" ++ key ++ "'"
  let context := match suggestion with
    | some "help" => (if used then groupUsage else "Usage: executable") ++ " --help"
    | some "version" => (if used then groupUsage else "Usage: executable") ++ " --version"
    | some _ => groupUsage
    | none => if used then groupUsage else usage
  diagnostic ("unexpected argument '--" ++ name ++ "' found" ++ tip ++ "\n\n" ++ context)

-- Parse an unsigned 64-bit count without wrapping or accumulating an
-- unbounded Nat for a long invalid input.
def seconds (raw : String) : Except String Nat := do
  let badDigit := "invalid digit found in string"
  if raw.isEmpty then throw "cannot parse integer from empty string"
  let digits := match raw.toList with
    | '+' :: rest => rest
    | rest => rest
  if digits.isEmpty then throw badDigit
  let mut n := 0
  for c in digits do
    if !c.isDigit then throw badDigit
    n := n * 10 + (c.toNat - '0'.toNat)
    if n > 18446744073709551615 then
      throw "number too large to fit in target type"
  return n

inductive Field where
  | bases | patterns | ranges | interval

def Field.label : Field → String
  | .bases => "--bases <BASES>"
  | .patterns => "--protected <PROTECTED>"
  | .ranges => "--delete <DELETE>"
  | .interval => "--update-interval <UPDATE_INTERVAL>"

def Field.invalid (f : Field) (value why : String) : Result :=
  diagnostic ("invalid value '" ++ value ++ "' for '" ++ f.label ++ "': " ++ why)

-- List fields are stored in reverse order during scanning so that repeated
-- occurrences take linear total time and retain empty fields.
def Field.add (f : Field) (o : Options) (value : String) : Except Result Options := do
  match f with
  | .bases => return { o with bases := (value.splitOn ",").reverse ++ o.bases }
  | .patterns => return { o with protectedPatterns := (value.splitOn ",").reverse ++ o.protectedPatterns }
  | .ranges =>
    let parts := value.splitOn ","
    for part in parts do
      if let some why := checkRange part then throw (f.invalid part why)
    return { o with ranges := parts.reverse ++ o.ranges }
  | .interval =>
    if o.interval.isSome then throw (repeated f.label)
    match seconds value with
    | .ok n => return { o with interval := some n }
    | .error why => throw (f.invalid value why)

structure Scan where
  opts : Options := {}
  pending : Option (Field × Option String) := none
  trailing : Bool := false

-- Separate values are resolved at the next recognized option or end of
-- input. An unknown switch (notably '-1') takes precedence over a missing
-- value, but a recognized help/version switch does not.
def Scan.resolve (s : Scan) : Except Result Options :=
  match s.pending with
  | none => .ok s.opts
  | some (f, some v) => f.add s.opts v
  | some (f, none) =>
    .error (diagnostic ("a value is required for '" ++ f.label ++ "' but none was supplied"))

def Scan.start (s : Scan) (f : Field) (attached : Option String) : Except Result Scan := do
  let o ← s.resolve
  match attached with
  | none => return { opts := o, pending := some (f, none) }
  | some v => return { opts := ← f.add o v }

def usedOptions (o : Options) : Bool :=
  !o.bases.isEmpty || !o.protectedPatterns.isEmpty || !o.ranges.isEmpty || o.interval.isSome ||
  o.noUpdate || o.update || o.noConfirm || o.confirm || o.noDetach || o.detach || o.dryRun

def Scan.flag (s : Scan) (key : String) (long : Bool) : Except Result Scan := do
  let o ← s.resolve
  let set := fun (seen : Bool) (opts : Options) =>
    if seen then Except.error (repeated ("--" ++ key)) else Except.ok ({ opts } : Scan)
  match key with
  | "no-update" => set o.noUpdate { o with noUpdate := true }
  | "update" => set o.update { o with update := true }
  | "no-confirm" => set o.noConfirm { o with noConfirm := true }
  | "confirm" => set o.confirm { o with confirm := true }
  | "no-detach" => set o.noDetach { o with noDetach := true }
  | "detach" => set o.detach { o with detach := true }
  | "dry-run" => set o.dryRun { o with dryRun := true }
  | "help" => throw { out := help long }
  | "version" => throw { out := "git-trim 0.4.4\n" }
  | _ => throw (unknownLong key (usedOptions o))

def Scan.longArg (s : Scan) (body : String) : Except Result Scan := do
  let key := (body.takeWhile (· != '=')).toString
  let value := if key == body then none else some (body.drop (key.length + 1)).toString
  match key with
  | "base" | "bases" => s.start .bases value
  | "protected" => s.start .patterns value
  | "delete" => s.start .ranges value
  | "update-interval" => s.start .interval value
  | _ =>
    let used := usedOptions s.opts
    if !names.contains key then
      let hasPending := s.pending.any (fun p => p.2.isSome)
      throw (unknownLong key (used || hasPending))
    if let some v := value then
      let context := if used then
          (if key == "help" || key == "version" then groupUsage ++ " --" ++ key else groupUsage)
        else "Usage: executable --" ++ key
      throw (diagnostic ("unexpected value '" ++ v ++ "' for '--" ++ key ++
        "' found; no more were expected\n\n" ++ context))
    s.flag key true

def Scan.shortArg (s : Scan) (c : Char) (rest : List Char) : Except Result Scan :=
  let value := match rest with
    | [] => none
    | '=' :: more => some (String.ofList more)
    | more => some (String.ofList more)
  match c with
  | 'b' => s.start .bases value
  | 'p' => s.start .patterns value
  | 'd' => s.start .ranges value
  | 'h' => s.flag "help" false
  | 'V' => s.flag "version" false
  | _ => .error (unexpected ("-" ++ String.singleton c))

def Scan.step (s : Scan) (arg : String) : Except Result Scan := do
  if !s.trailing then
    match arg.toList with
    | ['-', '-'] => return { s with trailing := true }
    | '-' :: '-' :: rest => return ← s.longArg (String.ofList rest)
    | '-' :: c :: rest => return ← s.shortArg c rest
    | _ => pure ()
  if s.trailing then throw (unexpected arg)
  match s.pending with
  | some (f, none) => return { s with pending := some (f, some arg) }
  | _ => throw (unexpected arg)

def parse (args : List String) : Except Trim.Types.Result Trim.Types.Options := do
  let s ← args.foldlM Scan.step {}
  let o ← s.resolve
  return { o with
    bases := o.bases.reverse
    protectedPatterns := o.protectedPatterns.reverse
    ranges := o.ranges.reverse }

end Trim.Cli

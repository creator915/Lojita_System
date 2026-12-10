import Hexyl.Types
namespace Hexyl.Cli

open Hexyl.Types

private def keys := ["length", "skip", "block-size", "no-squeezing", "color", "border", "plain",
  "no-characters", "characters", "character-table", "color-scheme", "no-position", "display-offset",
  "panels", "group-size", "endianness", "-e", "base", "terminal-width", "print-color-table",
  "include", "completion"]

private def longKeys := (keys.erase "-e") ++ ["help", "version", "bytes", "groupsize"]
private def normalize : String → String
  | "bytes" => "length"
  | "groupsize" => "group-size"
  | k => k

private def argName : String → String
  | "length" | "skip" | "display-offset" | "panels" | "group-size" | "terminal-width" => "N"
  | "block-size" => "SIZE"
  | "color" => "WHEN"
  | "border" => "STYLE"
  | "character-table" | "color-scheme" | "endianness" => "FORMAT"
  | "base" => "B"
  | "completion" => "SHELL"
  | _ => ""

private def label (k : String) : String :=
  if k == "-e" then k else if k == "FILE" then "[FILE]" else
    let a := argName k
    "--" ++ k ++ (if a.isEmpty then "" else " <" ++ a ++ ">")

private def shortKey : Char → Option String
  | 'c' | 'n' | 'l' => some "length"
  | 's' => some "skip"
  | 'v' => some "no-squeezing"
  | 'p' => some "plain"
  | 'C' => some "characters"
  | 'P' => some "no-position"
  | 'o' => some "display-offset"
  | 'g' => some "group-size"
  | 'e' => some "-e"
  | 'b' => some "base"
  | 'i' => some "include"
  | 'h' => some "help"
  | 'V' => some "version"
  | _ => none

private def values : String → List String
  | "color" => ["always", "auto", "never", "force"]
  | "border" => ["unicode", "ascii", "none"]
  | "character-table" => ["default", "ascii", "codepage-1047", "codepage-437", "braille"]
  | "color-scheme" => ["default", "gradient"]
  | "group-size" => ["1", "2", "4", "8"]
  | "endianness" => ["little", "big"]
  | "completion" => ["bash", "elvish", "fish", "powershell", "zsh"]
  | _ => []

private def endMsg := "\n\nFor more information, try '--help'.\n"
private def basic := "[OPTIONS] [FILE]"
private def giant := "<FILE|" ++ String.intercalate "|" (keys.map label) ++ ">"
private def usage (msg form : String) : Command :=
  .error ("error: " ++ msg ++ "\n\nUsage: executable " ++ form ++ endMsg)

private def valueList (k : String) : String :=
  let vs := values k
  if vs.isEmpty then "" else "\n  [possible values: " ++ String.intercalate ", " vs ++ "]"

private def missing (k : String) : Command :=
  .error ("error: a value is required for '" ++ label k ++ "' but none was supplied" ++ valueList k ++ endMsg)

/-- Jaro score for CLI spelling suggestions. Keep the floating-point comparison:
    a score right at the 0.7 threshold is observable in the diagnostic. -/
private def score (s t : String) : Float := Id.run do
  let a := s.toList.toArray
  let b := t.toList.toArray
  if a.isEmpty || b.isEmpty then return 0
  let rad := max a.size b.size / 2 - 1
  let mut used := Array.replicate b.size false
  let mut matched := #[]
  for i in [:a.size] do
    for j in [i-rad : min (i+rad+1) b.size] do
      if !used[j]! && a[i]! == b[j]! then
        used := used.set! j true
        matched := matched.push a[i]!
        break
  let m := matched.size
  if m == 0 then return 0
  let mut k := 0
  let mut diff := 0
  for j in [:b.size] do
    if used[j]! then
      if matched[k]! != b[j]! then diff := diff+1
      k := k+1
  let fl := fun (n : Nat) => n.toUInt64.toFloat
  return (fl m / fl a.size + fl m / fl b.size + fl (m - diff/2) / fl m) / 3

private def similar (v : String) (candidates : List String) : Option String :=
  let (_, k) := candidates.foldl (fun (best, winner) x =>
    let n := score v x
    if n > 0.7 && n >= best then (n, some x) else (best, winner)) ((0 : Float), none)
  k

private structure Cursor where
  opts : Options := {}
  seen : List String := []
  pending : Option String := none
  buffered : Option (String × String) := none
  filePending : Bool := false
  literal : Bool := false

private abbrev M := Except Command

private def unknown (s : Cursor) (flag : String) (long : Option String) : Command :=
  let suggestion := long.bind fun x => similar x longKeys
  let tip := match suggestion with
    | some k => "a similar argument exists: '--" ++ k ++ "'"
    | none => "to pass '" ++ flag ++ "' as a value, use '-- " ++ flag ++ "'"
  let groupSeen := !s.seen.isEmpty || s.opts.file.isSome || s.buffered.isSome
  let form := match suggestion with
    | some "help" | some "version" => "--" ++ suggestion.getD "" ++ (if groupSeen then " " ++ giant else " [FILE]")
    | _ => if long.isSome && (groupSeen || suggestion.isSome) then giant else basic
  usage ("unexpected argument '" ++ flag ++ "' found\n\n  tip: " ++ tip) form

private def opposite : String → String
  | "no-characters" => "characters"
  | "characters" => "no-characters"
  | "-e" => "endianness"
  | "endianness" => "-e"
  | _ => ""

private def sizeDigits (cs : List Char) (acc : Nat) : Except String Nat := do
  match cs with
  | [] => return acc
  | c :: more =>
    if !c.isDigit then throw "invalid digit found in string"
    let n := acc*10 + (c.toNat - 48)
    if n > 18446744073709551615 then throw "number too large to fit in target type"
    sizeDigits more n

private def termWidth (v : String) : Except String Nat := do
  if v.isEmpty then throw "cannot parse integer from empty string"
  let cs := if v.startsWith "+" then v.toList.drop 1 else v.toList
  if cs.isEmpty then throw "invalid digit found in string"
  let n ← sizeDigits cs 0
  if n == 0 then throw "number would be zero for non-zero type" else pure n

private def commit (s : Cursor) (k v : String) : M Cursor := do
  if s.seen.contains k then
    throw (usage ("the argument '" ++ label k ++ "' cannot be used multiple times") basic)
  let vs := values k
  if !vs.isEmpty && !vs.contains v then
    if v.isEmpty then throw (missing k)
    let tip := (similar v vs).map fun x => "\n\n  tip: a similar value exists: '" ++ x ++ "'"
    throw (.error ("error: invalid value '" ++ v ++ "' for '" ++ label k ++ "'" ++ valueList k ++ tip.getD "" ++ endMsg))
  let o := s.opts
  let o ← match k with
    | "length" => pure {o with length := some v}
    | "skip" => pure {o with skip := some v}
    | "block-size" => pure {o with blockSize := v}
    | "no-squeezing" => pure {o with noSqueezing := true}
    | "color" => pure {o with color := some v}
    | "border" => pure {o with border := some v}
    | "plain" => pure {o with plain := true}
    | "no-characters" => pure {o with noCharacters := true, characters := false}
    | "characters" => pure {o with characters := true, noCharacters := false}
    | "character-table" => pure {o with characterTable := v}
    | "color-scheme" => pure {o with colorScheme := v}
    | "no-position" => pure {o with noPosition := true}
    | "display-offset" => pure {o with displayOffset := v}
    | "panels" => pure {o with panels := some v}
    | "group-size" => pure {o with groupSize := v.toNat?.getD 1}
    | "endianness" => pure {o with endianness := v, littleAlias := false}
    | "-e" => pure {o with littleAlias := true, endianness := "little"}
    | "base" => pure {o with base := v}
    | "terminal-width" =>
      match termWidth v with
      | .ok n => pure {o with terminalWidth := some n}
      | .error cause => throw (.error ("error: invalid value '" ++ v ++ "' for '" ++ label k ++ "': " ++ cause ++ endMsg))
    | "print-color-table" => pure {o with printTable := true}
    | "include" => pure {o with includeMode := true}
    | "completion" => pure {o with completion := some v}
    | _ => pure o
  return {s with seen := (s.seen.erase (opposite k)) ++ [k], opts := o, pending := none}

private def flush (s : Cursor) : M Cursor := do
  if let some k := s.pending then throw (missing k)
  if s.opts.file == some "" then throw (missing "FILE")
  if let some (k,v) := s.buffered then commit {s with buffered := none} k v
  else return {s with filePending := false}

private def option (s : Cursor) (k : String) (attached : Option String) (long : Bool) : M Cursor := do
  if (argName k).isEmpty then
    if let some v := attached then
      let someUsed := !s.seen.isEmpty || (s.opts.file.isSome && !s.filePending)
      let form := if !someUsed then label k ++ " [FILE]"
                  else if k == "help" || k == "version" then label k ++ " " ++ giant else giant
      throw (usage ("unexpected value '" ++ v ++ "' for '" ++ label k ++ "' found; no more were expected") form)
  let s ← flush s
  if (argName k).isEmpty then
    if k == "help" then throw (.help long)
    if k == "version" then throw .version
    commit s k ""
  else
    match attached with
    | some val => commit s k val
    | none => return {s with pending := some k}

private def shorts (s : Cursor) : List Char → M Cursor
  | [] => pure s
  | c::cs => do
    let some k := shortKey c | throw (unknown s ("-" ++ String.singleton c) none)
    if (argName k).isEmpty then shorts (← option s k none false) cs
    else
      let v := if cs.isEmpty then none else some (String.ofList (if cs.head? == some '=' then cs.drop 1 else cs))
      option s k v false

private def dataValue (s : Cursor) (arg : String) : M Cursor := do
  if let some p := s.pending then return {s with pending := none, buffered := some (p,arg)}
  if s.opts.file.isSome then throw (usage ("unexpected argument '" ++ arg ++ "' found") basic)
  let s ← flush s
  return {s with opts := {s.opts with file := some arg}, filePending := true}

private def advance (s : Cursor) (arg : String) : M Cursor := do
  if s.literal then return ← dataValue s arg
  match arg.toList with
  | ['-', '-'] =>
    if let some k := s.pending then throw (missing k)
    return {s with literal := true}
  | '-' :: '-' :: chars =>
    let k0 := String.ofList (chars.takeWhile (· != '='))
    let some _ := longKeys.find? (· == k0) | throw (unknown s ("--" ++ k0) (some k0))
    let rest := chars.drop (k0.length + 1)
    let v := if k0.length == chars.length then none else some (String.ofList rest)
    option s (normalize k0) v true
  | '-' :: c :: cs => shorts s (c :: cs)
  | _ => dataValue s arg

private def conflict (a b : String) : Bool :=
  ((a == "panels" && b == "terminal-width") || (a == "terminal-width" && b == "panels")) ||
  (a == "include" && (b == "-e" || b == "endianness")) ||
  (b == "include" && (a == "-e" || a == "endianness"))

private def finish (s : Cursor) : Command := Id.run do
  if let some p := s.pending then return missing p
  for a in s.seen do
    if let some b := s.seen.find? (conflict a) then
      let keep := ((s.seen.erase b).erase "-e").map label
      let pos := if s.opts.file.isSome then "<FILE>" else "[FILE]"
      let form := if keep.isEmpty && s.opts.file.isNone then basic else String.intercalate " " (keep ++ [pos])
      return usage ("the argument '" ++ label a ++ "' cannot be used with '" ++ label b ++ "'") form
  return .run s.opts

def parse (args : List String) : Command :=
  match (args.foldlM advance {}).bind flush with
  | .error cmd => cmd
  | .ok state => finish state

end Hexyl.Cli

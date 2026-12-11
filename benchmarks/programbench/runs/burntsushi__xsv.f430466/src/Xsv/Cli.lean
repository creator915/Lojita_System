import Xsv.Types
namespace Xsv.Cli

open Xsv.Types

private inductive Kind where
  | switch | text | u64 | csvChar

private structure Opt where
  key : String
  short : Option Char
  kind : Kind

private def options (output noHeaders : Bool) (localOpts : List Opt := []) : List Opt :=
  localOpts ++ [⟨"help", some 'h', .switch⟩] ++
    (if output then [⟨"output", some 'o', .text⟩] else []) ++
    (if noHeaders then [⟨"no-headers", some 'n', .switch⟩] else []) ++
    [⟨"delimiter", some 'd', .csvChar⟩]

private inductive Shape where
  | range (lo : Nat) (hi : Option Nat)
  | cat

private structure Grammar where
  opts : List Opt
  shape : Shape := .range 0 (some 1)
  firstNumber : Option String := none

private def grammar : String → Option Grammar
  | "cat" => some {
      shape := .cat, opts := options true true [⟨"pad", some 'p', .switch⟩] }
  | "count" => some { opts := options false true }
  | "fixlengths" => some { opts := options true false [⟨"length", some 'l', .u64⟩] }
  | "flatten" => some { opts := options false true [
      ⟨"condense", some 'c', .u64⟩, ⟨"separator", some 's', .text⟩] }
  | "fmt" => some { opts := options true false [
      ⟨"out-delimiter", some 't', .csvChar⟩, ⟨"crlf", none, .switch⟩,
      ⟨"ascii", none, .switch⟩, ⟨"quote", none, .csvChar⟩,
      ⟨"quote-always", none, .switch⟩, ⟨"escape", none, .csvChar⟩] }
  | "frequency" => some { opts := options true true [
      ⟨"select", some 's', .text⟩, ⟨"limit", some 'l', .u64⟩,
      ⟨"asc", some 'a', .switch⟩, ⟨"no-nulls", none, .switch⟩, ⟨"jobs", some 'j', .u64⟩] }
  | "headers" => some { shape := .range 0 none, opts := options false false [
      ⟨"just-names", some 'j', .switch⟩, ⟨"intersect", none, .switch⟩] }
  | "index" => some { shape := .range 1 (some 1), opts := options true false }
  | "input" => some { opts := options true false [
      ⟨"quote", none, .csvChar⟩, ⟨"escape", none, .csvChar⟩, ⟨"no-quoting", none, .switch⟩] }
  | "join" => some { shape := .range 4 (some 4), opts := options true true [
      ⟨"no-case", none, .switch⟩, ⟨"left", none, .switch⟩, ⟨"right", none, .switch⟩,
      ⟨"full", none, .switch⟩, ⟨"cross", none, .switch⟩, ⟨"nulls", none, .switch⟩] }
  | "partition" => some { shape := .range 2 (some 3), opts := options false true [
      ⟨"filename", none, .text⟩, ⟨"prefix-length", some 'p', .u64⟩, ⟨"drop", none, .switch⟩] }
  | "sample" => some {
      shape := .range 1 (some 2)
      firstNumber := some "<sample-size>"
      opts := options true true [⟨"seed", none, .u64⟩] }
  | "reverse" => some { opts := options true true }
  | "search" => some { shape := .range 1 (some 2), opts := options true true [
      ⟨"ignore-case", some 'i', .switch⟩, ⟨"select", some 's', .text⟩, ⟨"invert-match", some 'v', .switch⟩] }
  | "select" => some { shape := .range 1 (some 2), opts := options true true }
  | "slice" => some { opts := options true true [
      ⟨"start", some 's', .u64⟩, ⟨"end", some 'e', .u64⟩,
      ⟨"len", some 'l', .u64⟩, ⟨"index", some 'i', .u64⟩] }
  | "sort" => some { opts := options true true [
      ⟨"select", some 's', .text⟩, ⟨"numeric", some 'N', .switch⟩, ⟨"reverse", some 'R', .switch⟩] }
  | "split" => some { shape := .range 1 (some 2), opts := options false true [
      ⟨"size", some 's', .u64⟩, ⟨"jobs", some 'j', .u64⟩, ⟨"filename", none, .text⟩] }
  | "stats" => some { opts := options true true [
      ⟨"select", some 's', .text⟩, ⟨"everything", none, .switch⟩, ⟨"mode", none, .switch⟩,
      ⟨"cardinality", none, .switch⟩, ⟨"median", none, .switch⟩, ⟨"nulls", none, .switch⟩,
      ⟨"jobs", some 'j', .u64⟩] }
  | "table" => some { opts := options true false [
      ⟨"width", some 'w', .u64⟩, ⟨"pad", some 'p', .u64⟩, ⟨"condense", some 'c', .u64⟩] }
  | _ => none

private def matchesPos : Shape → List String → Bool
  | .cat, mode :: _ => mode == "rows" || mode == "columns"
  | .cat, [] => false
  | .range lo hi, ps =>
    let n := ps.length
    decide (lo ≤ n) && (match hi with | some lim => decide (n ≤ lim) | none => true)

-- A rolling edit-distance row; its length is bounded by the *defined* flag name.
private def editCells (a : Char) : List Char → List Nat → Nat → Nat → List Nat
  | b :: bs, above :: more, diag, left =>
    let v := min (min (above+1) (left+1)) (if a == b then diag else diag+1)
    v :: editCells a bs more above v
  | _, _, _, _ => []

private def edits (as bs : List Char) : Nat :=
  let row := as.foldl (fun r a => match r with
    | [] => []
    | h :: t => (h+1) :: editCells a bs t h (h+1)) (List.range (bs.length+1))
  row.getLastD 0

private def suggestion (key : String) (defs : List Opt) : Option String := Id.run do
  if key.isEmpty then return none
  let cs := key.toList
  let n := cs.length
  let mut best : Option (Nat × String) := none
  for f in defs do
    let bs := f.key.toList
    let m := bs.length
    let limit := 2
    -- A long flag prefix is a hint, not an accepted abbreviation.
    let completion := false
    if completion || (n ≤ m + limit && m ≤ n + limit) then
      let d := edits cs bs
      if completion || d ≤ limit then
        if best.all (fun p => d < p.1) then best := some (d, f.key)
  return best.map Prod.snd

private def unknownLong (key : String) (defs : List Opt) : String :=
  let msg := "Unknown flag: '--" ++ key ++ "'"
  match suggestion key defs with
  | none => msg
  | some k => msg ++ ". Did you mean '--" ++ k ++ "'?"

private abbrev Pairs := List (String × String)
private abbrev Scanned := Except String (Option Opt × Pairs)

private def long (defs : List Opt) (cs : List Char) (rev : Pairs) : Scanned := do
  let key := String.ofList (cs.takeWhile (· != '='))
  let some f := defs.find? (fun o => o.key == key) | throw (unknownLong key defs)
  let attached := match cs.dropWhile (· != '=') with
    | [] => none
    | _ :: rest => some (String.ofList rest)
  match f.kind, attached with
  | .switch, some v => throw ("Flag '--" ++ key ++ "' cannot have an argument, but found '" ++ v ++ "'.")
  | .switch, none => return (none, (key, "") :: rev)
  | _, some v => return (none, (key, v) :: rev)
  | _, none => return (some f, rev)

private def shorts (defs : List Opt) : List Char → Pairs → Scanned
  | [], rev => .ok (none, rev)
  | c :: cs, rev => do
    let some f := defs.find? (fun o => o.short == some c)
      | throw ("Unknown flag: '-" ++ String.singleton c ++ "'")
    match f.kind with
    | .switch => shorts defs cs ((f.key, "") :: rev)
    | _ =>
      match cs with
      | [] => return (some f, rev)
      | _ :: _ => return (none, (f.key, String.ofList cs) :: rev)

-- Only scan tokens here. In particular, don't reject duplicate flags mid-bundle:
-- a later misspelling or missing flag argument must still be diagnosed.
private def scan (defs : List Opt) :
    List String → Option Opt → List String → Pairs → Except String (List String × Pairs)
  | [], some f, _, _ => .error ("Expected argument for flag '--" ++ f.key ++ "' but reached end of arguments.")
  | [], none, ps, fs => .ok (ps.reverse, fs.reverse)
  | s :: ss, some f, ps, fs => scan defs ss none ps ((f.key, s) :: fs)
  | s :: ss, none, ps, fs =>
    match s.toList with
    | ['-', '-'] => .ok (ps.reverse ++ ss, fs.reverse)
    | '-' :: '-' :: cs => do
      let (want, fs') ← long defs cs fs
      scan defs ss want ps fs'
    | '-' :: c :: cs => do
      let (want, fs') ← shorts defs (c :: cs) fs
      scan defs ss want ps fs'
    | _ => scan defs ss none (s :: ps) fs

private def unique : Pairs → List String → Bool
  | [], _ => true
  | (k, _) :: fs, seen => !seen.contains k && unique fs (k :: seen)

private def digits : List Char → Nat → Option Nat
  | [], n => some n
  | c :: cs, n =>
    let code := c.toNat
    if 48 ≤ code && code ≤ 57 then
      let v := n * 10 + (code - 48)
      if v ≤ 18446744073709551615 then digits cs v else none
    else none

private def u64? (s : String) : Option Nat :=
  let ds := match s.toList with | '+' :: cs => cs | cs => cs
  if s.isEmpty then some 0 else if ds.isEmpty then none else digits ds 0

private def value (kind : Kind) (label s : String) : Except Output String :=
  match kind with
  | .u64 =>
    match u64? s with
    | some n => .ok (toString n)
    | none => .error (Types.fail ("Could not deserialize '" ++ s ++ "' to u64 for '" ++ label ++ "'."))
  | .csvChar =>
    if s == "\\t" then .ok "\t"
    else if s.utf8ByteSize == 1 then .ok s
    else .error (Types.fail ("Could not convert '" ++ s ++ "' to a single ASCII character."))
  | _ => .ok s

private def decodeOpts : List Opt → Pairs → Except Output Pairs
  | [], fs => .ok fs
  | f :: defs, fs => do
    match fs.lookup f.key with
    | none => decodeOpts defs fs
    | some s =>
      let v ← value f.kind ("--" ++ f.key) s
      decodeOpts defs (if v == s then fs else fs.replace (f.key, s) (f.key, v))

private def decodePos : Option String → List String → Except Output (List String)
  | some label, s :: ps => do return (← value .u64 label s) :: ps
  | _, ps => .ok ps

/-- Parse one recognized command, leaving I/O and command execution to the caller.
    Options retain argv order; switches are represented by presence with an empty value. -/
def parse (cmd : String) (argv : List String) (usage : String) : Except Output Args :=
  let usageErr := fun msg => Types.fail (msg ++ "\n\n" ++ usage)
  let invalid := usageErr "Invalid arguments."
  match grammar cmd with
  | none => .error invalid
  | some g =>
    match scan g.opts argv none [] [] with
    | .error msg =>
      let commands := if cmd == "cat" then [cmd,"rows","columns"] else [cmd]
      let arg := commands.find? (fun k => msg == "Unknown flag: '--" ++ k ++ "'")
      .error (usageErr (arg.elim msg (fun k => msg ++ ". Did you mean '" ++ k ++ "'?")))
    | .ok (ps, fs) =>
      let help := (fs.lookup "help").isSome
      let helpOnly := help && ps.isEmpty && fs.length == 1
      if !unique fs [] || !(helpOnly || matchesPos g.shape ps) then .error invalid
      else if help then .ok { cmd, pos := ps, opts := fs }
      else do
        let pos ← decodePos g.firstNumber ps
        let opts ← decodeOpts g.opts fs
        return { cmd, pos, opts }

end Xsv.Cli

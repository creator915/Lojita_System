import Rhit.Types
namespace Rhit.Cli

open Rhit.Types

private abbrev ParseResult (α : Type) := Except (UInt32 × String × String) α

private inductive Opt where
  | help | version | color | key | length | fields | changes
  | date | ip | method | path | referer | status | time
  | all | noNameCheck | output | silentLoad
  deriving BEq

private def options : List Opt := [
  .help, .version, .color, .key, .length, .fields, .changes,
  .date, .ip, .method, .path, .referer, .status, .time,
  .all, .noNameCheck, .output, .silentLoad
]

-- The registry is shared by the scanner and error renderer, so every short
-- spelling (including one inside a bundle) reports its canonical long label.
private structure Spelling where
  long : String
  short : Option Char
  metavar : Option String

private def Opt.info : Opt → Spelling
  | .help        => ⟨"help", none, none⟩
  | .version     => ⟨"version", none, none⟩
  | .color       => ⟨"color", none, some "color"⟩
  | .key         => ⟨"key", some 'k', some "KEY"⟩
  | .length      => ⟨"length", some 'l', some "LENGTH"⟩
  | .fields      => ⟨"fields", some 'f', some "FIELDS"⟩
  | .changes     => ⟨"changes", some 'c', none⟩
  | .date        => ⟨"date", some 'd', some "DATE"⟩
  | .ip          => ⟨"ip", some 'i', some "IP"⟩
  | .method      => ⟨"method", some 'm', some "METHOD"⟩
  | .path        => ⟨"path", some 'p', some "PATH"⟩
  | .referer     => ⟨"referer", some 'r', some "REFERER"⟩
  | .status      => ⟨"status", some 's', some "STATUS"⟩
  | .time        => ⟨"time", some 't', some "TIME"⟩
  | .all         => ⟨"all", some 'a', none⟩
  | .noNameCheck => ⟨"no-name-check", none, none⟩
  | .output      => ⟨"output", some 'o', some "OUTPUT"⟩
  | .silentLoad  => ⟨"silent-load", none, none⟩

private def Opt.label (o : Opt) : String :=
  "--" ++ o.info.long ++ (match o.info.metavar with
    | none => ""
    | some v => " <" ++ v ++ ">")

private def byLong (s : String) : Option Opt := options.find? fun o => o.info.long == s
private def byShort (c : Char) : Option Opt := options.find? fun o => o.info.short == some c

private def colorValues : List String := ["auto", "yes", "no"]
private def allFields : List String := ["date", "time", "method", "status", "ip", "ref", "path"]

private def fieldGroup : Char → Option (List String)
  | 'd' => some ["date"]
  | 't' => some ["time"]
  | 'm' => some ["method"]
  | 's' => some ["status"]
  | 'i' => some ["ip"]
  | 'r' => some ["ref"]
  | 'p' => some ["path"]
  | 'a' => some allFields
  | _ => none

private def changeFields (add : Bool) (fields group : List String) : List String :=
  group.foldl (fun acc f =>
    let rest := acc.erase f
    if add then rest ++ [f] else rest) fields

-- Only the first character of each field name matters. Re-adding a field
-- puts it last even if it was already in the list.
private def scanFields (fields : List String) (atStart add : Bool) :
    List Char → Except String (List String)
  | [] => .ok fields
  | ' ' :: cs | ',' :: cs | '+' :: cs => scanFields fields true true cs
  | '-' :: cs => scanFields fields true false cs
  | c :: cs =>
    if atStart then
      match fieldGroup c.toLower with
      | none => .error ("unrecognized field start '" ++ (match c with | '\t' => "\\t" | '\n' => "\\n" | '\r' => "\\r" | '\'' => "\\'" | '\\' => "\\\\" | _ => String.singleton (if c.toNat < 128 then c.toLower else c)) ++ "'")
      | some group => scanFields (changeFields add fields group) false add cs
    else scanFields fields false add cs

private def parseFields (s : String) : Except String (List String) :=
  let cs := s.toList
  let base := match cs with
    | '+' :: _ | '-' :: _ => ({} : Config).fields
    | _ => []
  scanFields base true true cs

-- Match a decimal Rust usize on the 64-bit target. Check as digits arrive:
-- Nat itself doesn't overflow, and parsing via String.toNat? loses the reason.
private def parseLength (s : String) : Except String Nat := do
  let cs := s.toList
  if cs.isEmpty then throw "cannot parse integer from empty string"
  let digits := match cs with | '+' :: xs => xs | xs => xs
  if digits.isEmpty then throw "invalid digit found in string"
  digits.foldlM (init := 0) fun n c => do
    if !c.isDigit then throw "invalid digit found in string"
    let v := n * 10 + (c.toNat - '0'.toNat)
    if v > 18446744073709551615 then throw "number too large to fit in target type"
    return v

-- Jaro similarity of unprefixed names, as a fraction for exact comparisons.
private def similarity (a b : List Char) : Nat × Nat := Id.run do
  let na := a.length
  let nb := b.length
  if na == 0 || nb == 0 then return (0, 1)
  let window := max na nb / 2 - 1
  let bs := b.zipIdx
  let pairs := a.zipIdx.foldl (init := ([] : List (Char × Nat))) fun used (c, i) =>
    match bs.find? (fun (d, j) =>
      i ≤ j + window && j ≤ i + window && c == d && !used.any (fun p => p.2 == j)) with
    | some p => p :: used
    | none => used
  let m := pairs.length
  if m == 0 then return (0, 1)
  let matchedB := bs.filter (fun (_, j) => pairs.any (fun p => p.2 == j))
  let different := (pairs.reverse.zip matchedB).filter fun (p, q) => p.1 != q.1
  let trans := different.length / 2
  return (m * m * (na + nb) + (m - trans) * na * nb, 3 * m * na * nb)

private def suggest (name : String) (choices : List String) : Option String :=
  let chars := name.toList
  let best := choices.foldl (init := ((7, 10), (none : Option String))) fun (score, winner) choice =>
    let s := similarity chars choice.toList
    if 10*s.1 > 7*s.2 && s.1 * score.2 ≥ score.1 * s.2 then (s, some choice)
    else (score, winner)
  best.2

private def failParse {α : Type} (msg : String) : ParseResult α :=
  .error (2, "", "error: " ++ msg ++ "\n")

private def usage (which : Option Opt := none) : String :=
  "\n\nUsage: executable " ++ (which.map Opt.label).getD "[OPTIONS]" ++ " [FILES]..."

private def unexpected {α : Type} (arg : String) (nearby : Option Opt)
    (seen : List Opt := []) (hasFiles : Bool := false) : ParseResult α :=
  let tip := match nearby with
    | some o => "a similar argument exists: '--" ++ o.info.long ++ "'"
    | none => "to pass '" ++ arg ++ "' as a value, use '-- " ++ arg ++ "'"
  let used := (seen.reverse ++ nearby.toList).eraseDups
  let u := if used.isEmpty && !hasFiles then usage else
    "\n\nUsage: executable " ++ String.join (used.map (fun o => o.label ++ " ")) ++
      (if hasFiles then "<FILES>..." else "[FILES]...")
  failParse ("unexpected argument '" ++ arg ++ "' found\n\n  tip: " ++ tip ++ u)

private def possible : String := "\n  [possible values: auto, yes, no]"

private def missing {α : Type} (o : Opt) : ParseResult α :=
  failParse ("a value is required for '" ++ o.label ++ "' but none was supplied" ++
    (if o == .color then possible else ""))

private def invalid {α : Type} (o : Opt) (v reason : String) : ParseResult α :=
  failParse ("invalid value '" ++ v ++ "' for '" ++ o.label ++ "'" ++ reason)

private def applyOpt (cfg : Config) (o : Opt) (v : String) : ParseResult Config :=
  match o with
  | .help | .version => .ok cfg
  | .all => .ok { cfg with all := true }
  | .changes => .ok { cfg with changes := true }
  | .noNameCheck => .ok { cfg with noNameCheck := true }
  | .silentLoad => .ok { cfg with silent := true }
  | .date => .ok { cfg with dateFilter := some v }
  | .ip => .ok { cfg with ipFilter := some v }
  | .method => .ok { cfg with methodFilter := some v }
  | .path => .ok { cfg with pathFilter := some v }
  | .referer => .ok { cfg with refFilter := some v }
  | .status => .ok { cfg with statusFilter := some v }
  | .time => .ok { cfg with timeFilter := some v }
  | .color =>
    if v.isEmpty then missing o
    else if colorValues.contains v then .ok { cfg with color := v }
    else
      let tip := match suggest v colorValues with
        | none => ""
        | some near => "\n\n  tip: a similar value exists: '" ++ near ++ "'"
      invalid o v (possible ++ tip)
  | .key =>
    match v.toLower with
    | "h" | "hit" | "hits" => .ok { cfg with key := "hits" }
    | "b" | "byte" | "bytes" => .ok { cfg with key := "bytes" }
    | _ => invalid o v (": unrecognized key " ++ rustQuote v)
  | .output =>
    match v.toLower with
    | "t" | "tables" => .ok { cfg with output := "tables" }
    | "r" | "raw" => .ok { cfg with output := "raw" }
    | "j" | "json" => .ok { cfg with output := "json" }
    | "c" | "csv" => .ok { cfg with output := "csv" }
    | _ => invalid o v (": unrecognized output " ++ rustQuote v)
  | .length =>
    match parseLength v with
    | .ok n => .ok { cfg with length := n }
    | .error s => invalid o v (": " ++ s)
  | .fields =>
    match parseFields v with
    | .ok fields => .ok { cfg with fields }
    | .error s => invalid o v (": " ++ s)

private structure State where
  cfg : Config
  filesRev : List String := []
  seen : List Opt := []
  waiting : Option Opt := none

private def assign (st : State) (o : Opt) (v : String) : ParseResult State := do
  if st.seen.contains o then
    failParse ("the argument '" ++ o.label ++ "' cannot be used multiple times" ++ usage)
  let cfg ← applyOpt st.cfg o v
  return { st with cfg, seen := o :: st.seen, waiting := none }

-- A known option terminates any pending value. An unknown option, however,
-- diagnoses the unknown spelling itself (e.g. "-s -1" versus "-s -t").
private def acceptOpt (st : State) (o : Opt) (attached : Option String) : ParseResult State := do
  if let some prev := st.waiting then missing prev
  match o.info.metavar, attached with
  | none, some v =>
    failParse ("unexpected value '" ++ v ++ "' for '" ++ o.label ++
      "' found; no more were expected" ++ (if st.seen.isEmpty then usage (some o) else
        "\n\nUsage: executable <" ++ String.intercalate "|" ((options.map Opt.label) ++ ["FILES"]) ++ ">"))
  | none, none => assign st o ""
  | some _, some v => assign st o v
  | some _, none => return { st with waiting := some o }

private def parseLong (st : State) (cs : List Char) : ParseResult State :=
  let name := String.ofList (cs.takeWhile (· != '='))
  match byLong name with
  | none =>
    unexpected ("--" ++ name) ((suggest name (options.map fun o => o.info.long)).bind byLong) st.seen (!st.filesRev.isEmpty)
  | some o =>
    let attached := match cs.dropWhile (· != '=') with
      | [] => none
      | _ :: val => some (String.ofList val)
    acceptOpt st o attached

private def parseShort (st : State) : List Char → ParseResult State
  | [] => .ok st
  | c :: cs => do
    let some o := byShort c | unexpected ("-" ++ String.singleton c) none
    if o.info.metavar.isSome then
      let attached := match cs with
        | [] => none
        | '=' :: val => some (String.ofList val)
        | _ => some (String.ofList cs)
      acceptOpt st o attached
    else
      parseShort (← acceptOpt st o none) cs

private def finish (st : State) (trailing : List String) : ParseResult Config :=
  match st.waiting with
  | some o => missing o
  | none =>
    if st.seen.contains .version then .error (0, "rhit 2.0.4\n", "")
    else if st.seen.contains .help then .error (0, "__HELP__", "")
    else .ok { st.cfg with files := st.filesRev.reverse ++ trailing }

private def scan (st : State) : List String → ParseResult Config
  | [] => finish st []
  | arg :: args => do
    match arg.toList with
    | ['-', '-'] => finish st args
    | '-' :: '-' :: cs => scan (← parseLong st cs) args
    | '-' :: c :: cs => scan (← parseShort st (c :: cs)) args
    | _ =>
      match st.waiting with
      | some o => scan (← assign st o arg) args
      | none => scan { st with filesRev := arg :: st.filesRev } args

def parse (args : List String) (width : Nat) : Except (UInt32 × String × String) Config :=
  scan { cfg := { width } } args

private def style (seq txt : String) := "\x1b[" ++ seq ++ "m" ++ txt ++ "\x1b[0m"

private def quotes (s first second : String) : String :=
  "'".intercalate ((s.splitOn "'").zipIdx.map fun (v,i) =>
    if i == 1 then style first v else if i == 3 then style second v else v)

private def colorLine (s : String) : String :=
  if s.startsWith "error: " then
    style "1m\x1b[31" "error:" ++ quotes (s.drop 6).toString "33" "1"
  else if s.startsWith "  tip: " then
    "  " ++ style "32" "tip:" ++ quotes (s.drop 6).toString (if s.startsWith "  tip: to pass" then "33" else "32") "32"
  else if s.startsWith "Usage: " then
    style "1m\x1b[4" "Usage:" ++ " " ++ " ".intercalate (((s.drop 7).toString.splitOn " ").map
      (fun t => if t == "executable" || t.startsWith "--" then style "1" t else t))
  else if s.startsWith "  [possible values: " then
    "  [possible values: " ++ ", ".intercalate (colorValues.map (style "32")) ++ "]"
  else s

def styleError (msg : String) : String := "\n".intercalate ((msg.splitOn "\n").map colorLine)

end Rhit.Cli


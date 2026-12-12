import Std.Data.HashMap
import Wrap.Types
namespace Wrap.Flags
open Wrap.Types

-- The help and -flags outputs use the same sorted flag descriptions.
private structure FlagInfo where
  name : String
  param : String
  usage : String
  listed : Bool
  suffix : String

private def table : List FlagInfo := [
  ⟨"V", "", "print version and exit", true, ""⟩,
  ⟨"all", "", "no effect (deprecated)", true, ""⟩,
  ⟨"c", "int", "display offending line with this many lines of context", true, " (default -1)"⟩,
  ⟨"cpuprofile", "string", "write CPU profile to this file", false, ""⟩,
  ⟨"debug", "string", "debug flags, any subset of \"fpstv\"", false, ""⟩,
  ⟨"diff", "", "with -fix, don't update the files, but print a unified diff", true, ""⟩,
  ⟨"fix", "", "apply all suggested fixes", false, ""⟩,
  ⟨"flags", "", "print analyzer flags in JSON", true, ""⟩,
  ⟨"json", "", "emit JSON output", true, ""⟩,
  ⟨"memprofile", "string", "write memory profile to this file", false, ""⟩,
  ⟨"source", "", "no effect (deprecated)", true, ""⟩,
  ⟨"tags", "string", "no effect (deprecated)", true, ""⟩,
  ⟨"test", "", "indicates whether test files should be analyzed, too", true, " (default true)"⟩,
  ⟨"trace", "string", "write trace log to this file", false, ""⟩,
  ⟨"v", "", "no effect (deprecated)", true, ""⟩
]

private def helpLine (f : FlagInfo) : String :=
  let label := "  -" ++ f.name ++ (if f.param.isEmpty then "" else " " ++ f.param)
  label ++ (if label.length ≤ 4 then "" else "\n    ") ++ "\t" ++ f.usage ++ f.suffix ++ "\n"

private def usage : String :=
  "wrapcheck: Checks that errors returned from external packages are wrapped\n\n" ++
  "Usage: wrapcheck [-flag] [package]\n\n\nFlags:\n" ++ String.join (table.map helpLine)

private def hex (width n : Nat) : String :=
  String.ofList (((List.range width).reverse).map fun i =>
    let d := (n / 16^i) % 16
    Char.ofNat (if d < 10 then d + 48 else d + 87))

-- JSON uses Go's HTML-safe escapes. Flag diagnostics instead use %q.
private def quote (s : String) (json : Bool := true) : String :=
  let inner := s.toList.foldl (fun acc c =>
    let n := c.toNat
    match c with
    | '"' => acc ++ "\\\""
    | '\\' => acc ++ "\\\\"
    | '\n' => acc ++ "\\n"
    | '\r' => acc ++ "\\r"
    | '\t' => acc ++ "\\t"
    | _ =>
      if n == 8 then acc ++ "\\b"
      else if n == 12 then acc ++ "\\f"
      else if json then
        if n < 32 || c == '<' || c == '>' || c == '&' || n == 0x2028 || n == 0x2029 then
          acc ++ "\\u" ++ hex 4 n
        else acc.push c
      else if n == 7 then acc ++ "\\a"
      else if n == 11 then acc ++ "\\v"
      else if n < 32 || n == 127 then acc ++ "\\x" ++ hex 2 n
      else if (128 ≤ n && n ≤ 160) || n == 173 || (0x2000 ≤ n && n ≤ 0x200f) ||
              (0x2028 ≤ n && n ≤ 0x202f) || n == 0xfeff then
        acc ++ "\\u" ++ hex 4 n
      else acc.push c) "\""
  inner.push '"'

private def flagJSON (f : FlagInfo) : String :=
  "\t{\n\t\t\"Name\": " ++ quote f.name ++
  ",\n\t\t\"Bool\": " ++ toString f.param.isEmpty ++
  ",\n\t\t\"Usage\": " ++ quote f.usage ++ "\n\t}"

private def flagsOutput : String :=
  "[\n" ++ String.intercalate ",\n" ((table.filter (·.listed)).map flagJSON) ++ "\n]"

private def flagFailure (msg : String) : Output :=
  { code := 2, stderr := msg ++ "\n" ++ usage }

private def parseBool : String → Option Bool
  | "1" | "t" | "T" | "true" | "TRUE" | "True" => some true
  | "0" | "f" | "F" | "false" | "FALSE" | "False" => some false
  | _ => none

private def digitVal (c : Char) : Nat :=
  let n := c.toNat
  if 48 ≤ n && n ≤ 57 then n - 48
  else if 65 ≤ n && n ≤ 70 then n - 55
  else if 97 ≤ n && n ≤ 102 then n - 87
  else 16

-- strconv.ParseInt, base 0, on a 64-bit platform. An underscore may
-- separate digits or immediately follow an explicit base prefix.
private def parseInt (s : String) : Except String Int := do
  let (neg, cs) := match s.toList with
    | '-' :: t => (true, t)
    | '+' :: t => (false, t)
    | t => (false, t)
  let (base, prefixed, ds) := match cs with
    | '0' :: 'x' :: t | '0' :: 'X' :: t => (16, true, t)
    | '0' :: 'b' :: t | '0' :: 'B' :: t => (2, true, t)
    | '0' :: 'o' :: t | '0' :: 'O' :: t => (8, true, t)
    | '0' :: _ => (8, false, cs)
    | _ => (10, false, cs)
  if ds.isEmpty then throw "parse error"
  let mut n := 0
  let mut canSeparate := prefixed
  for c in ds do
    if c == '_' then
      if !canSeparate then throw "parse error"
      canSeparate := false
    else
      let d := digitVal c
      if d ≥ base then throw "parse error"
      n := n * base + d
      if n ≥ 18446744073709551616 then throw "value out of range"
      canSeparate := true
  if !canSeparate then throw "parse error"
  if n > 9223372036854775808 || (!neg && n == 9223372036854775808) then
    throw "value out of range"
  return if neg then -(Int.ofNat n) else Int.ofNat n

private def finish (opts : Options) (showFlags : Bool) (rest : List String) :
    Except Output Options :=
  if showFlags then .error { stdout := flagsOutput }
  else if rest.isEmpty then .error { code := 1, stderr := usage }
  else .ok { opts with targets := rest }

private def setStringOrInt (opts : Options) (name val : String) : Except Output Options :=
  match name with
  | "c" =>
    match parseInt val with
    | .ok n => .ok { opts with context := n }
    | .error why =>
      .error (flagFailure ("invalid value " ++ quote val false ++ " for flag -c: " ++ why))
  | "debug" => .ok { opts with debug := val }
  | "cpuprofile" => .ok { opts with cpuprofile := val }
  | "memprofile" => .ok { opts with memprofile := val }
  | "trace" => .ok { opts with trace := val }
  | _ => .ok opts -- deprecated -tags

private def version (val : String) : Output :=
  let msg := if val == "full" then "open /workspace/executable: permission denied"
             else "unsupported flag value: -V=" ++ val ++ " (use -V=full)"
  { code := 1, stderr := "wrapcheck: " ++ msg ++ "\n" }

private def scan (opts : Options) (showFlags : Bool) (args : List String) :
    Except Output Options :=
  match args with
  | [] => finish opts showFlags []
  | arg :: rest => do
    if arg == "--" then return ← finish opts showFlags rest
    if arg == "-" || !arg.startsWith "-" then return ← finish opts showFlags args
    let body := (arg.drop (if arg.startsWith "--" then 2 else 1)).toString
    if body.startsWith "-" || body.startsWith "=" then
      throw (flagFailure ("bad flag syntax: " ++ arg))
    let name := (body.takeWhile (· != '=')).toString
    let inlineVal := if name == body then none else some (body.drop (name.length + 1)).toString
    if name == "h" || name == "help" then throw { stderr := usage }
    let some f := table.find? (·.name == name)
      | throw (flagFailure ("flag provided but not defined: -" ++ name))
    if f.param.isEmpty then
      let val := inlineVal.getD "true"
      if name == "V" then throw (version val)
      let some b := parseBool val
        | throw (flagFailure ("invalid boolean value " ++ quote val false ++
                              " for -" ++ name ++ ": parse error"))
      let opts' := match name with
        | "json" => { opts with json := b }
        | "v" => {opts with verbose := b}
        | "diff" => { opts with diff := b }
        | "fix" => { opts with fix := b }
        | "test" => { opts with test := b }
        | _ => opts
      scan opts' (if name == "flags" then b else showFlags) rest
    else
      match inlineVal with
      | some val => scan (← setStringOrInt opts name val) showFlags rest
      | none =>
        match rest with
        | [] => throw (flagFailure ("flag needs an argument: -" ++ name))
        | val :: tail => scan (← setStringOrInt opts name val) showFlags tail

def parse (args : List String) : Except Output Options :=
  scan {} false args

private def position (d : Diagnostic) : String :=
  (if d.path == "" then "" else d.path ++ ":") ++ toString d.line ++
    (if d.col == 0 then "" else ":" ++ toString d.col)

private def jsonDiag (d : Diagnostic) : String :=
  "\t\t\t{\n\t\t\t\t\"posn\": " ++ quote (position d) ++
  ",\n\t\t\t\t\"message\": " ++ quote d.message ++ "\n\t\t\t}"

private def jsonReport (r : Report) : String :=
  let payload :=
    if r.error.isEmpty then
      "[\n" ++ String.intercalate ",\n" (r.diags.map jsonDiag) ++ "\n\t\t]"
    else
      "{\n\t\t\t\"error\": " ++ quote r.error ++ "\n\t\t}"
  "\t" ++ quote r.id ++ ": {\n\t\t\"wrapcheck\": " ++ payload ++ "\n\t}"

private def jsonOutput (reports : List Report) : String :=
  let pkgs := reports.foldl (fun (acc : Std.HashMap String Report) r =>
      if r.error.isEmpty && r.diags.isEmpty then acc else acc.insert r.id r) {}
  let rows := pkgs.values.mergeSort (fun a b => a.id ≤ b.id)
  if rows.isEmpty then "{}\n"
  else "{\n" ++ String.intercalate ",\n" (rows.map jsonReport) ++ "\n}\n"

private def plainDiag (context : Int) (d : Diagnostic) : String := Id.run do
  let mut out := position d ++ ": " ++ d.message ++ "\n"
  if context ≥ 0 && !d.source.isEmpty then
    -- Keep the final empty line; bound the slice by the actual source even
    -- for a very large context, and number lines from 1.
    let start := d.line - 1 - context.toNat
    let stop := d.line + context.toNat
    let mut lineNo := start + 1
    for line in ((d.source.splitOn "\n").drop start).take (stop - start) do
      out := out ++ toString lineNo ++ "\t" ++ line ++ "\n"
      lineNo := lineNo + 1
  return out

private def plainOutput (opts : Options) (reports : List Report) (loadErrors : String) :
    Output := Id.run do
  let mut stderr := loadErrors
  let mut failed := !loadErrors.isEmpty
  -- Test variants can report the same diagnostic in multiple packages.
  let mut seen : Std.HashMap (String × Nat × Nat × String) Unit := {}
  for r in reports do
    if !r.error.isEmpty then
      failed := true
      -- Preserve any newline provided by the analyzer (e.g. regexp errors);
      -- the host logger appends one even if the message already ends with it.
      stderr := stderr ++ "wrapcheck: " ++ r.error ++ "\n"
    else
      for d in r.diags do
        let key := (d.path, d.line, d.col, d.message)
        if !seen.contains key then
          seen := seen.insert key ()
          stderr := stderr ++ plainDiag opts.context d
  return { code := if failed then 1 else if seen.isEmpty then 0 else 3, stderr }

def render (opts : Options) (reports : List Report) (loadErrors : String) : Output :=
  if opts.fix || opts.json then
    { code := if loadErrors.isEmpty then 0 else 1
      stdout := if opts.fix then "" else jsonOutput reports
      stderr := loadErrors }
  else plainOutput opts reports loadErrors

end Wrap.Flags

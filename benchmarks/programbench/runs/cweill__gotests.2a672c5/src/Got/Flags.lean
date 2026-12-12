import Got.Types
namespace Got.Flags
open Got.Types

def usage : String :=
"Usage of /workspace/executable:
  -ai
    \tgenerate test cases using AI (requires Ollama)
  -ai-endpoint string
    \tOllama API endpoint (default \"http://localhost:11434\")
  -ai-max-cases int
    \tmaximum number of test cases to generate with AI (default 10)
  -ai-min-cases int
    \tminimum number of test cases to generate with AI (default 3)
  -ai-model string
    \tAI model to use for test generation (default \"qwen2.5-coder:0.5b\")
  -all
    \tgenerate tests for all functions and methods
  -excl string
    \tregexp. generate tests for functions and methods that don't match. Takes precedence over -only, -exported, and -all
  -exported
    \tgenerate tests for exported functions and methods. Takes precedence over -only and -all
  -i\tprint test inputs in error messages
  -named
    \tswitch table tests from using slice to map (with test name for the key)
  -nosubtests
    \tdisable generating tests using the Go 1.7 subtests feature
  -only string
    \tregexp. generate tests for functions and methods that match only. Takes precedence over -all
  -parallel
    \tenable generating parallel subtests using the Go 1.7 feature
  -template string
    \toptional. Specify custom test code templates, e.g. testify. This can also be set via environment variable GOTESTS_TEMPLATE
  -template_dir string
    \toptional. Path to a directory containing custom test code templates. Takes precedence over -template. This can also be set via environment variable GOTESTS_TEMPLATE_DIR
  -template_params string
    \tread external parameters to template by json with stdin
  -template_params_file string
    \tread external parameters to template by json with file
  -use_go_cmp
    \tuse cmp.Equal (google/go-cmp) instead of reflect.DeepEqual
  -version
    \tprint version information and exit
  -w\twrite output to (test) files instead of stdout
"

def versionText : String :=
"gotests v0.0.0-20260611191915-db3bc27e8c01
Go version: go1.24.5
Git commit: db3bc27e8c01bec2e9879918c4d5fea379323219
Build time: 2026-06-11T19:19:15Z
"

private def failure (msg : String) : Result :=
  { err := msg ++ "\n" ++ usage, code := 2 }

private def hexDigits (n : Nat) : Nat → String
  | 0 => ""
  | k+1 =>
    let d := n % 16
    (hexDigits (n / 16) k).push (Char.ofNat (if d < 10 then 48 + d else 87 + d))

-- Go %q syntax for flag diagnostics.
private def quoteArg (s : String) : String :=
  let body := s.toList.foldl (fun acc ch =>
    let n := ch.toNat
    match n with
    | 7 => acc ++ "\\a"
    | 8 => acc ++ "\\b"
    | 9 => acc ++ "\\t"
    | 10 => acc ++ "\\n"
    | 11 => acc ++ "\\v"
    | 12 => acc ++ "\\f"
    | 13 => acc ++ "\\r"
    | 34 => acc ++ "\\\""
    | 92 => acc ++ "\\\\"
    | _ =>
      if n < 32 || n == 127 then acc ++ "\\x" ++ hexDigits n 2
      else if n ≤ 160 && n > 127 || n == 173 || n == 0x1680 ||
          (0x2000 ≤ n && n ≤ 0x200f) || (0x2028 ≤ n && n ≤ 0x202f) ||
          (0x205f ≤ n && n ≤ 0x206f) || n == 0x3000 || n == 0xfeff then
        acc ++ "\\u" ++ hexDigits n 4
      else acc.push ch) "\""
  body.push '"'

private def parseBool : String → Option Bool
  | "1" | "t" | "T" | "TRUE" | "true" | "True" => some true
  | "0" | "f" | "F" | "FALSE" | "false" | "False" => some false
  | _ => none

private def digit (ch : Char) : Nat :=
  if ch.isDigit then ch.toNat - 48
  else if 'a' ≤ ch && ch ≤ 'f' then ch.toNat - 87
  else if 'A' ≤ ch && ch ≤ 'F' then ch.toNat - 55
  else 16

-- Scan the unsigned magnitude first. An underscore must follow a digit
-- or base prefix and must be followed by another digit.
private def scanInt (base : Nat) (neg : Bool) (n : Nat) (prev valid : Bool) :
    List Char → Except String Int
  | [] =>
    if !valid || !prev then .error "parse error"
    else if n > 9223372036854775807 + (if neg then 1 else 0) then .error "value out of range"
    else .ok (if neg then -Int.ofNat n else Int.ofNat n)
  | '_' :: tail => scanInt base neg n false (valid && prev) tail
  | ch :: tail =>
    let d := digit ch
    let next := n * base + d
    if d ≥ base then .error "parse error"
    else if next > 18446744073709551615 then .error "value out of range"
    else scanInt base neg next true valid tail

private def parseInt (s : String) : Except String Int :=
  let (neg, cs) := match s.toList with
    | '-' :: xs => (true, xs)
    | '+' :: xs => (false, xs)
    | xs => (false, xs)
  let (base, ds) := match cs with
    | '0' :: 'x' :: xs | '0' :: 'X' :: xs => (16, xs)
    | '0' :: 'o' :: xs | '0' :: 'O' :: xs => (8, xs)
    | '0' :: 'b' :: xs | '0' :: 'B' :: xs => (2, xs)
    | '0' :: _ => (8, cs)
    | _ => (10, cs)
  if ds.isEmpty then .error "parse error"
  else scanInt base neg 0 (base != 10) true ds

private inductive Flag where
  | toggle (set : Bool → Config)
  | value (set : String → Except String Config)
  | unknown

private def flag (c : Config) : String → Flag
  | "all" => .toggle fun b => { c with all := b }
  | "exported" => .toggle fun b => { c with exported := b }
  | "i" => .toggle fun b => { c with inputs := b }
  | "named" => .toggle fun b => { c with named := b }
  | "nosubtests" => .toggle fun b => { c with nosub := b }
  | "parallel" => .toggle fun b => { c with par := b }
  | "w" => .toggle fun b => { c with write := b }
  | "use_go_cmp" => .toggle fun b => { c with cmp := b }
  | "ai" => .toggle fun b => { c with ai := b }
  | "version" => .toggle fun b => { c with version := b }
  | "only" => .value fun v => .ok { c with onlyPat := v }
  | "excl" => .value fun v => .ok { c with exclPat := v }
  | "template" => .value fun v => .ok { c with tmpl := v }
  | "template_dir" => .value fun v => .ok { c with tmplDir := v }
  | "template_params" => .value fun v => .ok { c with params := v }
  | "template_params_file" => .value fun v => .ok { c with paramsFile := v }
  | "ai-endpoint" => .value fun v => .ok { c with endpoint := v }
  | "ai-model" => .value fun v => .ok { c with model := v }
  | "ai-min-cases" => .value fun v => (parseInt v).map fun i => { c with minCases := i }
  | "ai-max-cases" => .value fun v => (parseInt v).map fun i => { c with maxCases := i }
  | _ => .unknown

private def setValue (set : String → Except String Config) (name v : String) :
    Except Result Config :=
  match set v with
  | .ok c => .ok c
  | .error msg => .error (failure ("invalid value " ++ quoteArg v ++ " for flag -" ++ name ++ ": " ++ msg))

-- Only the leading run of flags is parsed. A non-boolean flag with no '='
-- consumes the very next token, even if that token looks like a flag.
private def parseArgs (c : Config) : List String → Except Result (Config × List String)
  | [] => .ok (c, [])
  | arg :: rest => do
    if !arg.startsWith "-" || arg == "-" then return (c, arg :: rest)
    if arg == "--" then return (c, rest)
    let body := (arg.drop (if arg.startsWith "--" then 2 else 1)).toString
    if body.startsWith "-" || body.startsWith "=" then
      throw (failure ("bad flag syntax: " ++ arg))
    let name := (body.takeWhile (· != '=')).toString
    let attached := name != body
    let val := (body.drop (name.length + 1)).toString
    match flag c name with
    | .unknown =>
      if name == "h" || name == "help" then throw { err := usage }
      throw (failure ("flag provided but not defined: -" ++ name))
    | .toggle set =>
      let some b := (if attached then parseBool val else some true)
        | throw (failure ("invalid boolean value " ++ quoteArg val ++ " for -" ++ name ++ ": parse error"))
      parseArgs (set b) rest
    | .value set =>
      if attached then parseArgs (← setValue set name val) rest
      else
        match rest with
        | [] => throw (failure ("flag needs an argument: -" ++ name))
        | v :: tail => parseArgs (← setValue set name v) tail

def parse (argv : List String) (env : List (String × String)) :
    Except Result (Config × List String) := do
  let initial : Config := {
    tmpl := (env.lookup "GOTESTS_TEMPLATE").getD ""
    tmplDir := (env.lookup "GOTESTS_TEMPLATE_DIR").getD ""
  }
  let (c, paths) ← parseArgs initial argv
  if c.version then throw { out := versionText }
  return (c, paths)

end Got.Flags

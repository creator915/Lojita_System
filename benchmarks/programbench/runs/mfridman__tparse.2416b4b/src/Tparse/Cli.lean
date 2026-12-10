import Tparse.Types
import LojitaCtx.CharClass
namespace Tparse.Cli

open Tparse.Types

def usage : String := String.intercalate "\n" [
  "Usage:",
  "    go test ./... -json | tparse [options...]",
  "    go test [packages...] -json | tparse [options...]",
  "    go test [packages...] -json > pkgs.out ; tparse [options...] -file pkgs.out",
  "",
  "Options:",
  "    -h                 Show help.",
  "    -v                 Show version.",
  "    -all               Display table event for pass and skip. (Failed items always displayed)",
  "    -pass              Display table for passed tests.",
  "    -skip              Display table for skipped tests.",
  "    -notests           Display packages containing no test files or empty test files.",
  "    -smallscreen       Split subtest names vertically to fit on smaller screens.",
  "    -slow              Number of slowest tests to display. Default is 0, display all.",
  "    -sort              Sort table output by attribute [name, elapsed, cover]. Default is name.",
  "    -nocolor           Disable all colors. (NO_COLOR also supported)",
  "    -format            The output format for tables [basic, plain, markdown]. Default is basic.",
  "    -file              Read test output from a file.",
  "    -follow            Follow raw output from go test to stdout.",
  "    -follow-output     Write raw output from go test to a file (takes precedence over -follow).",
  "    -include-timestamp Include timestamps in follow output. ",
  "    -progress          Print a single summary line for each package. Useful for long running test suites.",
  "    -compare           Compare against a previous test output file. (experimental)",
  "    -trimpath          Remove path prefix from package names in output, simplifying their display.",
  ""]

private abbrev Exit := UInt32 × String × String

private def flagError (msg : String) : Except Exit α :=
  .error (2, "", msg ++ "\n" ++ usage)

private def pushHex : Nat → Nat → String → String
  | 0, _, dst => dst
  | w + 1, n, dst =>
    let d := n % 16
    (pushHex w (n / 16) dst).push (Char.ofNat (d + (if d < 10 then 48 else 87)))

-- Additional printable scalars in Go 1.23's Unicode 15 tables, relative
-- to the ambient CharClass table. Non-ASCII spacing separators aren't
-- printable in Go string literals (even though they are graphic).
private def extraPrintable : List (Nat × Nat) :=
  [
    (0xcf3, 0xcf3), (0xece, 0xece), (0x10efd, 0x10eff), (0x1123f, 0x11241),
    (0x11b00, 0x11b09), (0x11f00, 0x11f10), (0x11f12, 0x11f3a), (0x11f3e, 0x11f59),
    (0x1342f, 0x1342f), (0x13440, 0x13455), (0x1b132, 0x1b132), (0x1b155, 0x1b155),
    (0x1d2c0, 0x1d2d3), (0x1df25, 0x1df2a), (0x1e030, 0x1e06d), (0x1e08f, 0x1e08f),
    (0x1e4d0, 0x1e4f9), (0x1f6dc, 0x1f6dc), (0x1f774, 0x1f776), (0x1f77b, 0x1f77f),
    (0x1f7d9, 0x1f7d9), (0x1fa75, 0x1fa77), (0x1fa87, 0x1fa88), (0x1faad, 0x1faaf),
    (0x1fabb, 0x1fabd), (0x1fabf, 0x1fabf), (0x1face, 0x1facf), (0x1fada, 0x1fadb),
    (0x1fae8, 0x1fae8), (0x1faf7, 0x1faf8), (0x2b739, 0x2b739), (0x31350, 0x323af) ]

private def goPrintable (c : Char) : Bool :=
  let n := c.toNat
  if n < 128 then 32 ≤ n && n ≤ 126
  else (LojitaCtx.CharClass.printable c && !LojitaCtx.CharClass.space c) ||
    extraPrintable.any (fun (lo, hi) => lo ≤ n && n ≤ hi)

-- Quoted flag values use Go string literal escapes, not shell or JSON escapes.
private def quoted (s : String) : String :=
  (s.foldl (fun dst c =>
    match c.toNat with
    | 7 => dst ++ "\\a"
    | 8 => dst ++ "\\b"
    | 9 => dst ++ "\\t"
    | 10 => dst ++ "\\n"
    | 11 => dst ++ "\\v"
    | 12 => dst ++ "\\f"
    | 13 => dst ++ "\\r"
    | 34 => dst ++ "\\\""
    | 92 => dst ++ "\\\\"
    | n =>
      if n < 32 || n == 127 then pushHex 2 n (dst ++ "\\x")
      else if goPrintable c then dst.push c
      else if n < 65536 then pushHex 4 n (dst ++ "\\u")
      else pushHex 8 n (dst ++ "\\U")) "\"").push '"'

private def boolValue : String → Option Bool
  | "1" | "t" | "T" | "true" | "True" | "TRUE" => some true
  | "0" | "f" | "F" | "false" | "False" | "FALSE" => some false
  | _ => none

private def digit (c : Char) : Nat :=
  let n := c.toNat
  if 48 ≤ n && n ≤ 57 then n - 48
  else if 65 ≤ n && n ≤ 70 then n - 65 + 10
  else if 97 ≤ n && n ≤ 102 then n - 97 + 10
  else 16

-- strconv first accumulates an unsigned magnitude; it checks underscore
-- placement only if that succeeds, then applies the signed limit.
private def digits (base : Nat) : List Char → Nat → Bool → Bool → Except String Nat
  | [], n, prevDigit, separatorsOK =>
    if prevDigit && separatorsOK then .ok n else .error "parse error"
  | '_' :: cs, n, prevDigit, separatorsOK =>
    digits base cs n false (separatorsOK && prevDigit)
  | c :: cs, n, _, separatorsOK =>
    let d := digit c
    if d ≥ base then .error "parse error"
    else
      let next := n * base + d
      if next ≥ 2^64 then .error "value out of range"
      else digits base cs next true separatorsOK

private def magnitude : List Char → Except String Nat
  | '0' :: c :: d :: ds =>
    let rest := d :: ds
    match c with
    | 'x' | 'X' => digits 16 rest 0 true true
    | 'b' | 'B' => digits 2 rest 0 true true
    | 'o' | 'O' => digits 8 rest 0 true true
    | _ => digits 8 (c :: rest) 0 true true
  | '0' :: cs => digits 8 cs 0 true true
  | cs => digits 10 cs 0 false true

private def int64Value (s : String) : Except String Int := do
  let (neg, cs) := match s.toList with
    | '-' :: cs => (true, cs)
    | '+' :: cs => (false, cs)
    | cs => (false, cs)
  let n ← magnitude cs
  if n > 2^63 || (!neg && n == 2^63) then throw "value out of range"
  return if neg then -(Int.ofNat n) else Int.ofNat n

-- Go registers the two help and two version flags independently.
private structure Flags extends Options where
  h : Bool := false
  help : Bool := false
  v : Bool := false
  version : Bool := false
  noBorders : Bool := false

private inductive Flag where
  | switch (set : Flags → Bool → Flags)
  | arg (set : Flags → String → Except String Flags)

private def strFlag (set : Flags → String → Flags) : Option Flag :=
  some (.arg fun s v => .ok (set s v))

private def lookupFlag : String → Option Flag
  | "h" => some (.switch fun s b => { s with h := b })
  | "help" => some (.switch fun s b => { s with help := b })
  | "v" => some (.switch fun s b => { s with v := b })
  | "version" => some (.switch fun s b => { s with version := b })
  | "all" => some (.switch fun s b => { s with all := b })
  | "pass" => some (.switch fun s b => { s with pass := b })
  | "skip" => some (.switch fun s b => { s with skip := b })
  | "notests" => some (.switch fun s b => { s with notests := b })
  | "smallscreen" => some (.switch fun s b => { s with smallscreen := b })
  | "nocolor" => some (.switch fun s b => { s with nocolor := b })
  | "follow" => some (.switch fun s b => { s with follow := b })
  | "include-timestamp" => some (.switch fun s b => { s with includeTimestamp := b })
  | "progress" => some (.switch fun s b => { s with progress := b })
  | "noborders" => some (.switch fun s b => { s with noBorders := b })
  | "follow-verbose" => some (.switch fun s b => { s with followVerbose := b })
  | "file" => strFlag fun s v => { s with file := v }
  | "format" => strFlag fun s v => { s with format := v }
  | "sort" => strFlag fun s v => { s with sort := v }
  | "follow-output" => strFlag fun s v => { s with followOutput := v }
  | "compare" => strFlag fun s v => { s with compare := v }
  | "trimpath" => strFlag fun s v => { s with trimpath := v }
  | "slow" => some (.arg fun s v => do
      let n ← int64Value v
      return { s with slow := n })
  | _ => none

private inductive Token where
  | stop
  | malformed
  | flag (name : String) (attached : Option String)

private def token (s : String) : Token :=
  if !s.startsWith "-" || s == "-" || s == "--" then .stop
  else
    let body := s.drop (if s.startsWith "--" then 2 else 1)
    if body.startsWith "-" || body.startsWith "=" then .malformed
    else
      let name := body.takeWhile (· != '=')
      let rest := body.dropWhile (· != '=')
      .flag name.toString (if rest.isEmpty then none else some (rest.drop 1).toString)

private def setArg (set : Flags → String → Except String Flags) (s : Flags)
    (name value : String) : Except Exit Flags :=
  match set s value with
  | .ok s' => .ok s'
  | .error why => flagError ("invalid value " ++ quoted value ++ " for flag -" ++ name ++ ": " ++ why)

private def scan (s : Flags) : List String → Except Exit Flags
  | [] => .ok s
  | a :: as =>
    match token a with
    | .stop => .ok s
    | .malformed => flagError ("bad flag syntax: " ++ a)
    | .flag name attached =>
      match lookupFlag name with
      | none => flagError ("flag provided but not defined: -" ++ name)
      | some (.switch set) =>
        let value := attached.getD "true"
        match boolValue value with
        | some b => scan (set s b) as
        | none => flagError ("invalid boolean value " ++ quoted value ++ " for -" ++ name ++ ": parse error")
      | some (.arg set) =>
        match attached with
        | some v => do scan (← setArg set s name v) as
        | none =>
          match as with
          | [] => flagError ("flag needs an argument: -" ++ name)
          | v :: rest => do scan (← setArg set s name v) rest

private def badOption (name value choices : String) : Exit :=
  (0, "", "invalid option:" ++ quoted value ++ ". The -" ++ name ++
    " flag must be one of: " ++ choices ++ "\n")

/-- As well as the shared options, retain tparse's undocumented follow-verbose bit. -/
def parseWithVerbose (args : List String) : Except (UInt32 × String × String) (Options × Bool) := do
  let s ← scan { format := "" } args
  if s.v || s.version then throw (0, "tparse version: (devel)\n", "")
  if s.h || s.help then throw (0, usage, "")
  let format := if s.format == "" then (if s.noBorders then "plain" else "basic") else s.format
  if format != "basic" && format != "plain" && format != "markdown" then
    throw (badOption "format" format "basic, plain or markdown")
  if s.sort != "name" && s.sort != "elapsed" && s.sort != "cover" then
    throw (badOption "sort" s.sort "name, elapsed or cover")
  let opts := { s.toOptions with format, pass := s.pass || s.all, skip := s.skip || s.all,
                                 follow := s.follow || s.followOutput != "" }
  return (opts, s.followVerbose)

/-- Parse an argv tail without inspecting the filesystem, environment, or stdin.
    An early exit specifies the status and both output streams verbatim. -/
def parse (args : List String) : Except (UInt32 × String × String) Options :=
  Prod.fst <$> parseWithVerbose args

/-- Initial positional arguments and the end-of-flags marker hide the entire suffix. -/
theorem parse_stops {a : String} (tail : List String)
    (h : a = "-" ∨ a = "--" ∨ a.startsWith "-" = false) :
    parse (a :: tail) = parse [] := by
  have ht : token a = .stop := by
    rcases h with rfl | rfl | h
    · simp [token]
    · simp [token]
    · simp [token, h]
  simp only [parse, parseWithVerbose, scan, ht]

end Tparse.Cli

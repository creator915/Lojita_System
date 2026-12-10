import Outdated.Types
import LojitaCtx.CharClass
namespace Outdated.Cli

open Outdated.Types

private def usage (argv0 : String) : String :=
  "Usage of " ++ argv0 ++ ":\n" ++
  "  -ci\n    \tNon-zero exit code when at least one outdated dependency was found\n" ++
  "  -direct\n    \tList only direct modules\n" ++
  "  -style string\n    \tOutput style, pass 'markdown' for a Markdown table (default \"default\")\n" ++
  "  -update\n    \tList only modules with updates\n"

private def failure (argv0 message : String) : Except (UInt32 × String) Flags :=
  .error (2, message ++ "\n" ++ usage argv0)

private def boolValue : String → Option Bool
  | "1" | "t" | "T" | "true" | "True" | "TRUE" => some true
  | "0" | "f" | "F" | "false" | "False" | "FALSE" => some false
  | _ => none

private def setBool (f : Flags) : String → Option (Bool → Flags)
  | "ci" => some (fun b => { f with ci := b })
  | "direct" => some (fun b => { f with direct := b })
  | "update" => some (fun b => { f with update := b })
  | _ => none

private def pushHex (s : String) : Nat → Nat → String
  | 0, _ => s
  | k+1, n =>
    let d := n % 16
    (pushHex s k (n / 16)).push (Char.ofNat (if d < 10 then 48 + d else 87 + d))

-- The %q diagnostic uses named escapes, lower-case hex, and prints only
-- letters, marks, numbers, punctuation, symbols and the ASCII space.
private def pushQuoted (s : String) (c : Char) : String :=
  match c.toNat with
  | 34 => s ++ "\\\""
  | 92 => s ++ "\\\\"
  | 7  => s ++ "\\a"
  | 8  => s ++ "\\b"
  | 9  => s ++ "\\t"
  | 10 => s ++ "\\n"
  | 11 => s ++ "\\v"
  | 12 => s ++ "\\f"
  | 13 => s ++ "\\r"
  | n =>
    if n < 32 || n == 127 then pushHex (s ++ "\\x") 2 n
    else if LojitaCtx.CharClass.printable c && (c == ' ' || !LojitaCtx.CharClass.space c) then
      s.push c
    else if n ≤ 0xffff then pushHex (s ++ "\\u") 4 n
    else pushHex (s ++ "\\U") 8 n

private def quoteValue (s : String) : String :=
  (s.foldl pushQuoted "\"").push '"'

private inductive Token
  | stop
  | malformed
  | flag (name : String) (value : Option String)

private def flagBody : List Char → Token
  | [] | '-' :: _ | '=' :: _ => .malformed
  | cs =>
    let (name, suffix) := cs.span (· != '=')
    .flag (String.ofList name) (match suffix with
      | [] => none
      | _ :: val => some (String.ofList val))

private def classify (s : String) : Token :=
  match s.toList with
  | ['-'] | ['-', '-'] => .stop
  | '-' :: '-' :: cs => flagBody cs
  | '-' :: cs => flagBody cs
  | _ => .stop

private def scan (argv0 : String) (f : Flags) : List String → Except (UInt32 × String) Flags
  | [] => .ok f
  | arg :: rest =>
    match classify arg with
    | .stop => .ok f
    | .malformed => failure argv0 ("bad flag syntax: " ++ arg)
    | .flag "h" _ | .flag "help" _ => .error (0, usage argv0)
    | .flag "style" value =>
      match value with
      | some v => scan argv0 { f with style := v } rest
      | none =>
        match rest with
        | [] => failure argv0 "flag needs an argument: -style"
        | v :: tail => scan argv0 { f with style := v } tail
    | .flag name value =>
      match setBool f name with
      | none => failure argv0 ("flag provided but not defined: -" ++ name)
      | some set =>
        let v := value.getD "true"
        match boolValue v with
        | some b => scan argv0 (set b) rest
        | none => failure argv0 ("invalid boolean value " ++ quoteValue v ++
            " for -" ++ name ++ ": parse error")

/-- Read flags up to the first positional argument or terminator. Early exits
    carry the process status and complete stderr text. -/
def parse (argv0 : String) (args : List String) : Except (UInt32 × String) Flags :=
  scan argv0 {} args

end Outdated.Cli

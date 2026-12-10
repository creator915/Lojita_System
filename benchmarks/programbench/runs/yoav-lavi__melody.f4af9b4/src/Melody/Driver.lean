import Melody.Console
import Melody.Completion
import LojitaCtx.Io.BufferState
namespace Melody.Driver

open Melody.Console

abbrev Compiler := String → Except String String
abbrev Tester := String → String → Except String Bool

inductive Destination where
  | display
  | file (path : String)
  | sample (text : String)
  | testFile (path : String)

def paint (color : Bool) (sgr s : String) : String :=
  if color then "\x1b[" ++ sgr ++ "m" ++ s ++ "\x1b[0m" else s

def fail (color : Bool) (code : UInt32) (msg : String) : Action :=
  reply code "" (paint color "91" ("Error: " ++ msg) ++ "\n")

def matched (test : Tester) (color : Bool) (regex text label : String) : Action :=
  match test regex text with
  | .error e => fail color 65 e
  | .ok b =>
    let status := if b then paint color "92" "matched" else paint color "91" "did not match"
    reply 0 (label ++ " " ++ status ++ "\n") ""

def deliver (test : Tester) (color : Bool) (regex : String) : Destination → Action
  | .display => reply 0 (paint color "94" regex ++ "\n") ""
  | .file path => .save path regex (fun ok => if ok then .finish 0 else fail color 74 path)
  | .sample text => matched test color regex text ("'" ++ text ++ "'")
  | .testFile path =>
    .load (some path) fun
      | some text => matched test color regex text path
      | none => fail color 74 ("unable read file at path " ++ path)

def process (compile : Compiler) (test : Tester) (color : Bool)
    (path : Option String) (dest : Destination) : Action :=
  let source := path.filter (· != "-")
  .load source fun
    | none => fail color 65 (match source with
        | some p => "unable read file at path " ++ p
        | none => "unable to read from stdin")
    | some program =>
      match compile program with
      | .ok rx => deliver test color rx dest
      | .error err => fail color 65 err

def completion (color : Bool) (shell : String) : Action :=
  match Melody.Completion.script shell with
  | some s => reply 0 s ""
  | none =>
    let why := paint color "91" ("Unknown or unsupported shell: '" ++ shell ++ "'")
    let hint := paint color "94" "Try one of: 'bash', 'zsh', 'fish', 'elvish', 'powershell'"
    reply 0 "" (why ++ "\n" ++ hint ++ "\n\n")

def repl (compile : Compiler) (ctx : Setup) (color : Bool) : Action :=
  if !(ctx.stdinTty && ctx.stdoutTty) then
    fail color 64 "repl argument supplied with piped input or output"
  else
    .emit 1 "> " <| .interactive {fd := 0} (fun src => match compile src with
      | .ok rx => (1, paint color "94" rx ++ "\n")
      | .error err => (2, paint color "91" ("Error: " ++ err) ++ "\n"))

end Melody.Driver

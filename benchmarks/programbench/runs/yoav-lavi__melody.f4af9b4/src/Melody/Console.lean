import Melody.Types
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
namespace Melody.Console

open Melody.Types LojitaCtx.Posix

def cEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
def cTty : .ttyCap ∈ CoreCaps := .tail _ (.tail _ (.head _))

def args : FreeSys CoreCaps (List String) := do
  let .ok xs ← FreeSys.call (PolyOp.getAttr .args).toSys cEnv | return []
  return xs.map fun a => (String.fromUTF8? a.toByteArray).getD "�"

def tty (fd : Fd) : FreeSys CoreCaps Bool := do
  let .ok b ← FreeSys.call (PolyOp.getAttr (.isatty fd)).toSys cTty | return false
  return b

def coloredHelp : String := "A CLI wrapping the Melody language compiler\n\n\x1b[1m\x1b[4mUsage:\x1b[0m \x1b[1mexecutable\x1b[0m [OPTIONS] [INPUT_FILE_PATH]\n\n\x1b[1m\x1b[4mArguments:\x1b[0m\n  [INPUT_FILE_PATH]  Read from a file\n                     Use '-' and or pipe input to read from stdin\n\n\x1b[1m\x1b[4mOptions:\x1b[0m\n  \x1b[1m-o\x1b[0m, \x1b[1m--output\x1b[0m <OUTPUT_FILE_PATH>           Write to a file\n  \x1b[1m-n\x1b[0m, \x1b[1m--no-color\x1b[0m                            Print output with no color\n  \x1b[1m-r\x1b[0m, \x1b[1m--repl\x1b[0m                                Start the Melody REPL\n      \x1b[1m--generate-completions\x1b[0m <completions>  Outputs completions for the selected shell\n                                            To use, write the output to the appropriate location for your shell\n  \x1b[1m-t\x1b[0m, \x1b[1m--test\x1b[0m <test>                         Test the compiled regex against a string\n  \x1b[1m-f\x1b[0m, \x1b[1m--test-file\x1b[0m <test-file>               Test the compiled regex against the contents of a file\n  \x1b[1m-h\x1b[0m, \x1b[1m--help\x1b[0m                                Print help\n  \x1b[1m-V\x1b[0m, \x1b[1m--version\x1b[0m                             Print version\n"

def paint (style content : String) : String := "\x1b[" ++ style ++ "m" ++ content ++ "\x1b[0m"

def markQuotes (line : String) (style : Nat → String) : String :=
  String.intercalate "'" <| (line.splitOn "'").zipIdx.map fun (piece,i) =>
    if i % 2 == 1 then paint (style (i/2)) piece else piece

def clapLine (line : String) : String :=
  if line.startsWith "error:" then paint "1m\x1b[31" "error:" ++
    markQuotes (line.drop 6).toString (fun n => if n == 1 && line.startsWith "error: unexpected value" then "1" else "33")
  else if line.startsWith "  tip:" then "  " ++ paint "32" "tip:" ++ markQuotes (line.drop 6).toString
    (fun n => if n == 0 && line.startsWith "  tip: to pass" then "33" else "32")
  else if line.startsWith "  " && !(line.trimAscii.isEmpty) then "  " ++ paint "33" ((line.drop 2).toString)
  else if line.startsWith "Usage: executable" then
    let rest := (line.drop 17).toString
    let markOpts := fun (part : String) =>
      String.intercalate " " ((part.splitOn " ").map (fun p => if p.startsWith "--" then paint "1" p else p))
    let rest := match rest.splitOn " <INPUT_FILE_PATH|" with
      | [prefixText, group] => markOpts prefixText ++ " <INPUT_FILE_PATH|" ++ group
      | _ => markOpts rest
    paint "1m\x1b[4" "Usage:" ++ " " ++ paint "1" "executable" ++ rest
  else if line.startsWith "For more information" then markQuotes line (fun _ => "1")
  else line

def decorate (argsv : List String) (m : Reply) : FreeSys CoreCaps Reply := do
  if !(m.out.startsWith "A CLI wrapping" || m.err.startsWith "error:" || m.err.startsWith "Unknown or unsupported shell:") then
    return m
  let .ok env ← FreeSys.call (PolyOp.getAttr .environ).toSys cEnv | return m
  let get := fun (key : String) => ((env.find? (fun kv => kv.1 == key.toUTF8.data.toList)).bind
    (fun kv => String.fromUTF8? kv.2.toByteArray))
  let force := get "CLICOLOR_FORCE"
  let no := get "NO_COLOR"
  if m.err.startsWith "Unknown or unsupported shell:" then
    let term ← tty 1
    let noFlag := argsv.any fun a => a == "--no-color" || (a.startsWith "-" && !(a.startsWith "--") && (a.drop 1).startsWith "n")
    if noFlag || !(match force with
      | some x => x != "0" || (no.isNone && (get "CLICOLOR") != some "0" && term)
      | none => no.isNone && (get "CLICOLOR") != some "0" && term) then return m
    let err := String.intercalate "\n" ((m.err.splitOn "\n").zipIdx.map fun (l,i) =>
      if i == 0 then paint "91" l else if i == 1 then paint "94" l else l)
    return {m with err := err}
  let term ← tty (if m.err.isEmpty then 1 else 2)
  let capable := match get "CLICOLOR" with
    | some value => value != "0"
    | none => get "TERM" != some "dumb" || (get "CI").isSome
  if !(no.getD "").isEmpty || ((force.getD "").isEmpty && !(term && capable)) then return m
  if m.err.isEmpty then return {m with out := coloredHelp}
  return {m with err := String.intercalate "\n" ((m.err.splitOn "\n").map clapLine)}

def choose {Δ : List Cap} {S T A : Type} :
    PosixMachine Δ S A ⊕ PosixMachine Δ T A → PosixMachine Δ (S ⊕ T) A
  | .inl m => ⟨.inl m.init, fun
    | .inl s => (Sum.map Sum.inl id) <$> m.step s
    | .inr _ => pure (.inl (.inl m.init))⟩
  | .inr m => ⟨.inr m.init, fun
    | .inr t => (Sum.map Sum.inr id) <$> m.step t
    | .inl _ => pure (.inl (.inr m.init))⟩

end Melody.Console

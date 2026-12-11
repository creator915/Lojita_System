import Melody.Types
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.BufferState
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
namespace Melody.Action

open LojitaCtx.Posix LojitaCtx.Io Melody.Types

private def hIo : .fdIoCap ∈ CoreCaps := .head _
private def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
private def hTty : .ttyCap ∈ CoreCaps := .tail _ (.tail _ (.head _))
private def hEnv : .envCap ∈ CoreCaps :=
  .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

private def bytes (s : String) : Bytes := s.toUTF8.data.toList

/-- Replies own the complete text of both streams (including any line endings). -/
def reply (m : Reply) : PosixMachine CoreCaps (WriteProgress ⊕ WriteProgress) UInt32 :=
  let out := writeAll hIo { fd := 1, remaining := bytes m.out }
  let err := writeAll hIo { fd := 2, remaining := bytes m.err }
  (out.andThen err).map fun _ => m.code

private def paint (enabled : Bool) (code text : String) : String :=
  if !enabled then text else
    let start := "\x1b[" ++ code ++ "m"
    let stop := "\x1b[0m"
    start ++ text.replace stop (stop ++ start) ++ stop

private def diagnostic (color : Bool) (rc : UInt32) (text : String) : Reply :=
  { err := paint color "91" ("Error: " ++ text) ++ "\n", code := rc }

private def matchReply (color : Bool) (label : String) : Except String Bool → Reply
  | .error e => diagnostic color 65 e
  | .ok yes =>
    let status := if yes then paint color "92" "matched" else paint color "91" "did not match"
    { out := label ++ " " ++ status ++ "\n" }

private def helpText (styled : Bool) : String :=
  let bold := paint styled "1"
  let title := fun s => if styled then "\x1b[1m\x1b[4m" ++ s ++ "\x1b[0m" else s
  String.join [
    "A CLI wrapping the Melody language compiler\n\n",
    title "Usage:", " ", bold "melody_cli", " [OPTIONS] [INPUT_FILE_PATH]\n\n",
    title "Arguments:", "\n  [INPUT_FILE_PATH]  Read from a file\n",
    "                     Use '-' and or pipe input to read from stdin\n\n",
    title "Options:", "\n  ", bold "-o", ", ", bold "--output",
    " <OUTPUT_FILE_PATH>           Write to a file\n  ", bold "-n", ", ", bold "--no-color",
    "                            Print output with no color\n  ", bold "-r", ", ", bold "--repl",
    "                                Start the Melody REPL\n      ", bold "--generate-completions",
    " <completions>  Outputs completions for the selected shell\n",
    "                                            To use, write the output to the appropriate location for your shell\n  ",
    bold "-t", ", ", bold "--test",
    " <test>                         Test the compiled regex against a string\n  ",
    bold "-f", ", ", bold "--test-file",
    " <test-file>               Test the compiled regex against the contents of a file\n  ",
    bold "-h", ", ", bold "--help", "                                Print help\n  ",
    bold "-V", ", ", bold "--version", "                             Print version\n"
  ]

private def noInput (color helpColor : Bool) : Reply :=
  let hint := "No input file supplied and no input piped\nTry adding a path argument: 'melody ./file.mdy'"
  { out := paint color "94" hint ++ "\n\n" ++ helpText helpColor, code := 66 }

-- The command's text and the usage printer have distinct color policies.
private def colorModes (env : List (Bytes × Bytes)) (outTty noColor : Bool) : Bool × Bool :=
  let get := fun name : String => (env.find? fun e => e.1 == bytes name).map Prod.snd
  let zero := bytes "0"
  let no := get "NO_COLOR"
  let force := get "CLICOLOR_FORCE"
  let cli := get "CLICOLOR"
  let forceColor := force.any (· != zero)
  let color := !noColor && (forceColor || (outTty && no.isNone && cli != some zero))
  let cliCap := match cli with
    | some v => v != zero
    | none => get "TERM" != some (bytes "dumb") || (get "CI").isSome
  let help := !(no.any (!·.isEmpty)) && (force.any (!·.isEmpty) || (outTty && cliCap))
  (color, help)

private def isTty (fd : Fd) : FreeSys CoreCaps Bool := do
  match ← FreeSys.call (PolyOp.getAttr (.isatty fd)).toSys hTty with
  | .ok b => return b
  | _ => return false

private def readText : Ret Bytes → Option String
  | .ok bs => String.fromUTF8? bs.toByteArray
  | _ => none

private abbrev FileRead := Option (Fd × ReadProgress)
private abbrev FileWrite := Option (Fd × WriteProgress)

inductive FileUse where
  | source
  | subject (regex : String)

inductive Stage where
  | start
  | fromStdin (color : Bool) (s : ReadProgress)
  | fromFile (use : FileUse) (path : String) (color : Bool) (s : FileRead)
  | toFile (path : String) (data : Bytes) (color : Bool) (s : FileWrite)

private abbrev Next := Stage ⊕ Reply

private def beginAction (opts : Options) : FreeSys CoreCaps Next := do
  let outTty ← isTty 1
  let env ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
  let (color, helpColor) := colorModes (match env with | .ok es => es | _ => []) outTty opts.noColor
  if let some path := opts.input.filter (· != "-") then
    return .inl (.fromFile .source path color none)
  else if ← isTty 0 then
    return .inr (noInput color helpColor)
  else
    return .inl (.fromStdin color (.ready { fd := 0 }))

private def compiled (test : String → String → Except String Bool) (opts : Options)
    (color : Bool) : Except String String → Next
  | .error e => .inr (diagnostic color 65 e)
  | .ok regex =>
    match opts.test, opts.testFile, opts.output with
    | some t, _, _ =>
      let preview := if t.length > 10 then (t.take 10).toString ++ "..." else t
      .inr (matchReply color ("'" ++ preview ++ "'") (test regex t))
    | _, some path, _ => .inl (.fromFile (.subject regex) path color none)
    | _, _, some path => .inl (.toFile path (bytes regex) color none)
    | _, _, _ => .inr { out := paint color "94" regex ++ "\n" }

/-- Advance only the selected descriptor machine; its intermediate state persists
    across reads/writes and the continuation only runs at completion. -/
private def tick {S A : Type} (machine : PosixMachine CoreCaps S A) (s : S)
    (again : S → Stage) (finish : A → Next) : FreeSys CoreCaps Next := do
  match ← machine.step s with
  | .inl s' => return .inl (again s')
  | .inr a => return finish a

private def stepAction (compile : String → Except String String)
    (test : String → String → Except String Bool) (opts : Options) : Stage → FreeSys CoreCaps Next
  | .start => beginAction opts
  | .fromStdin color s =>
    tick (readAll hIo { fd := 0 }) s (.fromStdin color) fun (r, _) =>
      match readText r with
      | some text => compiled test opts color (compile text)
      | none => .inr (diagnostic color 65 "unable to read stdin")
  | .fromFile use path color s =>
    tick (FsLib.readFileAll hIo hFs (bytes path)) s (.fromFile use path color) fun r =>
      match readText r with
      | none =>
        let rc := match use with | .source => 65 | .subject _ => 74
        .inr (diagnostic color rc ("unable read file at path " ++ path))
      | some text =>
        match use with
        | .source => compiled test opts color (compile text)
        | .subject regex => .inr (matchReply color path (test regex text))
  | .toFile path data color s =>
    tick (FsLib.writeFileTrunc hIo hFs (bytes path) data) s (.toFile path data color) fun
      | .ok _ => .inr {}
      | _ => .inr (diagnostic color 74 path)

def run (compile : String → Except String String)
    (test : String → String → Except String Bool) (opts : Options) :=
  let action : PosixMachine CoreCaps Stage Reply := ⟨.start, stepAction compile test opts⟩
  action.bind reply

end Melody.Action

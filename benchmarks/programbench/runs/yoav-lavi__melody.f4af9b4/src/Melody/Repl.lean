import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Posix.Program
import LojitaCtx.Io.BufferState
import LojitaCtx.Io.Buf
namespace Melody.Repl

open LojitaCtx.Posix LojitaCtx.Io

private def hIo : .fdIoCap ∈ CoreCaps := .head _
private def hTty : .ttyCap ∈ CoreCaps := .tail _ (.tail _ (.head _))
private def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

private def bytes (s : String) : Bytes := s.toUTF8.data.toList

private def colored (interactive : Bool) (env : List (Bytes × Bytes)) : Bool :=
  let getVar := fun (k : String) => (env.find? (fun e => e.1 == bytes k)).map Prod.snd
  let forced := (getVar "CLICOLOR_FORCE").any (· != bytes "0")
  forced || (interactive && (getVar "NO_COLOR").isNone && getVar "CLICOLOR" != some (bytes "0"))

private def paint (on : Bool) (code s : String) : String :=
  if on then
    let start := "\x1b[" ++ code ++ "m"
    let stop := "\x1b[0m"
    start ++ s.replace stop (stop ++ start) ++ stop
  else s

private def green (on : Bool) := paint on "92"
private def blue (on : Bool) := paint on "94"
private def red (on : Bool) := paint on "91"
private def prompt (on : Bool) := blue on "~ "

private def commands : List (String × String) := [
  (":u, :undo", "undo the latest line"),
  (":r, :redo", "redo the latest undo"),
  (":c, :clear", "clear all REPL history and previous input"),
  (":s, :source", "print all previously entered lines"),
  (":e, :exit", "exit the REPL")
]

private def banner (on : Bool) : String :=
  green on "Melody REPL v0.20.0" ++ "\n\n" ++ green on "Commands:" ++ "\n\n" ++
  String.join (commands.map fun (key, descr) =>
    "- " ++ blue on key ++ " - " ++ green on descr ++ "\n") ++ "\n" ++ prompt on

-- The command discriminator sees leading whitespace; only trailing whitespace
-- (including the line terminator) is stripped from the stored source line.
private def white (c : Char) : Bool :=
  let n := c.toNat
  (9 ≤ n && n ≤ 13) || n == 32 || n == 0x85 || n == 0xa0 || n == 0x1680 ||
  (0x2000 ≤ n && n ≤ 0x200a) || n == 0x2028 || n == 0x2029 || n == 0x202f ||
  n == 0x205f || n == 0x3000

private def lineText (raw : String) : String :=
  String.ofList ((raw.toList.reverse.dropWhile white).reverse)

-- A zipper. The most recently accepted line and the next redo are at the heads.
structure History where
  past : List String := []
  future : List String := []

private def sourceOf (past : List String) : String := String.intercalate "\n" past.reverse

private def showSource (on : Bool) (past : List String) : String :=
  if past.isEmpty then red on "no lines to print\n"
  else
    green on "source" ++ "\n" ++ String.join (past.reverse.zipIdx.map fun (line, i) =>
      paint on "2" (toString (i+1)) ++ " " ++ blue on line ++ "\n")

private def showResult (on : Bool) : Except String String → String
  | .ok regex => blue on regex ++ "\n"
  | .error e => red on ("Error: " ++ e) ++ "\n"

private inductive Response where
  | again (h : History) (message : String)
  | exit

private def respond (compile : String → Except String String) (on : Bool)
    (h : History) (raw : String) : Response :=
  let line := lineText raw
  let changed := fun (label : String) (h' : History) =>
    Response.again h' (green on label ++ "\n" ++
      (if h'.past.isEmpty then "" else showResult on (compile (sourceOf h'.past))))
  match line with
  | ":u" | ":undo" =>
    match h.past with
    | [] => .again h (red on "nothing to undo\n")
    | s :: rest => changed "undo" ⟨rest, s :: h.future⟩
  | ":r" | ":redo" =>
    match h.future with
    | [] => .again h (red on "nothing to redo\n")
    | s :: rest => changed "redo" ⟨s :: h.past, rest⟩
  | ":c" | ":clear" => .again {} (green on "clear" ++ "\n")
  | ":s" | ":source" => .again h (showSource on h.past)
  | ":e" | ":exit" => .exit
  | _ =>
    if line.startsWith ":" then
      .again h (red on "Error:" ++ " " ++ red on "unrecognized command" ++ " " ++
        blue on ("\"" ++ line ++ "\"") ++ "\n")
    else
      let past := if line.isEmpty then h.past else line :: h.past
      let result := compile (sourceOf past)
      let h' := match result with
        | .ok _ => if line.isEmpty then h else { past := past }
        | .error _ => h
      .again h' (showResult on result)

inductive AfterWrite where
  | finish (status : UInt32)
  | nextLine (colors : Bool) (history : History) (reader : BufReader)

inductive State where
  | startup
  | writing (p : WriteProgress) (after : AfterWrite)
  | reading (colors : Bool) (history : History) (p : ReadProgress)

private def send (fd : Fd) (msg : String) (after : AfterWrite) : State :=
  .writing (.ready { fd, remaining := bytes msg }) after

private def tty (fd : Fd) : FreeSys CoreCaps Bool := do
  let r ← FreeSys.call (PolyOp.getAttr (.isatty fd)).toSys hTty
  return match r with | .ok b => b | _ => false

private def start (noColor : Bool) : FreeSys CoreCaps State := do
  let inputTty ← tty 0
  let outputTty ← tty 1
  let interactive := inputTty && outputTty
  let on ← if noColor then pure false else do
    let env ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
    pure (colored interactive (match env with | .ok v => v | _ => []))
  if !interactive then
    return send 2 (red on "Error: repl argument supplied with piped input or output" ++ "\n") (.finish 64)
  return send 1 (banner on) (.nextLine on {} { fd := 0 })

private def acceptLine (compile : String → Except String String) (on : Bool)
    (h : History) (r : BufReader) (line : String) : State :=
  match respond compile on h line with
  | .exit => send 1 (green on "exit" ++ "\n") (.finish 0)
  | .again h' msg =>
    -- A zero-byte read can be a single canonical VEOF record on a tty.
    -- Do not latch it as permanent EOF for the next prompt.
    send 1 (msg ++ "\n" ++ prompt on) (.nextLine on h' { r with eof := false })

private def step (compile : String → Except String String) (noColor : Bool) :
    State → FreeSys CoreCaps (State ⊕ UInt32)
  | .startup => do return .inl (← start noColor)
  | .writing p after =>
    match writeStep hIo p with
    | .ask op cap next => .step op cap fun reply => .pure (.inl (.writing (next reply) after))
    | .done (.ok (), _) =>
      match after with
      | .finish n => .pure (.inr n)
      | .nextLine on h r => .pure (.inl (.reading on h (.ready r)))
    | .done _ => .pure (.inr 1)
  | .reading on h p =>
    match readStep hIo .line p with
    | .ask op cap next => .step op cap fun reply => .pure (.inl (.reading on h (next reply)))
    | .done (.ok record, r) =>
      match String.fromUTF8? ((record.getD []).toByteArray) with
      | some line => .pure (.inl (acceptLine compile on h r line))
      | none => .pure (.inr 1)
    | .done _ => .pure (.inr 1)

def app (compile : String → Except String String) (noColor : Bool) :
    PosixMachine CoreCaps State UInt32 :=
  { init := .startup, step := step compile noColor }

end Melody.Repl

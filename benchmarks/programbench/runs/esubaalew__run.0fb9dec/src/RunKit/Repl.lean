import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import RunKit.Types
import RunKit.Cli
import RunKit.Detect
import RunKit.Host
import RunKit.Capture
import RunKit.Editor
import RunKit.Sessions
namespace RunKit.Repl
open LojitaCtx.Posix RunKit.Types RunKit.Host

private def banner := "run universal REPL. Type :help for commands.\n"

private def commands :=
  "Commands:\n" ++
  "  :help                 Show this help message\n" ++
  "  :languages            List available languages\n" ++
  "  :lang <id>            Switch to language <id>\n" ++
  "  :detect on|off        Enable or disable auto language detection\n" ++
  "  :reset                Reset the current language session\n" ++
  "  :load <path>          Execute a file in the current language\n" ++
  "  :exit, :quit          Leave the REPL\n" ++
  "Any language id or alias works as a shortcut, e.g. :py, :cpp, :csharp, :php.\n"

structure State where
  lang : String
  detect : Bool
  history : RunKit.Editor.History
  work : RunKit.Sessions.Store := []
  pending : List String := []

private def prompt (st : State) :=
  if st.pending.isEmpty then st.lang ++ ">>> " else "... "

private inductive Event where
  | reply (s : String)
  | eof
  | reset
  | load (path : String)
  | eval (notice code : String)
  | stop (err : String)

private def switchTo (st : State) (lang : String) : State × Event :=
  if lang == st.lang then (st, .reply ("already using " ++ lang ++ "\n"))
  else ({st with lang}, .reply ("switched to " ++ lang ++ "\n"))

private def autoText (on : Bool) := if on then "enabled\n" else "disabled\n"

private def command (st : State) (raw : String) : State × Event := Id.run do
  let ws := ((raw.dropWhile (· == ':')).toString.toList.splitOnP textSpace).filter (!·.isEmpty)
  let key :: args := ws.map String.ofList | return (st, .reply "")
  let arg := args.headD ""
  match key with
  | "quit" | "exit" => return (st, .stop "")
  | "help" => return (st, .reply commands)
  | "languages" => return (st, .reply ("available languages: " ++ RunKit.Cli.available ++ "\n"))
  | "lang" =>
    if arg.isEmpty then return (st, .reply "usage: :lang <language>\n")
    match RunKit.Detect.canonical arg with
    | some name => return switchTo st name
    | none => return (st, .stop ("Error: language '" ++ arg.toLower ++ "' not supported. Available: " ++
                           RunKit.Cli.available ++ "\n"))
  | "reset" => return (st, .reset)
  | "load" =>
    if arg.isEmpty then return (st, .reply "usage: :load <path>\n")
    return (st, .load arg)
  | "detect" =>
    let change := fun (b : Bool) =>
      ({st with detect := b}, Event.reply ("auto-detect " ++ autoText b))
    match arg with
    | "" => return (st, .reply ("auto-detect is " ++ autoText st.detect))
    | "on" => return change true
    | "off" => return change false
    | "toggle" => return change (!st.detect)
    | _ => return (st, .reply "usage: :detect <on|off|toggle>\n")
  | _ =>
    match RunKit.Detect.canonical key with
    | some lang => return switchTo st lang
    | none => return (st, .reply ("unknown command: :" ++ key ++ ". Type :help for help.\n"))

private def unbalanced (s : String) : Bool := Id.run do
  let mut depth := 0
  let mut q := none
  let mut escaped := false
  for c in s.toList do
    if escaped then escaped := false
    else if c == '\\' then escaped := true
    else if let some delim := q then
      if c == delim then q := none
    else if c == '"' || c == '\'' || c == '`' then q := some c
    else if ['(', '[', '{'].contains c then depth := depth + 1
    else if [')', ']', '}'].contains c then depth := depth - 1
  return depth > 0

private def ingest (st : State) (line : Option String) : State × Event := Id.run do
  let some raw := line | return (st, .eof)
  let trimmed := trimName raw
  if st.pending.isEmpty then
    if trimmed.isEmpty then return (st, .reply "")
    if trimmed.startsWith ":" then
      return command {st with history := RunKit.Editor.record st.history trimmed} trimmed
  let lines := raw :: st.pending
  let code := String.intercalate "\n" lines.reverse
  let block := st.lang == "python" && (trimName (lines.getLast?.getD "")).endsWith ":"
  if unbalanced code || (block && !trimmed.isEmpty) then
    return ({st with pending := lines}, .reply "")
  let code := code.trimAsciiEnd.toString
  let st := {st with pending := [], history := RunKit.Editor.record st.history code}
  let lang := if st.detect then (RunKit.Detect.detectHint code).getD st.lang else st.lang
  let notice := if st.lang == lang then "" else
    "[auto-detect] switching " ++ st.lang ++ " → " ++ lang ++ "\n"
  return ({st with lang}, .eval notice code)

private abbrev EndState := State × UInt32
private abbrev Feedback := State ⊕ EndState

private def report (st : State) (result : Except String String) :=
  match result with
  | .ok out => (message 0 out "").map fun _ => (Sum.inl st : Feedback)
  | .error err => (message 1 "" err).map fun _ => Sum.inr (st,1)

private def handle (dirs : List String) (ev : State × Event) :=
  let (st, event) := ev
  route <| match event with
  | .eval notice code =>
    .inl <| (message 0 notice "").andThen <|
      (RunKit.Sessions.submit dirs st.work st.lang code).bind fun (work, res) =>
        report {st with work} res
  | e => .inr <| route <| match e with
    | .load path => .inl <| (RunKit.Sessions.load dirs st.lang path).bind (report st)
    | other => .inr <| route <| match other with
      | .reset => .inl <| (RunKit.Sessions.reset st.work st.lang).bind fun work =>
        report {st with work} (.ok ("session for '" ++ st.lang ++ "' reset\n"))
      | .reply msg => .inr (report st (.ok msg))
      | .stop msg => .inr <| (message 0 "" msg).map fun _ => .inr (st, if msg.isEmpty then 0 else 1)
      | .eof => .inr <| (message 0 "bye\n" "").map fun _ => .inr (st, 0)
      | _ => .inr (report st (.ok ""))

def repl (dirs : List String) (lang : Option String) (noDetect : Bool) :=
  (message 0 banner "").andThen <|
    RunKit.Editor.loadHistory.bind fun history =>
      let initial : State := {lang := lang.getD "python", detect := lang.isNone && !noDetect, history}
      let interaction := RunKit.Capture.cycle (R := EndState) initial fun st =>
        (RunKit.Editor.readLine st.history (prompt st)).bind fun line => handle dirs (ingest st line)
      interaction.bind fun (st, rc) =>
        (RunKit.Sessions.release st.work).andThen <|
          (RunKit.Editor.saveHistory (if rc == 0 then st.history else {})).map fun _ => rc

end RunKit.Repl

import Ag.Types
import Std.Data.HashMap
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Tty
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
namespace Ag.Session
open Ag.Types LojitaCtx.Posix LojitaCtx.Io

abbrev Render := Opts → List Found → Reply

private def hIo : .fdIoCap ∈ CoreCaps := .head _
private def hTty : .ttyCap ∈ CoreCaps := .tail _ (.tail _ (.head _))
private def hEnv : .envCap ∈ CoreCaps :=
  .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

private def enterScreen := "\x1b[?1049h\x1b[2J\x1b[1;1H"
private def leaveScreen := "\x1b[?1049l"
private def queryBg := "\x1b]11;?\x07\x1b[5n"
private def searchPrompt := "Next[enter], Quit[q], Edit[e]"
private def fixPrompt := "Accept? [y]es/[↵], [n]o, [a]ll, [q]uit, [e]dit"
private def quitMessage :=
  "\x1b[33mWarning:\x1b[0m \x1b[1mInteractive editing exited.\x1b[0m\n\x1b[34mHelp:\x1b[0m Your accepted edit has been saved.\n\n"

private def editorError :=
  "\x1b[31mError:\x1b[0m \x1b[1mCannot open file in editor.\x1b[0m\n" ++
  "\x1b[34mHelp:\x1b[0m Please check if the editor is installed and the EDITOR environment variable is correctly set.\n" ++
  "\x1b[1;2mSee also:\x1b[0m \x1b]8;;https://ast-grep.github.io/reference/cli.html\x1b\\" ++
  "\x1b[3;36mhttps://ast-grep.github.io/reference/cli.html\x1b[0m\x1b]8;;\x1b\\\n\n" ++
  "\x1b[31m✖\x1b[0m Caused by\n\x1b[31m╰▻\x1b[0m No such file or directory (os error 2)\n\n"

private def previewOpts (o : Opts) : Opts :=
  {o with kv := ("colorfgbg","1") :: o.kv.filter (fun p => p.1 != "update-all" && p.1 != "interactive")}

private def fixPage (f : Found) := f.hits.any (fun h => h.replacement.isSome)
private def prompt (f : Found) := if fixPage f then fixPrompt else searchPrompt

-- Stable buckets retain the scanner's order and keep original document coordinates.
private def buckets {α : Type} (key : α → String) (xs : List α) : List (List α) := Id.run do
  let mut m : Std.HashMap String (List α) := {}
  let mut ks : List String := []
  for x in xs do
    let k := key x
    if !m.contains k then ks := k :: ks
    m := m.insert k (x :: m.getD k [])
  return ks.reverse.map (fun k => (m.getD k []).reverse)

private def byDocument (fs : List Found) : List Found :=
  (buckets (fun (f : Found) => f.doc.path) fs).filterMap fun
    | [] => none
    | f :: rest => some {f with hits := f.hits ++ rest.flatMap Found.hits}

private def pages (fs : List Found) : List Found :=
  (byDocument fs).flatMap fun f =>
    let plain := buckets (fun (h : Hit) => h.ruleId.getD "") (f.hits.filter (fun h => h.replacement.isNone))
    let fixes := (f.hits.filter (fun h => h.replacement.isSome)).mergeSort (fun a b => a.span.lo ≤ b.span.lo)
    fixes.map (fun h => {f with hits := [h]}) ++ plain.map (fun hs => {f with hits := hs})

-- File ordering is fixed by pages, so adjacent accepted hits share the original buffer.
private def acceptedFiles (rev : List Found) : List Found :=
  rev.foldl (fun acc f => match acc with
    | g :: gs => if f.doc.path == g.doc.path then {g with hits := f.hits ++ g.hits} :: gs else f :: acc
    | [] => [f]) []

inductive Ending where
  | complete | quit | unattached (fix : Bool) | noEditor | ioError

inductive KeyMode where
  | ordinary | escape | sequence | osc | oscEscape

structure Cursor where
  todo : List Found
  acceptedRev : List Found := []
  attrs : Option Termios := none
  autoFix : Bool := false
  keyMode : KeyMode := .ordinary

inductive Phase where
  | show | key | finish (reason : Ending)

inductive State where
  | boot
  | active (c : Cursor) (p : Phase)
  | writing (c : Cursor) (p : Phase) (w : WriteProgress)

private def emit (s : String) (c : Cursor) (p : Phase) : State :=
  .writing c p (writeAll hIo { fd := 1, remaining := s.toUTF8.data.toList }).init

private def acceptPage (f : Found) (rest : List Found) (c : Cursor) : Cursor :=
  let hi := ((f.hits.head?).getD default).span.hi
  let todo := rest.dropWhile (fun g => g.doc.path == f.doc.path && fixPage g && ((g.hits.head?).getD default).span.lo < hi)
  {c with todo := todo, acceptedRev := f :: c.acceptedRev}

private def onKey (k : UInt8) (f : Found) (next : List Found) (c : Cursor) : State :=
  let enter := k == 10 || k == 13
  let advance := {c with todo := next}
  if k == 113 || k == 3 then emit leaveScreen c (.finish .quit)
  else if k == 101 then emit leaveScreen c (.finish .noEditor)
  else if fixPage f && (enter || k == 121 || k == 97) then
    emit leaveScreen {acceptPage f next c with autoFix := k == 97} .show
  else if (!fixPage f && enter) || (fixPage f && k == 110) then
    emit leaveScreen advance .show
  else emit ("Unrecognized command, try again?\n" ++ prompt f) c .key

-- Function keys and terminal responses (including OSC 11 and DSR) are not
-- answers to a confirmation prompt, even if their payload contains 'a' or 'y'.
private def readKey (k : UInt8) (f : Found) (rest : List Found) (c : Cursor) : State :=
  let wait (m : KeyMode) := State.active {c with keyMode := m} .key
  let key := fun _ : Unit => onKey k f rest {c with keyMode := .ordinary}
  if k == 3 then key () else
  match c.keyMode with
  | .ordinary =>
    if k == 27 then wait .escape else if 128 ≤ k && k < 192 then wait .ordinary else key ()
  | .escape =>
    if k == 91 || k == 79 then wait .sequence else if k == 93 then wait .osc
    else if k == 27 then wait .escape else key ()
  | .sequence => if 64 ≤ k && k ≤ 126 then wait .ordinary else wait .sequence
  | .osc => if k == 7 then wait .ordinary else if k == 27 then wait .oscEscape else wait .osc
  | .oscEscape => if k == 92 || k == 7 then wait .ordinary else wait .osc

private def finishReply (o : Opts) (files : List Found) (render : Render)
    (c : Cursor) (reason : Ending) : FreeSys CoreCaps Reply := do
  let po := previewOpts o
  let applied := if c.acceptedRev.isEmpty then ({} : Reply) else
    render {po with kv := ("update-all","") :: po.kv} (acceptedFiles c.acceptedRev)
  match reason with
  | .quit => return {applied with out := "", err := quitMessage, code := 0}
  | .unattached fix =>
    let pid ← FreeSys.call (PolyOp.getAttr .sysInfo).toSys hEnv
    let n := match pid with | .ok info => info.pid | _ => 1
    let detail := if fix then "44:54:\nError happened during prompt" else "52:50:\ncannot fail"
    return {applied with code := 101, out := "", err := "\nthread 'main' (" ++ toString n ++
      ") panicked at crates/cli/src/print/interactive_print.rs:" ++ detail ++
      ": No such device or address (os error 6)\nnote: run with \x60RUST_BACKTRACE=1\x60 environment variable to display a backtrace\n"}
  | .noEditor => return {applied with out := "", err := editorError, code := 126}
  | .ioError => return {applied with out := "", err := "Interactive terminal I/O failed.\n", code := 1}
  | .complete =>
    let diagFiles := (pages files).filter (fun f => !fixPage f)
    let diag := if o.cmd == "scan" && !diagFiles.isEmpty then render po diagFiles else ({} : Reply)
    return {applied with out := applied.out, err := applied.err ++ diag.err, code := max applied.code diag.code}

private def step (o : Opts) (files : List Found) (render : Render) :
    State → FreeSys CoreCaps (State ⊕ Reply)
  | .boot => do
    let todo := pages files
    if todo.isEmpty || o.has "update-all" then return .inr (render o files)
    let r ← FreeSys.call (PolyOp.getAttr (.ttyAttr 0)).toSys hTty
    let saved ← (do
      let .ok t := r | return none
      let a := {t with icanon := false, echo := false, isig := false, vmin := 1, vtime := 0}
      let .ok _ ← FreeSys.call (PolyOp.setAttr (.ttyAttr 0 .now a)).toSys hTty | return none
      return some t : FreeSys CoreCaps (Option Termios))
    let c := {todo := todo, attrs := saved : Cursor}
    let probe := render o (todo.take 1)
    return .inl (if saved.isSome && (probe.out.startsWith queryBg || probe.err.startsWith queryBg) then emit queryBg c .show else .active c .show)
  | .active c (.finish reason) => do
    if let some t := c.attrs then
      match ← FreeSys.call (PolyOp.setAttr (.ttyAttr 0 .now t)).toSys hTty with
      | .err .EINTR => return .inl (.active c (.finish reason))
      | .ok _ => pure ()
      | _ => return .inr (← finishReply o files render c .ioError)
    return .inr (← finishReply o files render c reason)
  | .active c .show =>
    match c.todo with
    | [] => return .inl (.active c (.finish .complete))
    | f :: next =>
      if c.autoFix then
        let c' := if fixPage f then acceptPage f next c else {c with todo := next}
        return .inl (.active c' .show)
      else
        let body := (render (previewOpts o) [f]).out
        return .inl (emit (enterScreen ++ body ++ prompt f) c .key)
  | .active c .key => do
    let f :: next := c.todo | return .inl (.active c (.finish .complete))
    if c.attrs.isNone then return .inl (.active c (.finish (.unattached (fixPage f))))
    match ← FreeSys.call (PolyOp.observe (.stream 0 1 none)).toSys hIo with
    | .ok bs =>
      if bs.size == 0 then return .inl (emit leaveScreen c (.finish .quit))
      else return .inl (readKey (bs.get! 0) f next c)
    | .err .EINTR => return .inl (.active c .key)
    | _ => return .inl (emit leaveScreen c (.finish .ioError))
  | .writing c p w => do
    let m := writeAll hIo {fd := 1, remaining := []}
    match ← m.step w with
    | .inl w' => return .inl (.writing c p w')
    | .inr (.ok _, _) => return .inl (.active c p)
    | .inr _ => return .inl (.active c (.finish .ioError))

def session (o : Opts) (files : List Found) (render : Opts → List Found → Reply) :
    PosixMachine CoreCaps State Reply := ⟨.boot, step o files render⟩

end Ag.Session

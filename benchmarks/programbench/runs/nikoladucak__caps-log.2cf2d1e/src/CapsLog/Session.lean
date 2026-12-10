import CapsLog.Types
import CapsLog.Runtime
import CapsLog.Storage
import CapsLog.Editing
import LojitaCtx.Posix.Tty
namespace CapsLog.Session
open CapsLog.Types CapsLog.Runtime CapsLog.Storage

-- Boundary between the year/menu interaction and its terminal interpreter.
structure Front where
  beginScreen : Job (Option LojitaCtx.Posix.Termios)
  endScreen : Option LojitaCtx.Posix.Termios → Job Unit
  size : Job (Nat × Nat)
  display : Option LojitaCtx.Posix.Termios → String → Job Unit
  key : Job (Option String)
  render : Config → List Entry → List Scratch → Screen → Nat → Nat → String
  handle : Config → List Entry → List Scratch → Screen → String → Screen × Action
  editor : Env → String → Job Unit

structure Browser (K : Type) where
  journal : Journal K
  screen : Screen
  deleting : Option Page := none

def afterChange {K : Type} (c : Cipher K) (dir : String) (parse : String → Option Date)
    (b : Browser K) (outcome : Except String Unit) : Job (Browser K) := letI := workMonad; do
  let j ← Editing.refresh c dir parse b.journal
  let n := (noteEntries j.pages).length
  let msg := match outcome with | .ok _ => "" | .error e => e
  let sc := {b.screen with message := msg, scratchIdx := min b.screen.scratchIdx n}
  return {b with journal := j, screen := sc, deleting := none}

def cycle {K : Type} (v : Front) (c : Cipher K) (env : Env) (cfg : Config)
    (parse : String → Option Date) (fmt : Date → String) (tty : Option LojitaCtx.Posix.Termios)
    (b : Browser K) : Job (Browser K ⊕ Unit) := letI := workMonad; do
  let entries := logEntries b.journal.pages
  let notes := noteEntries b.journal.pages
  let (cols,rows) ← v.size
  v.display tty (v.render cfg entries notes b.screen cols rows)
  let some key ← v.key | return .inr ()
  if let some p := b.deleting then
    if key == "ctrl-c" then return .inr ()
    if key == "y" || key == "Y" then
      return .inl (← afterChange c cfg.dir parse b (← attempt (Editing.erase cfg.dir p)))
    else if key == "resize" then return .inl b
    else return .inl {b with screen := {b.screen with message := ""}, deleting := none}
  let (sc,action) := v.handle cfg entries notes {b.screen with message := ""} key
  let b' := {b with screen := sc}
  match action with
  | .quit => return .inr ()
  | .erase =>
    match selectedPage b.journal.pages sc with
    | some p => return .inl {b' with deleting := some p, screen := {sc with message := "Delete " ++ p.name ++ "? [y/N]"}}
    | none => return .inl b'
  | .edit =>
    if tty.isNone && (getEnv env "EDITOR").isEmpty then
      return .inl {b' with screen := {sc with message := "Set EDITOR to edit without a terminal"}}
    if tty.isSome then v.endScreen tty
    let r ← attempt (Editing.edit c env cfg parse fmt (v.editor env) b.journal sc)
    if tty.isSome then
      let _ ← v.beginScreen
    return .inl (← afterChange c cfg.dir parse b' r)
  | .redraw =>
    if key == "r" then return .inl (← afterChange c cfg.dir parse b' (.ok ()))
    return .inl b'

def browse {K : Type} (v : Front) (c : Cipher K) (env : Env) (cfg : Config)
    (parse : String → Option Date) (fmt : Date → String) (day : Date) (j : Journal K) :
    Job Unit := letI := workMonad; do
  let tty ← v.beginScreen
  let first : Browser K := {journal := j, screen := {today := day, cursor := day, focus := .sections}}
  finallyJob (loopJob first (cycle v c env cfg parse fmt tty)) (v.endScreen tty)

end CapsLog.Session

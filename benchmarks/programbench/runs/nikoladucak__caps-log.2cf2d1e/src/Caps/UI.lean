import Caps.Types
import Caps.Runtime
import Caps.Store
import Caps.Zone
import Caps.Term
import Caps.Crypto
import Caps.Git
import Caps.Valid
import Caps.Notice
import Caps.Password
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Tty
namespace Caps.UI
open Caps.Types Caps.Runtime LojitaCtx.Posix

inductive Intent where
  | idle
  | quit
  | edit (day : Date)
  | erase (day : Date)
  | editPad (name : String)
  | erasePad (name : String)

structure Display (S : Type) where
  init : Options → Date → List Entry → Nat → Nat → S
  entries : S → List Entry → Pairs → Pairs → S
  resize : S → Nat → Nat → S
  year : S → Nat
  next : S → String → S
  command : S → String → Intent
  raw : S → String
  startup : String
  frame : Option S → S → String
  cleanup : S → String

structure Services where
  dateAt : Nat → String → Date
  dates : Nat → List Date
  name : String → Date → String
  header : Date → String
  openEditor : Options → String → String → M Unit

structure Screen (S : Type) where
  opts : Options
  day : Date
  state : S
  last : Option S := none
  saved : Option Termios
  rows : Nat
  cols : Nat
  password : Option String := none
  button : Bool := false
  caret : Nat := 0
  priorCaret : Nat := 0
  priorInput : String := ""
  priorButton : Bool := false
  failure : Option String := none
  quit : Bool := false
  remote : Option Caps.Valid.GitOptions := none
  notice : Option String := none
  skipSync : Bool := false
  stopAfter : Bool := false

def decode (o : Options) : Bytes → Bytes :=
  if o.password.isEmpty then id else Caps.Crypto.decrypt o.password

def dateFn (B : Services) (o : Options) : M (Nat → Date) := do
  let tz := lookup o.env "TZ"
  if let some table ← Caps.Zone.load tz then
    return fun sec => B.dateAt (Caps.Zone.localSeconds table sec) "UTC"
  return fun sec => B.dateAt sec (tz.getD "")

def loadData (D : Display S) (B : Services) (o : Options) (s : S) : M S := do
  let y := D.year s
  let es ← Caps.Store.readEntries o y (B.dates y) (B.name o.fmt) (decode o)
  let ps ← Caps.Store.readPadInfo o (decode o)
  let dateAt ← dateFn B o
  return D.entries s es (ps.map fun p => (p.name, p.body)) (ps.map fun p => (p.name, B.name "%y-%m-%d" (dateAt (p.modified / 1000000000))))

def syncStart (D : Display S) (B : Services) (c : Screen S) : M (Screen S) := do
  if let some g := c.remote then
    output (Caps.Notice.draw c.cols c.rows "Pulling from remote..." false)
    if let some msg ← Caps.Git.pull c.opts g then
      return {c with notice := some ("Error pulling from remote:" ++ msg)}
    else return {c with state := ← loadData D B c.opts c.state}
  return c

def launch (D : Display S) (B : Services) (o : Options) (ask : Bool) (remote : Option Caps.Valid.GitOptions := none) : M (Screen S) := do
  let now ← Caps.Term.unixTime
  let dateAt ← dateFn B o
  let day := dateAt now
  let size ← Caps.Term.screenSize
  let init := D.init o day [] size.cols size.rows
  let state ← if ask then pure init else do
    Caps.Store.ensurePads o
    loadData D B o init
  let saved ← Caps.Term.enter
  output D.startup
  let c : Screen S := {opts := o, day, state, saved, cols := size.cols, rows := size.rows,
                       password := if ask then some "" else none, remote}
  if ask then return c else syncStart D B c

def draw (D : Display S) (screen : Screen S) : M Unit := do
  if let some m := screen.notice then
    output (Caps.Notice.draw screen.cols screen.rows m true)
    return ()
  match screen.password with
  | some pw =>
    let bg := D.raw screen.state
    let env := screen.opts.env
    let ct := ((lookup env "COLORTERM").getD "").toLower
    let basic := !((lookup env "TERM").getD "").contains "256" && ct != "truecolor" && ct != "24bit"
    let adjust := if basic then Caps.Password.basicColors else id
    if screen.last.isSome then
      output (adjust (Caps.Password.redrawAt bg screen.cols screen.rows
        screen.priorInput (screen.priorInput.take screen.priorCaret).toString.utf8ByteSize screen.priorButton
        pw (pw.take screen.caret).toString.utf8ByteSize screen.button))
    else if screen.quit && screen.failure.isNone then
      output (Caps.Password.opening bg screen.cols screen.rows)
    else output (adjust (Caps.Password.frame false bg screen.cols screen.rows pw screen.button))
  | none => output (D.frame screen.last screen.state)

def leave (D : Display S) (screen : Screen S) : M Unit := do
  match screen.password with
  | none => output (D.cleanup screen.state)
  | some pw =>
    if screen.quit && screen.last.isNone && screen.failure.isNone then
      output (Caps.Password.openingCleanup (D.raw screen.state) screen.cols screen.rows)
    else output (Caps.Password.cleanupAt screen.cols screen.rows pw (pw.take screen.caret).toString.utf8ByteSize screen.button)
  Caps.Term.restore screen.saved

def editFile (D : Display S) (B : Services) (c : Screen S) (path header : String) : M (Screen S) := do
  if (lookup c.opts.env "EDITOR").isNone then return c
  let reset := "\x1b[?1006l\x1b[?1015l\x1b[?1003l\x1b[?1000l\x1b[?7h\x1b[?1049l\x1b[?25h\x1b[1 q\x00"
  if let some old := c.last then
    output (String.ofList (D.cleanup old).toList.dropLast)
  else output reset
  Caps.Term.restore c.saved
  B.openEditor c.opts path header
  let s ← loadData D B c.opts c.state
  let saved ← Caps.Term.enter
  output D.startup
  return {c with state := s, last := none, saved}

def oneKey (D : Display S) (B : Services) (c : Screen S) (key : String) : M (Screen S) := do
  if c.quit then return c
  if key == "\x03" then return {c with quit := true, skipSync := true}
  if c.notice.isSome then
    if key == "\n" || key == "\r" || key == " " then
      return {c with notice := none, quit := c.stopAfter, last := none, skipSync := c.stopAfter}
    else return c
  if let some pw := c.password then
    if key == "\n" || key == "\r" then
      if pw == "" then return {c with quit := true, skipSync := true, failure := some "Password is required to open encrypted log repository!"}
      let o := {c.opts with password := pw}
      let checked ← try Caps.Store.checkPassword o (Caps.Crypto.valid pw); pure true catch _ => pure false
      if !checked then return {c with quit := true, skipSync := true, failure := some "Invalid password provided!"}
      output "\x1b[H"
      Caps.Store.ensurePads o
      let s ← loadData D B o (D.init o c.day [] c.cols c.rows)
      return ← syncStart D B {c with opts := o, password := none, state := s, last := none}
    if key == "\t" || key == "\x1b[Z" then return {c with button := !c.button}
    if c.button then return c
    let a := (pw.take c.caret).toString
    let b := (pw.drop c.caret).toString
    if key == "\x1b[D" || key == "\x1bOD" then return {c with caret := c.caret-1}
    if key == "\x1b[C" || key == "\x1bOC" then return {c with caret := min pw.length (c.caret+1)}
    if ["\x1b[H","\x1bOH","\x1b[1~","\x01"].contains key then return {c with caret := 0}
    if ["\x1b[F","\x1bOF","\x1b[4~","\x05"].contains key then return {c with caret := pw.length}
    if key == "\x1b[3~" then return {c with password := some (a ++ (b.drop 1).toString)}
    let a' := Caps.Password.editAtEnd a false key
    return {c with password := some (a' ++ b), caret := a'.length}
  let s := D.next c.state key
  let next := {c with state := s}
  let pathOf := fun (d : Date) => joinPath (Caps.Store.yearPath c.opts d.year) (B.name c.opts.fmt d)
  match D.command c.state key with
  | .quit => return {next with quit := true}
  | .edit d => return ← editFile D B next (pathOf d) (B.header d)
  | .editPad n => return ← editFile D B next (joinPath (Caps.Store.padsPath c.opts) n) ""
  | .erase d =>
    removePath (pathOf d)
    return {next with state := ← loadData D B c.opts s}
  | .erasePad n =>
    removePath (joinPath (Caps.Store.padsPath c.opts) n)
    return {next with state := ← loadData D B c.opts s}
  | .idle =>
    if D.year c.state != D.year s then
      return {next with state := ← loadData D B c.opts s}
    return next

def tick (D : Display S) (B : Services) (c : Screen S) : M (Screen S ⊕ UInt32) := do
  let evt ← Caps.Term.pollKeys (if c.last.isNone then 0 else 38)
  let size ← Caps.Term.screenSize
  let changed := size.rows != c.rows || size.cols != c.cols
  let c := if changed then {c with rows := size.rows, cols := size.cols, state := D.resize c.state size.cols size.rows} else c
  let s ← try evt.keys.foldlM (oneKey D B) c catch e =>
    draw D c
    leave D c
    throw e
  let submitted := s.failure.isSome && s.last.isSome
  if !submitted && (s.last.isNone || !evt.keys.isEmpty || (evt.eof && s.password.isNone) || changed || evt.resize || s.quit) then
    draw D s
  if s.quit then
    if !s.skipSync then
      if let some g := s.remote then
        output (Caps.Notice.draw s.cols s.rows "Committing & pushing..." false)
        if let some msg ← Caps.Git.push s.opts g then
          let n := {s with notice := some ("Error pushing to remote:" ++ msg), quit := false, stopAfter := true}
          draw D n
          return .inl n
    let lastView := if submitted then {s with password := some s.priorInput, caret := s.priorCaret, button := s.priorButton} else s
    leave D lastView
    if let some msg := s.failure then throw msg
    return .inr 0
  if evt.eof then Caps.Term.rest 38
  return .inl {s with last := some s.state, priorInput := s.password.getD "", priorButton := s.button, priorCaret := s.caret}

end Caps.UI

import Sloth.Types
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Tty
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Posix.Program
namespace Sloth.Terminal

open Sloth.Types
open LojitaCtx.Posix

private def ioCap : .fdIoCap ∈ CoreCaps := .head _
private def ttyCap : .ttyCap ∈ CoreCaps := .tail _ (.tail _ (.head _))

def notATty : Output :=
  { code := 1, err := "Error: IoError(Os { code: 25, kind: Uncategorized, message: \"Inappropriate ioctl for device\" })\n" }

inductive KeyPrefix where
  | normal | esc | sequence
  deriving Inhabited, BEq

structure View where
  angles : Vec
  key : KeyPrefix := .normal
  spin : Bool := false
  dirty : Bool := true
  quit : Bool := false
  deriving Inhabited

private def pitchBy (s : View) (d : Float) : View :=
  { s with angles := { s.angles with x := s.angles.x + d }, dirty := true }

private def yawBy (s : View) (d : Float) : View :=
  { s with angles := { s.angles with y := s.angles.y + d }, dirty := true }

-- Keep Escape pending across reads: a lone Escape quits, but ESC [ A and
-- ESC O A are keys even if the driver delivered three separate reads.
def keyByte (s : View) (b : UInt8) : View :=
  if s.quit || b == 3 then { s with quit := true } else
  match s.key with
  | .normal =>
    if b == 27 then { s with key := .esc }
    else if b == 113 || b == 81 then { s with quit := true }
    else if b == 32 || b == 115 then { s with spin := !s.spin }
    else s
  | .esc =>
    if b == 91 || b == 79 then { s with key := .sequence }
    else { s with quit := true }
  | .sequence =>
    let doneKey := { s with key := .normal }
    if b == 65 then pitchBy doneKey (-0.1)
    else if b == 66 then pitchBy doneKey 0.1
    else if b == 67 then yawBy doneKey 0.1
    else if b == 68 then yawBy doneKey (-0.1)
    else if b == 27 then { s with key := .esc }
    else if 32 ≤ b && b ≤ 63 then s
    else doneKey

def timeout (s : View) : View :=
  match s.key with
  | .esc => { s with quit := true }
  | .sequence => { s with key := .normal }
  | .normal => if s.spin then yawBy s 0.05 else s

private def getInputAttr := FreeSys.call (PolyOp.getAttr (.ttyAttr 0)).toSys ttyCap
private def getSize := FreeSys.call (PolyOp.getAttr (.ttyWinsize 1)).toSys ttyCap

private def setInputAttr (a : Termios) := FreeSys.call (PolyOp.setAttr (.ttyAttr 0 .now a)).toSys ttyCap

private def viewAttr (a : Termios) : Termios :=
  { a with icanon := false, echo := false, isig := false, icrnl := false,
           opost := false, vmin := 1, vtime := 0 }

private def pollOne (fd : Fd) (events ms : Nat) := FreeSys.call
  (PolyOp.await (.poll [{ fd, events }] (some ms) false)).toSys ioCap

private def readInput := FreeSys.call (PolyOp.observe (.stream 0 256 none)).toSys ioCap
private def writeScreen (bs : ByteArray) : FreeSys CoreCaps (Ret Nat) := FreeSys.call (PolyOp.mutate (.stream 1 bs none)).toSys ioCap

structure Size where
  width : Nat := 80
  height : Nat := 24
  deriving Inhabited, BEq

-- A PTY can have no advertised geometry yet. Keep the last known axis
-- rather than calling the renderer with zero pixels.
def geometry (old : Size) (cols rows : Nat) : Size :=
  { width := if cols == 0 then old.width else cols,
    height := if rows == 0 then old.height else rows }

structure Session where
  saved : Termios
  size : Size
  view : View
  opened : Bool := false

inductive AfterWrite where
  | painted (session : Session)
  | leftScreen (result : Output)

inductive Phase where
  | probe
  | getSaved (size : Size)
  | enable (s : Session)
  | draw (s : Session)
  | poll (s : Session)
  | readKeys (s : Session)
  | resize (s : Session)
  | put (bs : ByteArray) (offset : Nat) (after : AfterWrite)
  | waitWritable (bs : ByteArray) (offset : Nat) (after : AfterWrite)
  | restore (s : Session) (result : Output)

private def problem (why : String) : Output :=
  { code := 1, err := "Error: " ++ why ++ "\n" }

private def osError (op : String) (e : Errno) : Output :=
  if e.code == 25 then notATty
  else problem ("terminal " ++ op ++ " failed (os error " ++ toString e.code ++ ")")

private def blocked (op : String) : Output := problem ("terminal " ++ op ++ " would block")

private def panicOutput (p : Panic) : Output :=
  { code := 101, err := "\nthread 'main' panicked at " ++ p.loc ++ ":\n" ++ p.msg ++
      "\nnote: run with `RUST_BACKTRACE=1` environment variable to display a backtrace\n" }

private def primary (result cleanupError : Output) : Output :=
  if result.code == 0 then cleanupError else result

private def enterScreen : String := "\x1b[?1049h\x1b[?25l"
private def homeClear : String := "\x1b[0m\x1b[H\x1b[2J"
private def leaveScreen : String := "\x1b[0m\x1b[?25h\x1b[?1049l\x1b[?25h"

-- OPOST need not be enabled. Position each new row at column one and
-- omit the last line terminator so a full-height frame does not scroll.
def imageBody (s : String) : String :=
  let lf := s.replace "\r\n" "\n"
  let body := if lf.endsWith "\n" then (lf.dropEnd 1).toString else lf
  body.replace "\n" "\r\n"

abbrev Transition := Phase ⊕ Output

private def updated (s : Session) (v : View) : Transition :=
  if v.quit then .inl (.restore s {})
  else .inl (.resize { s with view := v })

private def painted (k : AfterWrite) : Transition :=
  match k with
  | .painted s => .inl (.poll s)
  | .leftScreen r => .inr r

private def putError (k : AfterWrite) (e : Output) : Transition :=
  match k with
  | .painted s => .inl (.restore s e)
  | .leftScreen r => .inr (primary r e)

private def restored (s : Session) (result : Output) : Transition :=
  if s.opened then .inl (.put leaveScreen.toUTF8 0 (.leftScreen result))
  else .inr result

private def tickMs (s : View) : Nat :=
  if s.key != .normal then 45 else if s.spin then 50 else 200

private def step (frame : Nat → Nat → Vec → Except Panic String) (angles : Vec) :
    Phase → FreeSys CoreCaps Transition
  | .probe => do
    -- Probe stdout first. In particular, redirected stdout never receives
    -- an ANSI escape, and the frame closure is not called on this path.
    match ← getSize with
    | .ok w => return .inl (.getSaved (geometry {} w.cols w.rows))
    | .err e => return if e.code == 4 then .inl .probe else .inr (osError "window size" e)
    | .wouldBlock _ => return .inr (blocked "window size")
  | .getSaved size => do
    match ← getInputAttr with
    | .ok saved =>
      return .inl (.enable { saved, size, view := { angles } })
    | .err e =>
      return if e.code == 4 then .inl (.getSaved size) else .inr (osError "get attributes" e)
    | .wouldBlock _ => return .inr (blocked "get attributes")
  | .enable s => do
    match ← setInputAttr (viewAttr s.saved) with
    | .ok _ => return .inl (.draw s)
    | .err e =>
      if e.code == 4 then return .inl (.enable s)
      return .inl (.restore s (osError "set attributes" e))
    | .wouldBlock _ => return .inl (.restore s (blocked "set attributes"))
  | .draw s =>
    match frame s.size.width s.size.height s.view.angles with
    | .error p => pure (.inl (.restore s (panicOutput p)))
    | .ok img =>
      let leader := if s.opened then homeClear else enterScreen ++ homeClear
      let s := { s with opened := true, view := { s.view with dirty := false } }
      pure (.inl (.put (leader ++ imageBody img).toUTF8 0 (.painted s)))
  | .poll s => do
    match ← pollOne 0 1 (tickMs s.view) with
    | .err e =>
      -- WINCH can interrupt the wait before the next timer tick.
      if e.code == 4 then return .inl (.resize s)
      return .inl (.restore s (osError "poll input" e))
    | .wouldBlock _ => return updated s (timeout s.view)
    | .ok masks =>
      if masks.any (fun mask => (mask &&& 1) != 0) then return .inl (.readKeys s)
      if masks.any (fun mask => (mask &&& 40) != 0) then
        return .inl (.restore s (problem "terminal input is unavailable"))
      if masks.any (fun mask => (mask &&& 16) != 0) then return .inl (.restore s {})
      return updated s (timeout s.view)
  | .readKeys s => do
    match ← readInput with
    | .err e =>
      if e.code == 4 || e.code == 11 then return .inl (.poll s)
      return .inl (.restore s (osError "read" e))
    | .wouldBlock _ => return .inl (.poll s)
    | .ok bs =>
      if bs.size == 0 then return .inl (.restore s {})
      return updated s (bs.data.foldl keyByte s.view)
  | .resize s => do
    match ← getSize with
    | .err e =>
      if e.code == 4 then return .inl (.resize s)
      return .inl (.restore s (osError "window size" e))
    | .wouldBlock _ => return .inl (.restore s (blocked "window size"))
    | .ok w =>
      let newSize := geometry s.size w.cols w.rows
      if newSize != s.size || s.view.dirty then return .inl (.draw { s with size := newSize })
      return .inl (.poll s)
  | .put bs pos k => do
    if pos ≥ bs.size then return painted k
    -- Only retain the original buffer and an offset across short writes.
    let stop := min bs.size (pos + 16384)
    let chunk := if pos == 0 && stop == bs.size then bs else bs.extract pos stop
    match ← writeScreen chunk with
    | .ok n =>
      if n == 0 || n > stop - pos then return putError k (problem "terminal write made invalid progress")
      if pos + n == bs.size then return painted k
      return .inl (.put bs (pos+n) k)
    | .err e =>
      if e.code == 4 then return .inl (.put bs pos k)
      if e.code == 11 then return .inl (.waitWritable bs pos k)
      return putError k (osError "write" e)
    | .wouldBlock _ => return .inl (.waitWritable bs pos k)
  | .waitWritable bs pos k => do
    match ← pollOne 1 4 1000 with
    | .ok masks =>
      if masks.any (fun mask => (mask &&& 4) != 0) then return .inl (.put bs pos k)
      return putError k (problem "terminal output did not become writable")
    | .err e =>
      if e.code == 4 then return .inl (.waitWritable bs pos k)
      return putError k (osError "poll output" e)
    | .wouldBlock _ => return putError k (blocked "poll output")
  | .restore s r => do
    -- Restore the *saved* attributes even on a renderer or write error.
    -- Do this first, so an unwritable output cannot strand input in raw mode.
    match ← setInputAttr s.saved with
    | .ok _ => return restored s r
    | .err e =>
      if e.code == 4 then return .inl (.restore s r)
      return restored s (primary r (osError "restore attributes" e))
    | .wouldBlock _ => return restored s (primary r (blocked "restore attributes"))

-- Input is fd 0; frames are written directly to fd 1. The returned Output
-- is for the caller after cleanup, not a second copy of the displayed frame.
-- Arrows tilt/turn, space or s toggles spin, and q, Escape or Ctrl-C exits.
def run (frame : Nat → Nat → Vec → Except Panic String) (angles : Vec) :
    PosixMachine CoreCaps Phase Output :=
  ⟨.probe, step frame angles⟩

end Sloth.Terminal

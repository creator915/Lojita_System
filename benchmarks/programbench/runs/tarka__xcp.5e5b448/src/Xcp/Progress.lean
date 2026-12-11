import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Tty
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.BufferState
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import Xcp.Types
import Xcp.Platform
namespace Xcp.Progress
open Xcp.Platform

def repeatChar (n : Nat) (c : Char) : String := String.ofList (List.replicate n c)
def blanks (n : Nat) := repeatChar n ' '
def left (n : Nat) (s : String) := blanks (n-s.length) ++ s
def right (n : Nat) (s : String) := s ++ blanks (n-s.length)
def center (n : Nat) (s : String) := right n (blanks ((n-s.length)/2) ++ s)

def units (n : Nat) : String := Id.run do
  if n < 1024 then return toString n ++ " B"
  let mut div := 1024
  for u in ["KiB","MiB","GiB","TiB","PiB","EiB"] do
    if n < div * 1024 || u == "EiB" then
      let rounded := (100 * n + div/2) / div
      return toString (rounded/100) ++ "." ++ pad2 (rounded%100) ++ " " ++ u
    div := div * 1024
  return toString n ++ " B"

def erase (width : Nat) : String :=
  let rows := (69 + width - 1) / width
  let up := "\x1b[" ++ toString rows ++ "A"
  up ++ "\r\x1b[2K" ++ String.join (List.replicate rows "\x1b[1B\r\x1b[2K") ++ up

def bar (c : Context) (amount total : Nat) :=
  let w := c.width - 2
  let full := if amount >= total then w else w * amount / total
  let a := repeatChar full '#'
  let b := repeatChar (w-full) '-'
  "[" ++ (if c.color then "\x1b[36m" ++ a ++ "\x1b[34m" ++ b ++ "\x1b[0m\x1b[0m"
    else a ++ b) ++ "]\n"

def draw (c : Context) (amount total now : Nat) (redraw : Bool) : F Unit := do
  if c.width == 0 then return ()
  let speed := amount * 1000000000 / max 1 (now - c.started)
  let remain := if speed == 0 then 0 else (total-amount)/speed
  let pct := if amount >= total then 100 else amount*100/total
  let line := left 11 (units amount) ++ " / " ++ right 11 (units total) ++
    " | " ++ left 3 (toString pct) ++ "% | " ++ center 13 (units speed ++ "/s") ++
    " | " ++ hhmmss remain ++ " remaining"
  let width := ((line.length+c.width-1)/c.width) * c.width
  emit 2 ((if redraw then erase c.width else "") ++ bar c amount total ++ right width line)

end Xcp.Progress

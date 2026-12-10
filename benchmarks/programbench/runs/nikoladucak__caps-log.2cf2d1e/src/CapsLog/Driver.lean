import CapsLog.Types
import CapsLog.Runtime
import CapsLog.Session
import CapsLog.View
import CapsLog.Process
import CapsLog.Term
import LojitaCtx.Posix.Tty
namespace CapsLog.Driver
open CapsLog.Runtime

-- Plain transcripts for pipes, while the TTY gets addressed color frames.
private def unpaint (csi : Bool) : List Char → List Char
  | [] => []
  | '\x1b' :: '[' :: rest => unpaint true rest
  | c :: rest =>
    if csi then unpaint (!(c.toNat >= 64 && c.toNat <= 126)) rest
    else if c == '\r' then unpaint false rest
    else c :: unpaint false rest

def paint (saved : Option LojitaCtx.Posix.Termios) (frame : String) : Job Unit :=
  Term.display saved (if saved.isSome then frame else String.ofList (unpaint false frame.toList))

def front : Session.Front where
  beginScreen := Term.rawMode
  endScreen := Term.cookedMode
  size := Term.size
  display := paint
  key := Term.key
  render := View.render
  handle := View.handle
  editor := Process.editFile

end CapsLog.Driver

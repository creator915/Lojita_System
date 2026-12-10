import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Tty
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
namespace CapsLog.Terminal

open LojitaCtx.Posix

private abbrev Sys := FreeSys CoreCaps
private abbrev Input := ExceptT String Sys
private def hIo : .fdIoCap ∈ CoreCaps := .head _
private def hTty : .ttyCap ∈ CoreCaps := .tail _ (.tail _ (.head _))

private def sysError (op : String) (e : Errno) : String :=
  op ++ ": errno " ++ toString e.code

-- Only transient failures of an individual syscall are bounded. There is no
-- UI loop here and no deadline on waiting for the first byte of a key.
private def onIntr {α : Type} (action : Sys (Ret α)) : Nat → Sys (Ret α)
  | 0 => action
  | k+1 => do
    match ← action with
    | .err .EINTR => onIntr action k
    | r => return r

private def readable (ms : Option Nat) : Input Bool := do
  let r : Ret (List Nat) ← liftM (onIntr
    (FreeSys.call (PolyOp.await (.poll [{fd := 0, events := 1}] ms false)).toSys hIo) 4)
  match r with
  | .ok [] | .wouldBlock .readable => return false
  | .ok [m] =>
    if m == 0 then return false
    if (m &&& 32) != 0 then throw "poll(stdin): invalid descriptor"
    -- POLLIN or POLLHUP: even after a hangup the pipe may hold unread data.
    if (m &&& 17) != 0 then return true
    throw ("poll(stdin): unexpected event mask " ++ toString m)
  | .err e => throw (sysError "poll(stdin)" e)
  | _ => throw "poll(stdin): unexpected reply"

-- A timed read polls BEFORE reading. An ordinary read blocks directly (or,
-- for a nonblocking fd, waits in poll and retries). Never batch input: there
-- is no pushback buffer in either public API.
private def readByte (ms : Option Nat) : Nat → Bool → Input (Option UInt8)
  | 0, _ => throw "read(stdin): repeatedly interrupted or not ready"
  | k+1, pollFirst => do
    if pollFirst then
      unless ← readable ms do
        if ms.isSome then return none
        return ← readByte ms k true
    let r : Ret ByteArray ← liftM (FreeSys.call (PolyOp.observe (.stream 0 1 none)).toSys hIo)
    match r with
    | .ok bs => match bs.data.toList with
      | [] => return none
      | [b] => return some b
      | _ => throw "read(stdin): oversized reply to one-byte read"
    | .err .EINTR => readByte ms k pollFirst
    | .err .EAGAIN | .wouldBlock .readable => readByte ms k true
    | .err e => throw (sysError "read(stdin)" e)
    | .wouldBlock .writable => throw "read(stdin): unexpected writable wait"

private def blockingByte := readByte none 8 false
private def fragmentByte := readByte (some 80) 8 true

private def decodeRev (what : String) (rev : Bytes) : Input String :=
  match String.fromUTF8? rev.reverse.toByteArray with
  | some s => pure s
  | none => throw ("invalid UTF-8 in " ++ what)

private def utf8Tail : Nat → Bytes → Input String
  | 0, rev => decodeRev "key" rev
  | k+1, rev => do
    let some b ← fragmentByte | throw "incomplete UTF-8 key"
    if b < 0x80 || b > 0xBF then throw "invalid UTF-8 continuation in key"
    utf8Tail k (b :: rev)

private def literalKey (b : UInt8) : Input String := do
  if b < 0x80 then return String.singleton (Char.ofNat b.toNat)
  if b < 0xC2 || b > 0xF4 then throw "invalid UTF-8 lead byte in key"
  utf8Tail (if b < 0xE0 then 1 else if b < 0xF0 then 2 else 3) [b]

private def keyFinal : UInt8 → String
  | 0x41 => "up"
  | 0x42 => "down"
  | 0x43 => "right"
  | 0x44 => "left"
  | 0x5A => "backtab"
  | _ => "escape"

-- CSI and SS3 have the same final bytes for the cursor keys. Also consume
-- parameter/intermediate bytes (e.g. ESC [ 1 ; 2 A) up to a per-key limit.
private def sequenceTail : Nat → Input String
  | 0 => throw "terminal key sequence too long"
  | k+1 => do
    let some b ← fragmentByte | return "escape"
    if b == 3 || b == 4 then return "quit"
    if 0x20 ≤ b && b ≤ 0x3F then sequenceTail k else return keyFinal b

private def key : Input String := do
  let some b ← blockingByte | return "quit"
  match b with
  | 3 | 4 => return "quit"
  | 10 | 13 => return "enter"
  | 9 => return "tab"
  | 0x9B | 0x8F => sequenceTail 32
  | 27 =>
    let some intro ← fragmentByte | return "escape"
    if intro == 0x5B || intro == 0x4F then return ← sequenceTail 32
    if intro == 3 || intro == 4 then return "quit"
    -- An unrecognised ESC-prefixed chord (e.g. Alt+x) is one escape event.
    let _ ← literalKey intro
    return "escape"
  | _ => literalKey b

/-- Read one key on fd 0. The caller owns raw mode and the UI event loop.
A lone ESC, or a CSI/SS3 prefix with an 80 ms inter-byte gap, yields "escape". -/
def readKey : FreeSys CoreCaps (Except String String) := key.run

private def passwordLimit := 4096

private def dropCR : Bytes → Bytes
  | 13 :: rest => rest
  | bs => bs

private def line (tty : Bool) (room : Nat) (rev : Bytes) : Input String := do
  let some b ← blockingByte |
    if rev.isEmpty then throw "end of input before password"
    else return ← decodeRev "password" rev
  if b == 10 then return ← decodeRev "password" (if tty then rev else dropCR rev)
  if tty && b == 13 then return ← decodeRev "password" rev
  match room with
  | n+1 => line tty n (b :: rev)
  | 0 =>
    -- A full payload may still be followed by CRLF. Look past CR only
    -- on a pipe/file, where CR alone is not a line terminator.
    if !tty && b == 13 then
      if (← blockingByte) == some 10 then return ← decodeRev "password" rev
    throw ("password exceeds " ++ toString passwordLimit ++ " bytes")
termination_by structural room

private def getAttrs : Sys (Ret Termios) :=
  onIntr (FreeSys.call (PolyOp.getAttr (.ttyAttr 0)).toSys hTty) 4

private def setAttrs (attrs : Termios) : Sys (Ret Unit) :=
  onIntr (FreeSys.call (PolyOp.setAttr (.ttyAttr 0 .now attrs)).toSys hTty) 4

private def checked {α : Type} (op : String) : Ret α → Except String α
  | .ok a => .ok a
  | .err e => .error (sysError op e)
  | .wouldBlock _ => .error (op ++ ": would block")

private def hiddenLine (saved : Termios) : Sys (Except String String) := do
  let disabled := checked "disable terminal echo" (← setAttrs {saved with echo := false})
  let answer ← match disabled with
    | .error msg => pure (.error msg)
    | .ok () => do
      -- Fail closed before the first read if the driver did not apply ECHO.
      match checked "check terminal echo" (← getAttrs) with
      | .error msg => pure (.error msg)
      | .ok t => if t.echo then pure (.error "terminal echo is still enabled")
                 else (line true passwordLimit []).run
  -- The Except result is data here: read, decode, length, and setup errors
  -- take the same restoration path as success. Do not flush queued input.
  match checked "restore terminal attributes" (← setAttrs saved) with
  | .ok () => return answer
  | .error restore =>
    match answer with
    | .ok _ => return .error restore
    | .error first => return .error (first ++ "; " ++ restore)

/-- Read one UTF-8 password (at most 4096 payload bytes) without writing a
prompt or newline. On pipes, consume LF or CRLF but no part of the next line.
EOF after data finishes an unterminated line; immediate EOF is not an empty
password. On a tty, preserve the caller's line discipline and mask echo. -/
def readPassword : FreeSys CoreCaps (Except String String) := do
  let attrs ← getAttrs
  match attrs with
  | .err .ENOTTY => (line false passwordLimit []).run
  | _ => match checked "get terminal attributes" attrs with
    | .error e => return .error e
    | .ok saved =>
      if saved.echo then hiddenLine saved else (line true passwordLimit []).run

end CapsLog.Terminal

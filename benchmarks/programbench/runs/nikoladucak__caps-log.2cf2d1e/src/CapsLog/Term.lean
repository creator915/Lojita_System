import CapsLog.Types
import CapsLog.Runtime
import CapsLog.Zone
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Tty
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.BufferState
import LojitaCtx.Io.Buf
namespace CapsLog.Term
open CapsLog.Types CapsLog.Runtime LojitaCtx.Posix LojitaCtx.Io

private def retryIntr {α : Type} (p : Job (Ret α)) : Job (Ret α) := letI := workMonad; do
  loopJob () fun _ => do
    match ← p with
    | .err .EINTR => return .inl ()
    | r => return .inr r

private def isTty (fd : Fd) : Job Bool := letI := workMonad; do
  match ← retryIntr (request (.getAttr (.isatty fd)) hTty) with
  | .err .ENOTTY => return false
  | r => insist "isatty" r

private def interactive : Job Bool := letI := workMonad; do
  if ← isTty 0 then isTty 1 else return false

private def getAttrs : Job Termios := letI := workMonad; do
  insist "get terminal mode" (← retryIntr (request (.getAttr (.ttyAttr 0)) hTty))

private def setAttrs (t : Termios) : Job Unit := letI := workMonad; do
  insist "set terminal mode" (← retryIntr (request (.setAttr (.ttyAttr 0 .now t)) hTty))

private def startRaw (old : Termios) : Job Unit := letI := workMonad; do
  match ← attempt (setAttrs rawTermios) with
  | .ok () => return ()
  | .error e =>
    let _ ← attempt (setAttrs old)
    throw e

def cookedMode (saved : Option Termios) : Job Unit := letI := workMonad; do
  let some old := saved | return ()
  finallyJob (setAttrs old) (console 1 "\x1b[0m\x1b[?1049l\x1b[?25h")

def rawMode : Job (Option Termios) := letI := workMonad; do
  unless ← interactive do return none
  let old ← getAttrs
  startRaw old
  match ← attempt (console 1 "\x1b[?1049h\x1b[?25l") with
  | .ok () => return some old
  | .error e =>
    -- Even a short write may already have entered the alternate screen.
    let _ ← attempt (cookedMode (some old))
    throw e

private def dimension (n fallback cap : Nat) : Nat := if n == 0 then fallback else min n cap

def size : Job (Nat × Nat) := letI := workMonad; do
  match ← retryIntr (request (.getAttr (.ttyWinsize 1)) hTty) with
  | .ok w => return (dimension w.cols 80 512, dimension w.rows 24 256)
  | _ => return (80, 24)

def display (saved : Option Termios) (frame : String) : Job Unit := letI := workMonad; do
  if saved.isSome then
    -- OPOST is off. Emit both CR and LF between rows, but don't scroll a
    -- screen-height frame by printing its optional final line terminator.
    let s := frame.replace "\r\n" "\n"
    let s := if s.endsWith "\n" then (s.dropEnd 1).toString else s
    console 1 ("\x1b[H\x1b[2J" ++ s.replace "\n" "\r\n" ++ "\x1b[0m")
  else
    console 1 (if frame.endsWith "\n" then frame else frame ++ "\n")

private inductive Input where
  | byte (b : UInt8)
  | eof | idle | resize | cancel

-- POLLHUP can be set *together with* POLLIN. Always drain the byte before
-- interpreting hangup as EOF. No caller has to put unread bytes back on fd 0.
private def pollByte (ms : Option Nat) (signals : Bool) : Job Input := letI := workMonad; do
  loopJob () fun _ => do
    match ← request (.await (.poll [{fd := 0, events := 1}] ms signals)) hIo with
    | .ok masks =>
      unless masks.any (· != 0) do return .inr .idle
      match ← request (.observe (.stream 0 1 none)) hIo with
      | .ok a =>
        if a.size == 0 then return .inr .eof
        if let some b := a.data[0]? then return .inr (.byte b)
        throw "Invalid terminal read"
      | .err .EINTR | .err .EAGAIN | .wouldBlock _ => return .inl ()
      | .err e => throw (errorText "terminal input" e)
    | .err .EINTR =>
      if signals then
        let mask : Nat ← insist "terminal signals" (← request (.observe .signals) hClock)
        if mask &&& 13 != 0 then return .inr .cancel -- interrupt, TERM or HUP
        if mask &&& 2 != 0 then return .inr .resize
      return .inl ()
    | .wouldBlock _ => return .inr .idle
    | .err e => throw (errorText "poll terminal" e)

private def firstInput : Job Input := letI := workMonad; do
  let tty ← interactive
  let baseline ← if tty then size else pure (0, 0)
  loopJob () fun _ => do
    match ← pollByte (if tty then some 400 else none) tty with
    | .idle =>
      if tty then
        if (← size) != baseline then return .inr .resize
      return .inl ()
    | e => return .inr e

private def csiFinal (b : UInt8) : String :=
  match b.toNat with
  | 65 => "up" | 66 => "down" | 67 => "right" | 68 => "left" | 90 => "backtab"
  | _ => "unknown"

private def escapeKey : Job String := letI := workMonad; do
  match ← pollByte (some 70) false with
  | .eof | .idle => return "esc"
  | .byte b =>
    unless b == 91 || b == 79 do return "unknown" -- CSI or SS3
    loopJob (0 : Nat) fun n => do
      match ← pollByte (some 70) false with
      | .byte k =>
        if 64 ≤ k && k ≤ 126 then return .inr (if n == 0 then csiFinal k else "unknown")
        if 32 ≤ k && k < 64 && n < 64 then return .inl (n+1)
        return .inr "unknown"
      | _ => return .inr "unknown"
  | _ => return "unknown"

private def continuation (b : UInt8) : Bool := 128 ≤ b && b < 192

private def charKey (lead : UInt8) : Job String := letI := workMonad; do
  if lead < 128 then return String.singleton (Char.ofNat lead.toNat)
  if lead < 194 || lead > 244 then return "�"
  let n : Nat := if lead < 224 then 1 else if lead < 240 then 2 else 3
  loopJob (n, [lead]) fun (remaining, rev) => do
    if remaining == 0 then return .inr ((String.fromUTF8? rev.reverse.toByteArray).getD "�")
    match ← pollByte (some 70) false with
    | .byte b => if continuation b then return .inl (remaining-1, b :: rev) else return .inr "�"
    | _ => return .inr "�"

def key : Job (Option String) := letI := workMonad; do
  match ← firstInput with
  | .eof => return none
  | .cancel => return some "ctrl-c"
  | .resize => return some "resize"
  | .idle => throw "Unexpected terminal timeout"
  | .byte b =>
    match b.toNat with
    | 3 => return some "ctrl-c"
    | 9 => return some "tab"
    | 10 | 13 => return some "enter"
    | 27 => return some (← escapeKey)
    | _ => return some (← charKey b)

private def passwordLine (tty : Bool) : Job String := letI := workMonad; do
  loopJob ([] : Bytes) fun rev => do
    match ← pollByte none tty with
    | .byte b =>
      if b == 10 then
        let rev := if !tty && rev.head? == some 13 then rev.drop 1 else rev
        return .inr (stringOf rev.reverse)
      if tty then
        if b == 13 then return .inr (stringOf rev.reverse)
        if b == 3 then throw "Password entry cancelled"
        if b == 4 then
          if rev.isEmpty then throw "End of password input"
          return .inr (stringOf rev.reverse)
        if b == 127 || b == 8 then return .inl ((rev.dropWhile continuation).drop 1)
        if b == 21 then return .inl []
      return .inl (b :: rev)
    | .cancel => throw "Password entry cancelled"
    | .eof =>
      if rev.isEmpty then throw "End of password input"
      return .inr (stringOf rev.reverse)
    | _ => return .inl rev

def askPassword : Job String := letI := workMonad; do
  let tty ← isTty 0
  let prompt := do
    console 2 "Password: "
    passwordLine tty
  unless tty do return ← finallyJob prompt (console 2 "\n")
  -- Disable echo *before* inviting the user to type. Raw input also makes
  -- Ctrl-C a byte so a cancellation can go through the restoration path.
  let old ← getAttrs
  startRaw old
  finallyJob prompt (finallyJob (setAttrs old) (console 2 "\n"))

private def zoneFromFd (fd : Fd) (now : Int) : Job (Option Int) := letI := workMonad; do
  let st ← insist "stat timezone" (← retryIntr (request (.getAttr (.stat (.fd fd))) hIo))
  if st.kind != .regular || st.size < 44 || st.size > 1048576 then return none
  let (r, _) ← jobOfMachine (readExact hIo {fd, chunkSize := min 65536 st.size} st.size)
  return CapsLog.Zone.tzifOffset? (← insist "read timezone" r) now

private def zoneFromFile (path : String) (now : Int) : Job (Option Int) := letI := workMonad; do
  -- /etc/localtime and IANA aliases are frequently symlinks. Inspect the
  -- opened fd, bound the read by its size, and close it on every path.
  match ← retryIntr (request (.acquire (.openFile none (bytes path)
      {cloexec := true, nonblock := true} 0)) hFs) with
  | .ok fd =>
    match ← attempt (finallyJob (zoneFromFd fd now) (closeFd fd)) with
    | .ok east => return east
    | .error _ => return none
  | _ => return none

private def localOffset (env : Env) (now : Int) : Job Int := letI := workMonad; do
  let some (_, tz) := env.find? (fun p => p.1 == "TZ")
    | return (← zoneFromFile "/etc/localtime" now).getD 0
  let name := if tz.startsWith ":" then (tz.drop 1).toString else tz
  if ["", "UTC", "GMT", "UTC0", "GMT0", "Etc/UTC", "Etc/GMT"].contains name then return 0
  if let some path := CapsLog.Zone.zonePath? name then
    if let some east ← zoneFromFile path now then return east
  return (CapsLog.Zone.posixOffset? name now).getD 0

def today (env : Env) : Job Date := letI := workMonad; do
  let ns : Nat ← insist "realtime clock" (← retryIntr (request (.getAttr (.clock true)) hClock))
  let now := Int.ofNat (ns / 1000000000)
  return CapsLog.Zone.dateAt now (← localOffset env now)

end CapsLog.Term

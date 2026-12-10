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

import Eva.Types
import Eva.Console
namespace Eva.Terminal
open LojitaCtx.Posix LojitaCtx.Io Eva.Types

private def bytes (s : String) : Bytes := s.toUTF8.data.toList
private def printable (c : Char) : Bool :=
  let n := c.toNat
  n ≥ 32 && (n < 127 || n ≥ 160)

-- The zipper moves by Unicode scalars, never bytes.
private structure Buffer where
  leftRev : List Char := []
  right : List Char := []

private def Buffer.text (b : Buffer) := String.ofList (b.leftRev.reverse ++ b.right)
private def Buffer.atEnd (s : String) : Buffer := ⟨s.toList.reverse, []⟩
private def Buffer.empty (b : Buffer) := b.leftRev.isEmpty && b.right.isEmpty

private structure Editor where
  buf : Buffer := {}
  history : List String := []  -- newest first
  depth : Nat := 0             -- zero denotes the live draft
  draft : Buffer := {}
  prev : Previous := none

private def older (e : Editor) : Editor :=
  match e.history[e.depth]? with
  | none => e
  | some s => { e with buf := .atEnd s, depth := e.depth+1,
                       draft := if e.depth == 0 then e.buf else e.draft }

private def newer (e : Editor) : Editor :=
  match e.depth with
  | 0 => e
  | 1 => { e with buf := e.draft, depth := 0 }
  | n+2 => { e with buf := .atEnd (e.history[n]?.getD ""), depth := n+1 }

private inductive Key where
  | skip | insert (c : Char) | older | newer | left | right | home | finish
  | back | del | enter | eof | interrupt

private inductive Decoder where
  | idle | esc | seq (param : Nat) | utf (more : Nat) (rev : Bytes) | afterCR

private def firstByte (b : UInt8) : Decoder × Key :=
  match b.toNat with
  | 3 => (.idle, .interrupt)
  | 4 => (.idle, .eof)
  | 8 | 127 => (.idle, .back)
  | 9 => (.idle, .insert ' ')
  | 10 => (.idle, .enter)
  | 13 => (.afterCR, .enter)
  | 27 => (.esc, .skip)
  | n =>
    if 32 ≤ n && n < 127 then (.idle, .insert (Char.ofNat n))
    else if 0xc2 ≤ n && n ≤ 0xdf then (.utf 1 [b], .skip)
    else if 0xe0 ≤ n && n ≤ 0xef then (.utf 2 [b], .skip)
    else if 0xf0 ≤ n && n ≤ 0xf4 then (.utf 3 [b], .skip)
    else (.idle, .skip)

private def feed (d : Decoder) (b : UInt8) : Decoder × Key :=
  let n := b.toNat
  match d with
  | .idle => firstByte b
  | .afterCR => if b == 10 then (.idle, .skip) else firstByte b
  | .esc => if b == 91 || b == 79 then (.seq 0, .skip) else firstByte b
  | .seq p =>
    if n < 32 || n ≥ 127 then firstByte b
    else if n < 64 then
      (.seq (if 48 ≤ n && n ≤ 57 then min 99 (p*10+n-48) else 99), .skip)
    else (.idle, match n with
      | 65 => .older | 66 => .newer | 67 => .right | 68 => .left
      | 72 => .home | 70 => .finish
      | 126 => match p with | 1 | 7 => .home | 3 => .del | 4 | 8 => .finish | _ => .skip
      | _ => .skip)
  | .utf more rev =>
    if n < 128 || n ≥ 192 then firstByte b -- resync without eating the next key
    else if more > 1 then (.utf (more-1) (b::rev), .skip)
    else
      match (String.fromUTF8? (b::rev).reverse.toByteArray).bind (fun s => s.toList.head?) with
      | some c => (.idle, if printable c then .insert c else .skip)
      | none => (.idle, .skip)

private def reset := "\x1b[0m"
private def ink (c : Char) : String :=
  if c.isDigit || c == '.' then "\x1b[36m"
  else if c.isAlpha || c == '_' || c.toNat ≥ 160 then "\x1b[32m"
  else if c == ' ' then reset else "\x1b[33m"

private def paint (cs : List Char) : String :=
  let (out, last) := cs.foldl (fun (s, old) c =>
    let col := ink c
    ((if col == old then s else s ++ col).push c, col)) ("", reset)
  if last == reset then out else out ++ reset

-- A single-row window. Use an upper bound, not byte length or an assumed
-- wcwidth. The terminal itself marks the cursor between the two painted spans.
private def cells (c : Char) : Nat := if c.toNat < 128 then 1 else 2

private def fit (room : Nat) : List Char → List Char
  | [] => []
  | c :: cs => if cells c ≤ room then c :: fit (room - cells c) cs else []

private def prompt := "> "

private def redraw (cols : Nat) (b : Buffer) : String :=
  let room := cols - 3  -- prompt and one column of autowrap margin
  let l := fit (room - (b.right.head?.map cells).getD 0) b.leftRev
  let r := fit (room - l.foldl (fun n c => n + cells c) 0) b.right
  let front := "\r\x1b[2K" ++ prompt ++ paint l.reverse
  if r.isEmpty then front else front ++ "\x1b7" ++ paint r ++ "\x1b8"

-- calc can quote its input in diagnostics. Allow LF for layout, never trust
-- its control sequences; OPOST is off so line boundaries must be CRLF.
private def resultText (s : String) : String :=
  s.toList.foldl (fun out c =>
    if c == '\n' then out ++ "\r\n"
    else if c == '\t' || printable c then out.push c else out) ""

private structure Update where
  ed : Editor
  out : String := ""
  record : Option String := none
  quit : Option UInt32 := none
  waiting : Bool := false

private def changed (cols : Nat) (e : Editor) : Update := {ed := e, out := redraw cols e.buf}

private def edit (calculate : Previous → String → LineReply) (cols : Nat) (e : Editor) : Key → Update
  | .skip => { ed := e }
  | .older => changed cols (older e)
  | .newer => changed cols (newer e)
  | .insert c => changed cols { e with buf := { e.buf with leftRev := c :: e.buf.leftRev } }
  | .left => match e.buf.leftRev with
    | [] => { ed := e }
    | c::cs => changed cols { e with buf := ⟨cs, c :: e.buf.right⟩ }
  | .right => match e.buf.right with
    | [] => { ed := e }
    | c::cs => changed cols { e with buf := ⟨c :: e.buf.leftRev, cs⟩ }
  | .home => changed cols { e with buf := ⟨[], e.buf.leftRev.reverse ++ e.buf.right⟩ }
  | .finish => changed cols { e with buf := ⟨e.buf.right.reverse ++ e.buf.leftRev, []⟩ }
  | .back => changed cols { e with buf := { e.buf with leftRev := e.buf.leftRev.drop 1 } }
  | .del => changed cols { e with buf := { e.buf with right := e.buf.right.drop 1 } }
  | .eof =>
    if e.buf.empty then { ed := e, out := "\r\n", quit := some 0 }
    else changed cols { e with buf := { e.buf with right := e.buf.right.drop 1 } }
  | .interrupt =>
    if e.buf.empty then { ed := e, out := "^C\r\n", quit := some 130 }
    else { ed := { history := e.history, prev := e.prev }, out := "\r\x1b[2K> ^C\r\n" ++ prompt }
  | .enter => Id.run do
    let line := e.buf.text
    let some (next, answer) := calculate e.prev line
      | return { ed := e, out := "\r\n", waiting := true }
    let keep := !line.trimAscii.isEmpty
    let hist := if keep then line :: e.history.take 255 else e.history
    return {
      ed := { history := hist, prev := next }
      record := if keep then some line else none
      out := "\r\n" ++ (if answer.isEmpty then "" else resultText answer ++ "\r\n") ++ prompt }


private def hIo : .fdIoCap ∈ CoreCaps := .head _
private def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
private def hTty : .ttyCap ∈ CoreCaps := .tail _ (.tail _ (.head _))
private def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

private def historyPath : FreeSys CoreCaps Bytes := do
  let name := bytes ".eva_history"
  let .ok env ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv | return name
  let some (_, home) := env.find? (fun pair => pair.1 == bytes "HOME") | return name
  if home.isEmpty || home.contains 0 then return name
  return home ++ (if home.getLast? == some 47 then [] else [47]) ++ name

private def openHistory (p : Bytes) (writing : Bool) : FreeSys CoreCaps (Ret Fd) :=
  FreeSys.call (PolyOp.acquire (.openFile none p
    { access := if writing then .readWrite else .readOnly, create := writing, append := writing,
      nofollow := true, nonblock := true, cloexec := true } 0o600)).toSys hFs

-- Retry only before ownership changes. In particular, never retry close(2)
-- by descriptor number, nor repeat a successful append on a close error.
private def withHistory {S A : Type} (p : Bytes) (writing : Bool)
    (use : Fd → PosixMachine CoreCaps S (Ret A)) :
    PosixMachine CoreCaps (Option (Fd × S)) (Ret A) :=
  let file := FsLib.withFd hIo (openHistory p writing) use
  ⟨none, fun s => do
    match s, ← file.step s with
    | none, .inr (.err .EINTR) => return .inl none
    | _, r => return r⟩

private def retryIntr {A : Type} (probe : FreeSys CoreCaps (Ret A)) :
    PosixMachine CoreCaps Unit (Ret A) :=
  ⟨(), fun _ => do
    match ← probe with
    | .err .EINTR => return .inl ()
    | r => return .inr r⟩

private def regularSize (fd : Fd) : FreeSys CoreCaps (Ret Nat) := do
  match ← FreeSys.call (PolyOp.getAttr (.stat (.fd fd))).toSys hIo with
  | .ok s => return if s.kind = .regular then .ok s.size else .err .EINVAL
  | .err e => return .err e
  | .wouldBlock w => return .wouldBlock w

private def onOK {S A B : Type} (idle : S) (r : Ret A)
    (k : A → PosixMachine CoreCaps S (Ret B)) : PosixMachine CoreCaps S (Ret B) :=
  match r with
  | .ok a => k a
  | .err e => ⟨idle, fun _ => pure (.inr (.err e))⟩
  | .wouldBlock w => ⟨idle, fun _ => pure (.inr (.wouldBlock w))⟩

private def records (skipFirst : Bool) (data : Bytes) : List String :=
  let lines := (data.splitOn 10).drop (if skipFirst then 1 else 0)
  let clean := lines.reverse.filterMap fun bs => do
    let body := if bs.getLast? == some 13 then bs.dropLast else bs
    let s ← String.fromUTF8? body.toByteArray
    if s.trimAscii.isEmpty || !s.toList.all printable then none else some s
  clean.take 256

-- Read only the recent tail. Never use the partial first record of a cut.
private def tailPlan (fd size : Nat) : FreeSys CoreCaps (Ret (Nat × Bool)) := do
  let len := min 65536 size
  if len == size then return .ok (len, false)
  let r ← FreeSys.call (PolyOp.setAttr (.seek fd (.ofNat (size-len)) .set)).toSys hIo
  return r.map (fun _ => (len, true))

private def loadHistory (p : Bytes) :=
  withHistory p false fun fd =>
    (retryIntr (FsLib.andThen (regularSize fd) (tailPlan fd))).bind fun plan =>
      onOK (ReadProgress.ready { fd }) plan fun (len, skip) =>
        (readExact hIo { fd, chunkSize := 4096 } len).map fun (r, _) => r.map (records skip)

-- Append only this submission, repairing a missing final separator. A second
-- REPL need not overwrite our session, and older records need not be rewritten.
private def needLF (fd size : Nat) : FreeSys CoreCaps (Ret Bool) := do
  if size == 0 then return .ok false
  let r ← FreeSys.call (PolyOp.observe (.stream fd 1 (some (size-1)))).toSys (by simpa only [PolyOp.toSys, SysOp.cap] using hIo)
  return r.map (fun a => a.data.toList != [10])

private abbrev SaveState := Option (Fd × (Unit ⊕ (Ret Bool × WriteProgress)))

private def appendHistory (p : Bytes) (line : String) : PosixMachine CoreCaps SaveState (Ret Unit) :=
  withHistory p true fun fd =>
    (retryIntr (FsLib.andThen (regularSize fd) (needLF fd))).bind fun sep =>
      onOK (WriteProgress.ready ⟨fd, [], 0⟩) sep fun yes =>
        (writeAll hIo { fd, remaining := (if yes then [10] else []) ++ bytes line ++ [10] }).map Prod.fst

private inductive Phase where
  | input
  | saving (line : String) (state : SaveState) (display : String)
  | output (w : BufWriter) (quit : Option UInt32)
  | done (code : Option UInt32)

private def showText (text : String) (quit : Option UInt32 := none) : Phase :=
  if !text.isEmpty then .output ⟨1, bytes text, 0⟩ quit
  else match quit with | some rc => .done (some rc) | none => .input

private structure Live where
  ed : Editor
  phase : Phase
  decoder : Decoder := .idle
  pending : Bytes := []
  cols : Nat := 80
  waiting : Bool := false

private def oneKey (calculate : Previous → String → LineReply) (s : Live) (b : UInt8) : Live :=
  let (decoder, key) := feed s.decoder b
  let u := edit calculate s.cols s.ed key
  let phase := match u.record with
    | some line => Phase.saving line none u.out
    | none => showText u.out u.quit
  { s with decoder, ed := u.ed, phase, waiting := u.waiting }

private def waitFd (s : Live) (fd mask : Nat) : FreeSys CoreCaps (Live ⊕ Option UInt32) := do
  match ← FreeSys.call (PolyOp.await (.poll [{ fd, events := mask }] none false)).toSys hIo with
  | .ok _ | .err .EINTR | .wouldBlock _ => return .inl s
  | .err _ => return .inr (some 1)

private def turn (calculate : Previous → String → LineReply) (p : Bytes) (s : Live) :
    FreeSys CoreCaps (Live ⊕ Option UInt32) := do
  match s.phase with
  | .done rc => return .inr rc
  | .saving line state display =>
    match ← (appendHistory p line).step state with
    | .inl next => return .inl { s with phase := .saving line next display }
    -- History is best effort: a read-only HOME must not disable the REPL.
    | .inr _ => return .inl { s with phase := showText display }
  | .output w q =>
    if w.remaining.isEmpty then
      return .inl { s with phase := if s.waiting then .done none else q.elim .input (fun rc => .done (some rc)) }
    match ← FreeSys.call (PolyOp.mutate (.stream 1 w.remaining.toByteArray none)).toSys hIo with
    | .err .EAGAIN | .wouldBlock _ => waitFd s 1 4
    | r =>
      match w.receive r with
      | .ready next => return .inl { s with phase := .output next q }
      | .stopped _ => return .inr (some 1)
  | .input =>
    match s.pending with
    | b::bs => return .inl (oneKey calculate { s with pending := bs } b)
    | [] =>
      match ← FreeSys.call (PolyOp.observe (.stream 0 256 none)).toSys hIo with
      | .ok a =>
        if a.size == 0 then return .inl { s with phase := showText "\r\n" (some 0) }
        let size ← FreeSys.call (PolyOp.getAttr (.ttyWinsize 1)).toSys hTty
        let cols := match size with
          | .ok ws => if ws.cols == 0 then s.cols else ws.cols
          | _ => s.cols
        return .inl { s with pending := a.data.toList, cols }
      | .err .EINTR => return .inl s
      | .err .EAGAIN | .wouldBlock _ => waitFd s 0 1
      | .err _ => return .inr (some 1)

private def setTty (attrs : Termios) : PosixMachine CoreCaps Unit Bool :=
  (retryIntr (FreeSys.call (PolyOp.setAttr (.ttyAttr 0 .now attrs)).toSys hTty)).map fun
    | .ok () => true
    | _ => false

private def interact (calculate : Previous → String → LineReply) (p : Bytes)
    (hist : Ret (List String)) (raw : Bool) : PosixMachine CoreCaps Live (Option UInt32) :=
  let (entries, greeting) := match hist with
    | .ok ls => (ls, prompt)
    | .err .ENOENT => ([], "No previous history.\r\n" ++ prompt)
    | _ => ([], prompt)
  ⟨{ ed := { history := entries }, phase := if raw then showText greeting else .done (some 1) },
   turn calculate p⟩

/-- Own the interactive session on fds 0/1. The caller has already checked
both terminals and obtained the original input attributes. All exits join at
the restoring tcsetattr; failure to restore is a nonzero exit. -/
def session («calc» : Previous → String → LineReply) (saved : Termios) :=
  (PosixMachine.ofFree historyPath).bind fun p =>
    (loadHistory p).bind fun hist =>
      (setTty rawTermios).bind fun raw =>
        (interact «calc» p hist raw).bind fun rc =>
          (setTty saved).bind fun restored => Console.complete (if restored then rc else some 1)

end Eva.Terminal

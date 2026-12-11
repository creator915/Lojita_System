import Harden.Types
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
namespace Harden.Cli
open Harden.Types LojitaCtx.Posix LojitaCtx.Io

inductive Mode where
  | syntaxSuggest | suggest | syntaxOnly | transform | check | replace
  deriving BEq, Inhabited

def helpText : Bytes := byt "Shellharden: The corrective bash syntax highlighter.\n\nUsage:\n\tshellharden [options] [files]\n\tcat files | shellharden [options] ''\n\nShellharden is a syntax highlighter and a tool to semi-automate the rewriting\nof scripts to ShellCheck conformance, mainly focused on quoting.\n\nThe default mode of operation is like `cat`, but with syntax highlighting in\nforeground colors and suggestive changes in background colors.\n\nOptions:\n\t--suggest         Output a colored diff suggesting changes.\n\t--syntax          Output syntax highlighting with ANSI colors.\n\t--syntax-suggest  Diff with syntax highlighting (default mode).\n\t--transform       Output suggested changes.\n\t--check           No output; exit with 2 if changes are suggested.\n\t--replace         Replace file contents with suggested changes.\n\t--                Don't treat further arguments as options.\n\t-h|--help         Show help text.\n\t--version         Show version.\n\nThe changes suggested by Shellharden inhibits word splitting and indirect\npathname expansion. This will make your script ShellCheck compliant in terms of\nquoting. Whether your script will work afterwards is a different question:\nIf your script was using those features on purpose, it obviously won't anymore!\n\nEvery script is possible to write without using word splitting or indirect\npathname expansion, but it may involve doing things differently.\nSee the accompanying file how_to_do_things_safely_in_bash.md or online:\nhttps://github.com/anordal/shellharden/blob/master/how_to_do_things_safely_in_bash.md\n\n"

private inductive Argument where
  | path | endOptions | setMode (mode : Mode) | notice (bs : Bytes) | invalid

private def classify (options : Bool) (a : Bytes) : Argument :=
  if !options || a.head? != some 45 then .path
  else if a == byt "--" then .endOptions
  else if a == byt "--suggest" then .setMode .suggest
  else if a == byt "--syntax" then .setMode .syntaxOnly
  else if a == byt "--syntax-suggest" then .setMode .syntaxSuggest
  else if a == byt "--transform" then .setMode .transform
  else if a == byt "--check" then .setMode .check
  else if a == byt "--replace" then .setMode .replace
  else if a == byt "--help" || a == byt "-h" then .notice helpText
  else if a == byt "--version" then .notice (byt "4.3.1\n")
  else .invalid

private inductive Ink where
  | fg (style : Style) | insertion | deletion
  deriving BEq

private def sgr : Ink → Bytes
  | .fg .plain    => byt "\x1b[m"
  | .fg .command  => byt "\x1b[0;38;2;192;0;128m"
  | .fg .lhs      => byt "\x1b[0;38;2;0;127;255m"
  | .fg .variable => byt "\x1b[0;38;2;63;127;207m"
  | .fg .keyword  => byt "\x1b[0;1m"
  | .fg .math     => byt "\x1b[0;38;2;192;0;192m"
  | .fg .doubleQ  => byt "\x1b[0;38;2;255;0;0m"
  | .fg .singleQ  => byt "\x1b[0;38;2;255;204;85m"
  | .fg .ansiQ    => byt "\x1b[0;38;2;255;128;0m"
  | .fg .escape   => byt "\x1b[0;1;38;2;255;0;128m"
  | .fg .comment  => byt "\x1b[0;1;3;38;2;120;144;96m"
  | .fg .heredoc  => byt "\x1b[0;38;2;128;32;0m"
  | .insertion    => byt "\x1b[0;42m"
  | .deletion     => byt "\x1b[0;41m"

-- Visibility is decided before color transitions, so skipped text cannot
-- split two adjacent spans of identical ink.
private def inkFor (m : Mode) (p : Piece) : Option Ink :=
  match m, p.edit with
  | .check, _ | .syntaxOnly, .ins | .transform, .del | .replace, .del => none
  | .syntaxOnly, _ | .syntaxSuggest, .keep => some (.fg p.style)
  | .suggest, .ins | .syntaxSuggest, .ins => some .insertion
  | .suggest, .del | .syntaxSuggest, .del => some .deletion
  | _, _ => some (.fg .plain)

def render (mode : Mode) (pieces : List Piece) : Bytes :=
  let (ink, chunks) := pieces.foldl (init := (Ink.fg .plain, ([] : List Bytes))) fun st p =>
    if p.bytes.isEmpty then st else
      match inkFor mode p with
      | none => st
      | some k =>
        let chunks := if k == st.1 then st.2 else sgr k :: st.2
        (k, p.bytes :: chunks)
  let reset := if ink == .fg .plain then [] else sgr (.fg .plain)
  chunks.foldl (fun tail chunk => chunk ++ tail) reset

private def hasEdit (pieces : List Piece) : Bool :=
  pieces.any fun p => p.edit != .keep && !p.bytes.isEmpty

private def lineStart (d : Input) : Nat → Nat
  | 0 => 0
  | i+1 => if atN d i == 10 then i+1 else lineStart d i

private def lineEnd (d : Input) (i : Nat) : Nat → Nat
  | 0 => i
  | n+1 => if atN d i == 10 then i else lineEnd d (i+1) n

-- Diagnostics quote the part of the physical line in the active input
-- window. Word/lookahead spans that straddle a refill retain their start.
private def windowStart (ps : List Piece) (i width : Nat) : Nat :=
  let (_,lo) := ps.foldl (fun (st : Nat × Nat) p =>
    if p.edit == .ins then st else
    let start := st.1
    let n := p.bytes.length
    let stop := start+n
    let refill := p.style == .command || p.style == .lhs || p.style == .variable
    let b := if refill && stop > st.2+128 then start else st.2
    (stop,b+128*((stop-b)/128))) (0,0)
  if i + width > lo + 128 then i else lo

def diagnostic (path : Bytes) (d : Input) (ps : List Piece) : Fault → Bytes
  | .eof =>
    path ++ byt ": Unexpected end of file\nThe file's end was reached without closing all sytactic scopes.\nEither, the parser got lost, or the file is truncated or malformed.\n"
  | .syntaxAt pos width title explanation origin =>
    let i := min pos d.size
    let lo := max origin (windowStart ps i width)
    let b := max lo (lineStart d i)
    let e := lineEnd d i ((min (lo+128) d.size) - i)
    let pad := List.replicate ((slice d b i).filter (fun c => c.toNat < 128 || c.toNat ≥ 192)).length (32 : UInt8)
    path ++ byt ": " ++ byt title ++ [10] ++ slice d b e ++ [10] ++
      pad ++ List.replicate width 94 ++ [10] ++ byt explanation ++ [10]

private def errnoText : Errno → String
  | .EPERM => "Operation not permitted"
  | .ENOENT => "No such file or directory"
  | .ESRCH => "No such process"
  | .EINTR => "Interrupted system call"
  | .EIO => "Input/output error"
  | .ENXIO => "No such device or address"
  | .EBADF => "Bad file descriptor"
  | .ECHILD => "No child processes"
  | .EAGAIN => "Resource temporarily unavailable"
  | .EACCES => "Permission denied"
  | .EEXIST => "File exists"
  | .EXDEV => "Invalid cross-device link"
  | .ENOTDIR => "Not a directory"
  | .EISDIR => "Is a directory"
  | .EINVAL => "Invalid argument"
  | .EMFILE => "Too many open files"
  | .ENOTTY => "Inappropriate ioctl for device"
  | .ENOSPC => "No space left on device"
  | .ESPIPE => "Illegal seek"
  | .EROFS => "Read-only file system"
  | .EPIPE => "Broken pipe"
  | .ERANGE => "Numerical result out of range"
  | .ENAMETOOLONG => "File name too long"
  | .ENOSYS => "Function not implemented"
  | .ENOTEMPTY => "Directory not empty"
  | .ELOOP => "Too many levels of symbolic links"
  | .ENOTSOCK => "Socket operation on non-socket"
  | .EOPNOTSUPP => "Operation not supported"
  | .EADDRINUSE => "Address already in use"
  | .EISCONN => "Transport endpoint is already connected"
  | .ENOTCONN => "Transport endpoint is not connected"
  | .ETIMEDOUT => "Connection timed out"
  | .ECONNREFUSED => "Connection refused"
  | .other 12 => "Cannot allocate memory"
  | .other 16 => "Device or resource busy"
  | .other 19 => "No such device"
  | .other 23 => "Too many open files in system"
  | .other 26 => "Text file busy"
  | .other 27 => "File too large"
  | .other 75 => "Value too large for defined data type"
  | .other 116 => "Stale file handle"
  | .other 122 => "Disk quota exceeded"
  | .other n => "Unknown error " ++ toString n

private def osDiagnostic (path : Bytes) (e : Errno) : Bytes :=
  path ++ byt (": " ++ errnoText (Errno.decode e.code) ++ " (os error " ++ toString e.code ++ ")\n")

inductive FilePlan where
  | skip | checkFailed | printBytes (out : Bytes) | save (content : Bytes)
  | error (out err : Bytes)
  deriving Repr

private def inPlace (mode : Mode) (path : Bytes) : Bool :=
  mode == .replace && !path.isEmpty

-- No file is opened for writing until this pure decision has succeeded.
def filePlan (mode : Mode) (path : Bytes) (d : Input) (p : Parsed) : FilePlan :=
  if mode == .check then
    if hasEdit p.pieces || p.fault.isSome then .checkFailed else .skip
  else
    match p.fault with
    | some f =>
      let out := if inPlace mode path then [] else render mode p.pieces ++ [10]
      .error out (diagnostic path d p.pieces f)
    | none =>
      if inPlace mode path then
        if hasEdit p.pieces then .save (render mode p.pieces) else .skip
      else .printBytes (render mode p.pieces)

private def hIo : .fdIoCap ∈ CoreCaps := .head _
private def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
private def hEnv : .envCap ∈ CoreCaps :=
  .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

structure Cursor where
  args : List Bytes := []
  options : Bool := true
  mode : Mode := .syntaxSuggest
  code : UInt32 := 0
  -- Bytes of the current stdin fragment already released to stdout.
  shown : Nat := 0

private def Cursor.recordError (c : Cursor) : Cursor :=
  if c.code == 0 then { c with code := 1 } else c

inductive Sink where
  | stdout | stderr | file
  deriving BEq

structure OutputQueue where
  after : Cursor
  path : Bytes
  jobs : List (Sink × Bytes)

inductive CliState where
  | boot
  | nextArg (c : Cursor)
  | openInput (c : Cursor) (path : Bytes)
  | reading (c : Cursor) (path : Bytes) (fd : Fd) (chunksRev : List ByteArray)
  | flushLine (c : Cursor) (carry : List ByteArray) (writer : WriteProgress)
  | emit (q : OutputQueue)
  | writing (q : OutputQueue) (sink : Sink) (progress : WriteProgress)

private abbrev Round := FreeSys CoreCaps (CliState ⊕ UInt32)

private def schedule (c : Cursor) (path : Bytes) : FilePlan → CliState
  | .skip => .nextArg c
  | .checkFailed => .nextArg { c with args := [], code := 2 }
  | .printBytes out => .emit ⟨c, path, [(.stdout, out)]⟩
  | .save bs => .emit ⟨c, path, [(.file, bs)]⟩
  | .error out err => .emit ⟨c.recordError, path, [(.stdout, out), (.stderr, err)]⟩

private def dispatch (c : Cursor) : CliState ⊕ UInt32 :=
  match c.args with
  | [] => .inr c.code
  | a :: rest =>
    let k := { c with args := rest }
    .inl <| match classify c.options a with
      | .path => if a.isEmpty then .reading k a 0 [] else .openInput k a
      | .endOptions => .nextArg { k with options := false }
      | .setMode mode => .nextArg { k with mode }
      | .notice msg => .emit ⟨k, a, [(.stdout, msg)]⟩
      | .invalid => .emit ⟨{ k with args := [], code := 3 }, a,
                           [(.stderr, a ++ byt ": No such option.\n")]⟩

private def resultOf {α : Type} : Ret α → Except Errno α
  | .ok a => .ok a
  | .err e => .error e
  | .wouldBlock _ => .error .EAGAIN

-- The stdin/stdout/stderr descriptors are borrowed. An owned descriptor
-- gets exactly one close, including after a read or write error.
private def closeOwned (owned : Bool) (fd : Fd) (r : Ret Unit) : FreeSys CoreCaps (Ret Unit) := do
  if owned then
    let closed ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
    return FsLib.afterClose r closed
  else return r

-- Keep reads packed until EOF; the parser needs a byte array, not a sequence
-- of UTF-8 strings or framed lines. Never copy the old prefix for a short read.
private def assemble (rev : List ByteArray) : Input :=
  let n := rev.foldl (fun n chunk => n + chunk.size) 0
  (rev.reverse.foldl (fun bs chunk => bs ++ chunk) (ByteArray.emptyWithCapacity n)).data

private def afterPrefix (c : Cursor) : FilePlan → FilePlan
  | .printBytes bs => .printBytes (bs.drop c.shown)
  | .error out err => .error (out.drop c.shown) err
  | plan => plan

private def finishInput (parse : Input → Parsed) (c : Cursor) (path : Bytes)
    (fd : Fd) (chunks : List ByteArray) (r : Ret Unit) : Round := do
  let doneRead ← closeOwned (!path.isEmpty) fd r
  let plan := match resultOf doneRead with
    | .ok () =>
      let d := assemble chunks
      filePlan c.mode path d (parse d)
    | .error e =>
      if c.mode == .check then .error [] (osDiagnostic path e)
      else
        let out := if inPlace c.mode path then []
                   else if chunks.isEmpty then [10]
                   else render c.mode (parse (assemble chunks)).pieces ++ [10]
        .error out (osDiagnostic path e)
  return .inl (schedule {c with shown := 0} path (afterPrefix c plan))

-- Temporary starvation of a blocking descriptor is not a file error. Wait
-- for readiness without losing the already read chunks or the unwritten suffix.
private def waitFd (fd : Fd) (why : WaitFor) (resume : CliState)
    (onError : Errno → Round) : Round := do
  let events := match why with | .readable => 1 | .writable => 4
  let ready ← FreeSys.call (PolyOp.await (.poll [{ fd, events }] none false)).toSys hIo
  match ready with
  | .err .EINTR | .wouldBlock _ | .ok _ => return .inl resume
  | .err e => onError e

-- For a fragmented scope keep its source and replay it when more bytes arrive.
-- A newline that was already printed is a stable cut, including the ANSI ink
-- in effect at that newline; do not print an artificial reset on a short read.
private def throughLine (bs : Bytes) : Bytes :=
  (bs.reverse.dropWhile (· != 10)).reverse

private def lookaheadPending (d : Input) (p : Parsed) : Bool :=
  -- These constructs inspect text to their right before committing their
  -- opening syntax: a subscripted assignment head, a here-tag, or a test
  -- with a removable x prefix. Withhold an ambiguous short-read suffix.
  let recent := (d.extract (d.size-128) d.size).toList
  let openBracket := (recent.reverse.find? (fun c => c == 91 || c == 93)) == some 91
  let speculating := p.fault.isSome && (p.pieces.any fun x =>
    x.style == .heredoc || (x.style == .command && (x.bytes == byt "test " || x.bytes == byt "[ ")))
  speculating || (openBracket && p.pieces.any fun k =>
    k.style == .command && k.bytes.contains 91 && k.bytes.head?.any (fun b => letter b.toNat))

private def acceptBlock (parse : Input → Parsed) (c : Cursor) (path : Bytes)
    (fd : Fd) (old : List ByteArray) (block : ByteArray) : CliState :=
  let bufs := block :: old
  let more := CliState.reading c path fd bufs
  if !path.isEmpty || block.data.back? != some 10 || old.length > 256 then more else
  let d := assemble bufs
  let p := parse d
  if let some (.syntaxAt ..) := p.fault then
    schedule {c with shown := 0} path (afterPrefix c (filePlan c.mode path d p))
  else if lookaheadPending d p then more
  else if c.mode == .check && hasEdit p.pieces then
    .nextArg { c with args := [], code := 2 }
  else
    let finished := p.fault.isNone && atN d (d.size-2) != 92 &&
      (p.pieces.getLast?.map (fun k => k.style == .plain && k.edit == .keep)).getD false
    let carry := if finished then [] else bufs
    if c.mode == .check then .reading c path fd carry else
    let out := render c.mode p.pieces
    let part := if finished then out else throughLine out
    let newBytes := part.drop c.shown
    let resume := {c with shown := if finished then 0 else part.length}
    if newBytes.isEmpty then .reading resume path fd carry
    else .flushLine resume carry (.ready { fd := 1, remaining := newBytes })

private def flushRound (c : Cursor) (bufs : List ByteArray) (p : WriteProgress) : Round := do
  match writeStep hIo p with
  | .ask op h next =>
    let r ← FreeSys.call op h
    match r with
    | .wouldBlock w =>
      waitFd 1 w (.flushLine c bufs p) (fun e => .pure (.inl (schedule {c with shown := 0} [] (.error [] (osDiagnostic [] e)))))
    | _ => return .inl (.flushLine c bufs (next r))
  | .done (.ok (),_) => return .inl (.reading c [] 0 bufs)
  | .done (.err e,_) => return .inl (schedule {c with shown := 0} [] (.error [] (osDiagnostic [] e)))
  | .done (.wouldBlock _,_) => return .inl (schedule {c with shown := 0} [] (.error [] (osDiagnostic [] .EAGAIN)))

private def readRound (parse : Input → Parsed) (c : Cursor) (path : Bytes)
    (fd : Fd) (chunks : List ByteArray) : Round := do
  let r ← FreeSys.call (PolyOp.observe (.stream fd 65536 none)).toSys hIo
  match r with
  | .ok block =>
    if block.size == 0 then finishInput parse c path fd chunks (.ok ())
    else return .inl (acceptBlock parse c path fd chunks block)
  | .err .EINTR => return .inl (.reading c path fd chunks)
  | .err e => finishInput parse c path fd chunks (.err e)
  | .wouldBlock w =>
    waitFd fd w (.reading c path fd chunks) (fun e => finishInput parse c path fd chunks (.err e))

private def outputError (q : OutputQueue) (sink : Sink) (e : Errno) : CliState :=
  let jobs := if sink == .stderr then q.jobs else (.stderr, osDiagnostic q.path e) :: q.jobs
  .emit { q with after := q.after.recordError, jobs }

private def beginOutput (q : OutputQueue) : Round := do
  match q.jobs with
  | [] => return .inl (.nextArg q.after)
  | (sink, bs) :: rest =>
    let k := { q with jobs := rest }
    let start := fun (fd : Fd) =>
      CliState.writing k sink (.ready { fd, remaining := bs })
    match sink with
    | .stdout => return .inl (start 1)
    | .stderr => return .inl (start 2)
    | .file =>
      -- Truncate an existing file, preserving its inode and mode. Do not
      -- create the path if it disappeared after we read it.
      let r ← FreeSys.call (PolyOp.acquire (.openFile none q.path
        { access := .writeOnly, trunc := true, cloexec := true } 0)).toSys hFs
      match r with
      | .ok fd => return .inl (start fd)
      | .err .EINTR | .wouldBlock _ => return .inl (.emit q)
      | .err e => return .inl (outputError k sink e)

private def finishOutput (q : OutputQueue) (sink : Sink) (fd : Fd) (result : Ret Unit) : Round := do
  let r ← closeOwned (sink == .file) fd result
  match resultOf r with
  | .ok () => return .inl (.emit q)
  | .error e => return .inl (outputError q sink e)

private def writeRound (q : OutputQueue) (sink : Sink) (p : WriteProgress) : Round := do
  match writeStep hIo p with
  | .ask op h next =>
    let r ← FreeSys.call op h
    return .inl (.writing q sink (next r))
  | .done (.wouldBlock w, writer) =>
    waitFd writer.fd w (.writing q sink (.ready writer)) (fun e => finishOutput q sink writer.fd (.err e))
  | .done (result, writer) => finishOutput q sink writer.fd result

-- Named replacement inputs are seekable: discover their extent and rewind
-- before parsing. A directory seek cookie can exceed the available address
-- space. Report the capacity failure without attempting such an allocation.
private def prepareFile (c : Cursor) (path : Bytes) (fd : Fd) : Round := do
  if c.mode != .replace then return .inl (.reading c path fd [])
  let fail := fun (e : Errno) => do
    let _ ← closeOwned true fd (.ok ())
    pure (.inl (schedule c path (.error [] (osDiagnostic path e))))
  let sz : Ret Nat ← FreeSys.call (PolyOp.setAttr (.seek fd 0 .end)).toSys hIo
  match resultOf sz with
  | .error e => fail e
  | .ok n =>
    let cap := ((UInt64.ofNat n) * 9).toNat / 8
    if cap ≥ 2^56 then
      let _ ← closeOwned true fd (.ok ())
      let msg := byt ("memory allocation of " ++ toString cap ++ " bytes failed\n")
      return .inl (.emit ⟨{c with args := [], code := 134},path,[(.stderr,msg)]⟩)
    let pos : Ret Nat ← FreeSys.call (PolyOp.setAttr (.seek fd 0 .set)).toSys hIo
    match resultOf pos with
    | .ok _ => return .inl (.reading c path fd [])
    | .error e => fail e

private def step (parse : Input → Parsed) : CliState → Round
  | .boot => do
    -- getArgs supplies just the user arguments. argv0 is a separate attribute.
    let r ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv
    match resultOf r with
    | .ok args => return .inl (.nextArg { args })
    | .error .EINTR => return .inl .boot
    | .error e =>
      let name := byt "shellharden"
      return .inl (.emit ⟨{ code := 1 }, name, [(.stderr, osDiagnostic name e)]⟩)
  | .nextArg c => .pure (dispatch c)
  | .openInput c path => do
    let r ← FreeSys.call (PolyOp.acquire (.openFile none path { cloexec := true } 0)).toSys hFs
    match r with
    | .ok fd => prepareFile c path fd
    | .err .EINTR | .wouldBlock _ => return .inl (.openInput c path)
    | .err e => return .inl (schedule c path (.error [] (osDiagnostic path e)))
  | .reading c path fd chunks => readRound parse c path fd chunks
  | .flushLine c bufs p => flushRound c bufs p
  | .emit q => beginOutput q
  | .writing q sink p => writeRound q sink p

def run (parse : Harden.Types.Input → Harden.Types.Parsed) : PosixMachine CoreCaps CliState UInt32 :=
  ⟨.boot, step parse⟩

end Harden.Cli

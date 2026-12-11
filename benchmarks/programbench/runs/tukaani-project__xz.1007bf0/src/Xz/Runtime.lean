import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import Xz.Args
import Xz.Display
import Xz.Listing
import Xz.Types
import Xz.Frame
import Xz.Unpack
import Xz.Rules
namespace Xz.Runtime
open LojitaCtx.Posix Xz.Types Xz.Rules

structure Api where
  infoText : Config → Nat → Nat → String
  before : Config → Nat → Nat → String
  terminal : Config → Nat → Nat → Nat → Bool → String
  after : Config → String → Nat → Nat → Nat → Nat → String
  codec : Frame.Codec

def hIo : .fdIoCap ∈ CoreCaps := .head _
def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
def hTty : .ttyCap ∈ CoreCaps := .tail _ (.tail _ (.head _))
abbrev Sys (A : Type) := FreeSys CoreCaps A
def pathB (p : String) : Bytes := p.toUTF8.data.toList
def fromBytes (d : Bytes) := (String.fromUTF8? d.toByteArray).getD ""
def errText : Errno → String
  | .ENOENT => "No such file or directory" | .EISDIR => "Is a directory"
  | .ENOTDIR => "Not a directory" | .EEXIST => "File exists"
  | .EACCES => "Permission denied" | .EPERM => "Operation not permitted"
  | .ELOOP => "Too many levels of symbolic links" | .EROFS => "Read-only file system"
  | .ENOSPC => "No space left on device" | .EINVAL => "Invalid argument"
  | .ENAMETOOLONG => "File name too long" | .EPIPE => "Broken pipe"
  | _ => "Input/output error"

def close (fd : Fd) : Sys Unit := do
  let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
  return ()
def unlink (name : String) := FreeSys.call (PolyOp.mutate (.graph (.unlink none (pathB name) false))).toSys hFs
def writeChunks (fd : Fd) (b : ByteArray) : Nat → Nat → Sys (Ret Unit)
  | 0, _ => pure (.err .EIO)
  | k+1, pos => do
    if pos >= b.size then return .ok ()
    let n := min (b.size-pos) 65536
    let chunk := if n == b.size then b else b.extract pos (pos+n)
    match ← FreeSys.call (PolyOp.mutate (.stream fd chunk none)).toSys hIo with
    | .ok m => let m : Nat := m
               if m == 0 then return .err .EIO else writeChunks fd b k (pos+m)
    | .err .EINTR => writeChunks fd b k pos
    | .err e => return .err e
    | .wouldBlock _ =>
      let _ ← FreeSys.call (PolyOp.await (.poll [{ fd, events := 4 }] none false)).toSys hIo
      writeChunks fd b k pos
def sendBytes (fd : Fd) (d : Data) : Sys (Ret Unit) := writeChunks fd d (d.size+1024) 0
def puts (fd : Fd) (s : String) : Sys Unit := do
  if !s.isEmpty then let _ ← sendBytes fd (bytes s)
  return ()
def tty (fd : Fd) : Sys Bool := do
  match ← FreeSys.call (PolyOp.getAttr (.isatty fd)).toSys hTty with
  | .ok b => return b
  | _ => return false

structure Input where
  name : String
  std : Bool
  deriving Inhabited
def Input.label (n : Input) := Rules.label n.name n.std
structure Opened where
  path : String
  fd : Fd
  std : Bool
  nul : Bool

structure Source extends Opened where
  pending : ByteArray := .empty

structure Session where
  source : Option Source := none
  cfg : Config
  queue : List Input := []
  index : Nat := 0
  total : Nat := 0
  rc : UInt32 := 0
  namesErr : String := ""
  totals : Listing.Totals := {}
  anyRows : Bool := false
  namesStdin : Bool := false

-- Never append a new read to a buffer captured by a suspended syscall.
-- Accumulate fragments in O(1) and flatten once at EOF, even on short reads.
private def joinReads (rev : List ByteArray) : Data :=
  match rev with
  | [] => ByteArray.empty
  | [b] => b
  | _ =>
    let n := rev.foldl (fun k b => k + b.size) 0
    rev.reverse.foldl (fun d b => b.copySlice 0 d d.size b.size false)
      (ByteArray.emptyWithCapacity n)

inductive State where
  | start
  | names (s : Session) (source : Source)
  | next (s : Session)
  | reading (s : Session) (n : Input) (fd : Fd) (st : Option StatObs) (got : List ByteArray)
  | process (s : Session) (n : Input) (st : Option StatObs) (data : Data)
abbrev Step := Sys (Sum State UInt32)

def newSession (c : Config) (names : List String) (err : String) (stdin : Bool) : Session :=
  let args := if c.files.isEmpty && c.filesFrom.isNone then ["-"] else c.files
  let q := args.map (fun s => Input.mk s (s == "-")) ++ names.map (fun s => Input.mk s false)
  { cfg := c, queue := q, total := q.length, namesErr := err, namesStdin := stdin }

def problem (s : Session) (name msg : String) (warn : Bool := false) : Step := do
  if !silent s.cfg warn then
    let line := if name == "" then msg else cleanName name ++ ": " ++ msg
    puts 2 (diag line)
  let code : UInt32 := if warn then warningRc s.cfg else 1
  return .inl (.next {s with rc := combine s.rc code})

def openInput (name : String) (nofollow : Bool) :=
  FreeSys.call (PolyOp.acquire (.openFile none (pathB name) {cloexec := true,nofollow} 0)).toSys hFs
def openOutput (c : Config) (name : String) : Sys (Except String Fd) := do
  if c.force then
    match ← unlink name with
    | .err .ENOENT | .ok () => pure ()
    | .err e => return .error ("Cannot remove: " ++ errText e)
    | .wouldBlock _ => return .error "Cannot remove: Input/output error"
  match ← FreeSys.call (PolyOp.acquire (.openFile none (pathB name)
      {access := .writeOnly, create := true, excl := true, nofollow := true, cloexec := true} 0o600)).toSys hFs with
  | .ok fd => return .ok fd
  | .err e => return .error (errText e)
  | _ => return .error "Input/output error"

def unsafeKind (c : Config) (st : StatObs) : String :=
  let strict := !c.force && !c.keep && !c.stdout && c.mode != "test" && c.mode != "list"
  if st.kind == .symlink then "Is a symbolic link, skipping"
  else if st.kind == .directory then "Is a directory, skipping"
  else if st.kind != .regular && (c.mode == "list" || (!c.stdout && c.mode != "test")) then "Not a regular file, skipping"
  else if strict && st.mode &&& 0o6000 != 0 then "File has setuid or setgid bit set, skipping"
  else if strict && st.mode &&& 0o1000 != 0 then "File has sticky bit set, skipping"
  else if strict && st.nlink > 1 then "File has more than one hard link, skipping"
  else ""

def addList (s : Session) (n : Input) (r : Except String Data) : Step := do
  let count := if s.cfg.filesFrom.isSome then 0 else s.total
  let (out,val) := Listing.entry s.cfg n.name r s.index count (!s.anyRows)
  puts 1 out
  let state := {s with anyRows := s.anyRows || !out.isEmpty}
  match val with
  | .ok stats => return .inl (.next { state with totals := state.totals.add stats })
  | .error msg =>
    return ← problem state (if msg.startsWith "--list" then "" else n.label) msg (msg.endsWith ", skipping")
def srcError (s : Session) (n : Input) (msg : String) (warn : Bool := false) : Step :=
  if s.cfg.mode == "list" then addList s n (.error msg)
  else problem s n.label msg warn

def nextFile (s : Session) (n : Input) : Step := do
  let c := s.cfg
  if n.std && s.namesStdin then return ← problem s "" "Cannot read data from standard input when reading filenames from standard input"
  if n.std && c.mode == "list" then return ← addList s n (.error "--list does not support reading from standard input")
  if n.name.isEmpty then return ← problem s "" "Empty filename, skipping"
  if c.mode == "compress" && (c.stdout || n.std) && (← tty 1) then
    let hint := if c.verbosity < 0 then "" else diag ("Try '" ++ cmd ++ " --help' for more information.")
    if !silent c false then puts 2 (diag "Compressed data cannot be written to a terminal" ++ hint)
    return .inl (.next {s with rc := 1})
  if n.std then
    if c.mode != "compress" && (← tty 0) then return ← problem s "" "Compressed data cannot be read from a terminal"
    return .inl (.reading s n 0 none [])
  if c.verbosity > 0 && c.mode != "list" && (← tty 2) then
    let number := toString s.index ++ (if c.filesFrom.isSome then "" else "/" ++ toString s.total)
    puts 2 ((if s.index == 1 then "" else "\n") ++ cleanName n.name ++ " (" ++ number ++ ")\n")
  let follow := c.keep || c.force || c.stdout || c.mode == "test" || c.mode == "list"
  let stat ← FreeSys.call (PolyOp.getAttr (.stat (.atPath none (pathB n.name) follow))).toSys hFs
  match stat with
  | .err e => return ← srcError s n (errText e)
  | .wouldBlock _ => return ← srcError s n "Input/output error"
  | .ok pre =>
    let msg := unsafeKind c pre
    if !msg.isEmpty then return ← srcError s n msg true
    match ← openInput n.name (!follow) with
    | .err e => return ← srcError s n (errText e)
    | .wouldBlock _ => return ← srcError s n "Input/output error"
    | .ok fd =>
      match ← FreeSys.call (PolyOp.getAttr (.stat (.fd fd))).toSys hIo with
      | .ok st =>
        let msg := unsafeKind c st
        if !msg.isEmpty then
          close fd
          return ← srcError s n msg true
        return .inl (.reading s n fd (some st) [])
      | _ =>
        close fd
        return ← srcError s n "Input/output error"

-- Write long zero runs as holes only on seekable regular output files.
def sparseChunks (fd : Fd) (data : Data) (pos fuel : Nat) : Sys (Ret Unit) :=
  match fuel with
  | 0 => pure (.err .EIO)
  | k+1 => do
    if pos >= data.size then
      return ← FreeSys.call (PolyOp.setAttr (.truncate fd data.size)).toSys hFs
    let stop := min data.size (pos + 32768)
    let chunk := data.extract pos stop
    if chunk.size >= 4096 && allZero chunk then
      match ← FreeSys.call (PolyOp.setAttr (.seek fd (Int.ofNat chunk.size) .cur)).toSys hIo with
      | .ok _ => pure ()
      | _ =>
        let res ← sendBytes fd chunk
        if let .err e := res then return .err e
    else
      let res ← sendBytes fd chunk
      if let .err e := res then return .err e
    return ← sparseChunks fd data stop k

def finishFile (s : Session) (n : Input) (dest : String) (fd : Fd) (st : StatObs) : Sys String := do
  let _ ← FreeSys.call (PolyOp.setAttr (.chmod (.fd fd) (st.mode &&& 0o777))).toSys (by first | exact hFs | exact hIo)
  let _ ← FreeSys.call (PolyOp.setAttr (.utimes (some fd) none (.ns st.atimeNs) (.ns st.mtimeNs) true)).toSys hFs
  if !s.cfg.keep && !s.cfg.noSync then
    match ← FreeSys.call (PolyOp.mutate (.sync fd false)).toSys hFs with
    | .err e =>
      close fd
      let _ ← unlink dest
      return dest ++ ": " ++ errText e
    | _ => pure ()
  match ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo with
  | .err e =>
    let _ ← unlink dest
    return dest ++ ": " ++ errText e
  | _ => pure ()
  if !s.cfg.keep then
    match ← FreeSys.call (PolyOp.getAttr (.stat (.atPath none (pathB n.name) true))).toSys hFs with
    | .ok cur =>
      if cur.ino != st.ino || cur.dev != st.dev then return n.name ++ ": File seems to have been moved, not removing"
      match ← unlink n.name with
      | .err e => return n.name ++ ": Cannot remove: " ++ errText e
      | _ => return ""
    | _ => return n.name ++ ": File seems to have been moved, not removing"
  return ""

def process (api : Api) (s : Session) (n : Input) (st : Option StatObs) (d : Data) : Step := do
  let c := s.cfg
  if c.mode == "list" then return ← addList s n (.ok d)
  if c.mode != "compress" && Unpack.detect c d == "" && !(c.mode == "decompress" && c.force && c.stdout) then
    return ← problem s n.label formatMsg
  let toFile := c.mode != "test" && !n.std && !c.stdout
  -- BCJ offsets are checked when the codec is initialized. In threaded
  -- .xz mode initialization is deferred to the first nonempty block.
  if c.mode == "compress" || c.format == "raw" then
    let delayed := (c.format == "xz" || c.format == "auto") && !c.forceSingle
    let active := if c.blockList.isEmpty then [0] else c.blockList.map Prod.fst
    if (!delayed || !d.isEmpty) && active.any (fun id => (Frame.configured c id).filters.any Frame.misaligned) then
      if delayed && !toFile then let _ ← sendBytes 1 (Frame.streamHead api.codec c)
      return ← problem s n.label optionsMsg
  let dec := if c.mode == "compress" then none else some (Unpack.unpack api.codec c d)
  if toFile then
    if let some r := dec then
      if r.data.isEmpty && !r.error.isEmpty && r.error != eofMsg then
        return ← problem s n.label r.error
  let mut outName := ""
  let mut outFd := 1
  if toFile then
    match Rules.dest c n.name with
    | .error msg => return ← problem s n.name msg true
    | .ok path =>
      match ← openOutput c path with
      | .error msg => return ← problem s path msg
      | .ok fd =>
        outName := path
        outFd := fd
  let res : Unpack.Result := match dec with
    | some r => r
    | none => {data := Frame.pack api.codec c d, consumed := d.size}
  if c.mode != "test" && (!toFile || res.error.isEmpty) then
    let write := if toFile && !c.noSparse && c.mode == "decompress" && res.data.size >= 4096 then
      sparseChunks outFd res.data 0 (res.data.size/32768+2) else sendBytes outFd res.data
    match ← write with
    | .err e =>
      if toFile then
        close outFd
        let _ ← unlink outName
      return ← problem s (if toFile then outName else "(stdout)") ("Write error: " ++ errText e)
    | _ => pure ()
  let mut state := s
  for msg in res.warnings do
    if !silent c true then puts 2 (diag (cleanName n.label ++ ": " ++ msg))
    state := {state with rc := combine state.rc (warningRc c)}
  let interactive ← if c.verbosity > 0 then tty 2 else pure false
  let progress := if interactive then api.terminal c res.consumed res.data.size d.size res.error.isEmpty
    else if !res.error.isEmpty && c.verbosity > 0 && !n.std && !d.isEmpty then
      let pct := Display.decimal (999 * res.consumed) (10 * d.size) 1
      let line := api.after c n.name s.index s.total res.consumed res.data.size
      let tag := renderPath n.name ++ ": "
      tag ++ pct ++ " %, " ++ (line.dropPrefix tag).toString
    else api.after c n.name s.index s.total res.consumed res.data.size
  if !res.error.isEmpty then
    if toFile then
      close outFd
      let _ ← unlink outName
    if !res.data.isEmpty then puts 2 progress
    if !silent c false then puts 2 (diag (cleanName n.label ++ ": " ++ res.error))
    if !res.data.isEmpty then puts 2 progress
    return .inl (.next {state with rc := 1})
  puts 2 progress
  if toFile then
    if let some obs := st then
      let msg ← finishFile s n outName outFd obs
      if msg != "" then return ← problem state "" msg
    else close outFd
  return .inl (.next state)

def words (s : String) := ((s.toList.map (fun c => if c.isWhitespace then ' ' else c) |> String.ofList).splitOn " ").filter (!·.isEmpty)

def prepare : Args.ParseStep → Sys (Except String (Config × Option Opened))
  | .done r => pure (r.map fun c => (c,none))
  | .openFiles path nul resume => do
    let mut fd := 0
    if let some file := path then
      match ← openInput file false with
      | .ok f => fd := f
      | .err e => return (resume (.error (errText e))).map fun c => (c,none)
      | .wouldBlock _ => return .error (diag (file ++ ": Input/output error"))
    match resume (.ok ()) with
    | .error msg =>
      if path.isSome then close fd
      return .error msg
    | .ok cfg => return .ok (cfg, some ⟨path.getD "",fd,path.isNone,nul⟩)

def endList (o : Option Opened) : Sys Unit := do
  if let some h := o then
    if !h.std then close h.fd
  return ()

def hardware : Sys (Nat × Nat) := do
  let sys ← FreeSys.call (PolyOp.getAttr .sysInfo).toSys hEnv
  let cpu := match sys with | .ok v => max 1 v.cpuCount | _ => 32
  let .ok fd ← openInput "/proc/meminfo" false | return (265856708608,cpu)
  let r ← FreeSys.call (PolyOp.observe (.stream fd 256 none)).toSys hIo
  close fd
  let line := match r with
    | .ok val => ((String.fromUTF8? val).getD "").splitOn "\n" |>.head?.getD ""
    | _ => ""
  match words line with
  | "MemTotal:"::num::_ => return ((num.toNat?.getD 259625692)*1024,cpu)
  | _ => return (265856708608,cpu)

def start (api : Api) : Step := do
  let .ok args ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv | return .inr 1
  let ev ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
  let env := match ev with | .ok l => l | _ => []
  let defaults := words (fromBytes ((env.lookup (pathB "XZ_DEFAULTS")).getD []))
  let opts := words (fromBytes ((env.lookup (pathB "XZ_OPT")).getD []))
  let (ram,cpu) ← hardware
  match ← prepare (Args.planEnv defaults opts (args.map fromBytes) ram) with
  | .error msg =>
    puts 2 msg
    return .inr 1
  | .ok (c,o) =>
    if !c.info.isEmpty then
      endList o
      puts 1 (api.infoText c ram cpu)
      return .inr 0
    if c.ignoredBlocks then puts 2 Args.blockNote
    let msg := Rules.validate c
    if msg != "" then
      endList o
      if !silent c false then puts 2 msg
      return .inr 1
    puts 2 (rawWarning c)
    puts 2 (api.before c ram cpu)
    let forced := if c.mode == "compress" && c.flushTimeout > 0 then { c with forceSingle := true,threads := 1 } else c
    let (cfg,adjustMsg,ok) := adjust forced ram cpu
    puts 2 adjustMsg
    if !ok then
      endList o
      return .inr 1
    if let some h := o then
      let base := newSession cfg [] "" h.std
      return .inl (.next { base with source := some { toOpened := h } })
    return .inl (.next (newSession cfg [] "" false))

def consumeNames (init data : ByteArray) (nul : Bool) : List Input × ByteArray × Bool := Id.run do
  let mut names := []
  let mut cur := init
  for b in data.data do
    if b == (if nul then 0 else 10) then
      if !cur.isEmpty then names := ⟨(String.fromUTF8? cur).getD "",false⟩ :: names
      cur := .empty
    else if b == 0 then return (names.reverse,cur,true)
    else cur := cur.push b
  return (names.reverse,cur,false)

def step (api : Api) : State → Step
  | .start => start api
  | .next s => do
    match s.queue with
    | n::rest => return ← nextFile {s with queue := rest, index := s.index+1} n
    | [] =>
      if let some src := s.source then return .inl (.names {s with source := none} src)
      let mut rc := s.rc
      if s.cfg.mode == "list" then
        puts 1 (Listing.renderTotals s.cfg s.totals)
      if !s.namesErr.isEmpty then
        if !silent s.cfg false then puts 2 (diag s.namesErr)
        rc := 1
      return .inr rc
  | .names s src => do
    let tag := Rules.label (cleanName src.path) src.std ++ ": "
    match ← FreeSys.call (PolyOp.observe (.stream src.fd 65536 none)).toSys hIo with
    | .ok val =>
      let chunk : ByteArray := val
      if chunk.isEmpty then
        if !src.std then close src.fd
        let err := if src.pending.isEmpty then "" else tag ++ "Unexpected end of input when reading filenames"
        return .inl (.next {s with namesErr := err})
      let (q, carry, fail) := consumeNames src.pending chunk src.nul
      if fail then
        if !src.std then close src.fd
        return .inl (.next {s with queue := q, namesErr := tag ++ "Null character found when reading filenames; maybe you meant to use '--files0' instead of '--files'?"})
      return .inl (.next {s with queue := q, source := some {src with pending := carry}})
    | .err .EINTR => return .inl (.names s src)
    | .wouldBlock _ =>
      let _ ← FreeSys.call (PolyOp.await (.poll [{fd := src.fd, events := 1}] none false)).toSys hIo
      return .inl (.names s src)
    | .err e =>
      if !src.std then close src.fd
      return .inl (.next {s with namesErr := tag ++ errText e})
  | .reading s n fd st got => do
    match ← FreeSys.call (PolyOp.observe (.stream fd 65536 none)).toSys hIo with
    | .ok val =>
      let b : ByteArray := val
      if !b.isEmpty then return .inl (.reading s n fd st (b :: got))
      if !n.std then close fd
      return .inl (.process s n st (joinReads got))
    | .err .EINTR => return .inl (.reading s n fd st got)
    | .wouldBlock _ =>
      let _ ← FreeSys.call (PolyOp.await (.poll [{ fd, events := 1 }] none false)).toSys hIo
      return .inl (.reading s n fd st got)
    | .err e =>
      if !n.std then close fd
      return ← srcError s n ("Read error: " ++ errText e)
  | .process s n st d => process api s n st d

def machine (api : Api) : PosixMachine CoreCaps State UInt32 := ⟨.start, step api⟩
end Xz.Runtime

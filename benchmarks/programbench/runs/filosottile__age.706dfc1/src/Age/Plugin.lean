import Age.Types
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Tty
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
namespace Age.Plugin

open Age.Types LojitaCtx.Posix

-- One explicit recipient or identity and one age file per invocation.
inductive Mode where
  | encrypt (byIdentity : Bool)
  | decrypt (stanzaCount : Nat)
  deriving Repr, Inhabited

structure Wrapped where
  stanzas : List Stanza
  labels : List String
  deriving Repr, Inhabited

private def uniqueRuns : List String → List String
  | a :: b :: rest =>
    if a == b then uniqueRuns (b :: rest) else a :: uniqueRuns (b :: rest)
  | xs => xs

-- Labels are sets, not ordered lists. Use this across ALL wraps of the same key.
def sameLabels (a b : List String) : Bool :=
  uniqueRuns (a.mergeSort (· <= ·)) == uniqueRuns (b.mergeSort (· <= ·))

def combineWrapped (a b : Wrapped) : Except String Wrapped :=
  if sameLabels a.labels b.labels then .ok ⟨a.stanzas ++ b.stanzas, a.labels⟩
  else .error "cannot combine recipients with different labels"

theorem combine_preserves_constraints (a b result : Wrapped)
    (h : combineWrapped a b = .ok result) :
    sameLabels a.labels b.labels = true ∧ result.labels = a.labels ∧
      result.stanzas = a.stanzas ++ b.stanzas := by
  unfold combineWrapped at h
  split at h
  · rename_i eqv
    cases h
    exact ⟨eqv, rfl, rfl⟩
  · cases h

private def headerLimit := 16384
private def bodyLimit := 262144
private def wireLimit := 4194304
private def commandLimit := 4096
private def uiLimit := 4096

private def asciiLetter (b : UInt8) : Bool :=
  (b >= 65 && b <= 90) || (b >= 97 && b <= 122)
private def digit (b : UInt8) : Bool := b >= 48 && b <= 57
def validName (s : String) : Bool :=
  !s.isEmpty && s.utf8ByteSize <= 244 && (bytes s).all fun b =>
    asciiLetter b || digit b || b == 45 || b == 95 || b == 46 || b == 43

private def token (s : String) : Bool :=
  !s.isEmpty && s.utf8ByteSize <= headerLimit && (bytes s).all fun b => b >= 33 && b <= 126

private def alphabet (b : UInt8) : Bool := asciiLetter b || digit b || b == 43 || b == 47

private def digit64 (b : UInt8) : Nat :=
  if b >= 65 && b <= 90 then b.toNat - 65 else
  if b >= 97 && b <= 122 then b.toNat - 97 + 26 else
  if digit b then b.toNat - 48 + 52 else if b == 43 then 62 else 63

private def canonical64 (xs : Data) : Bool :=
  xs.all alphabet && match xs.length % 4 with
    | 0 => true
    | 2 => (xs.getLast?).any (fun b => digit64 b % 16 == 0)
    | 3 => (xs.getLast?).any (fun b => digit64 b % 4 == 0)
    | _ => false

private def cmd (typ : String) (args : List String := []) (body : Data := []) : Stanza :=
  ⟨typ, args, body⟩

-- Check the supplied codecs at the boundary. In particular, do not admit
-- padding, ignored whitespace or alternative encodings of unused final bits.
private def decode64 (b64 : Data → String) (unb64 : String → Option Data) (bs : Data) :
    Option Data := do
  if bs.isEmpty then return []
  guard (canonical64 bs)
  let s := str bs
  let d ← unb64 s
  guard (d.length == bs.length * 3 / 4 && b64 d == s)
  return d

-- Explicit body framing: every run of 64 chars has LF, AND the final short
-- line has LF. For a multiple of 48 input bytes this emits a final empty line.
private def frame (b64 : Data → String) (s : Stanza) : Except String Data := do
  let fields := s.typ :: s.args
  if !(s.args.drop headerLimit).isEmpty ||
      fields.foldl (fun n f => n + 1 + f.utf8ByteSize) 2 > headerLimit ||
      !(fields.all token) then
    throw "invalid stanza header"
  if !(s.body.drop bodyLimit).isEmpty then throw "stanza body too large"
  let enc := b64 s.body
  if enc.utf8ByteSize != (s.body.length * 4 + 2) / 3 || !(canonical64 (bytes enc)) then
    throw "invalid Base64 encoder output"
  let (_, rev) := (bytes enc).foldl (fun (a : Nat × Data) b =>
    if a.1 == 63 then (0, 10 :: b :: a.2) else (a.1 + 1, b :: a.2)) (0, [])
  return bytes ("-> " ++ String.intercalate " " fields ++ "\n") ++ (10 :: rev).reverse

private def pack (b64 : Data → String) (xs : List Stanza) : Except String Data := do
  let mut chunks : List Data := []
  let mut left := wireLimit
  for s in xs do
    let part ← frame b64 s
    if part.length > left then throw "outgoing transcript too large"
    left := left - part.length
    chunks := part :: chunks
  return chunks.reverse.flatten

private def phaseOne (b64 : Data → String) (mode : Mode) (value : String)
    (fileKey : Data) (ss : List Stanza) : Except String Data := do
  match mode with
  | .encrypt i =>
    if fileKey.length != 16 then throw "invalid age file key length"
    pack b64 [cmd (if i then "add-identity" else "add-recipient") [value],
      cmd "extension-labels", cmd "wrap-file-key" [] fileKey, cmd "done"]
  | .decrypt _ =>
    if !(ss.drop (commandLimit - 2)).isEmpty then throw "too many recipient stanzas"
    let nested := ss.map fun s => cmd "recipient-stanza" ("0" :: s.typ :: s.args) s.body
    pack b64 ([cmd "add-identity" [value]] ++ nested ++ [cmd "done"])

structure InBody where
  typ : String
  args : List String
  n : Nat := 0
  rev : Data := []
  deriving Inhabited

structure Decoder where
  body : Option InBody := none
  lineRev : Data := []
  lineLen : Nat := 0
  deriving Inhabited

inductive Feed where
  | more (p : Decoder)
  | got (x : Stanza) (rest : Data)
  | bad (detail : String)

-- A read can stop in the middle of any line or contain several commands.
-- Decode full lines once and keep the unread suffix across synchronous acks.
def feed (b64 : Data → String) (unb64 : String → Option Data) :
    Decoder → Data → Feed
  | p, [] => .more p
  | p, b :: rest =>
    if b != 10 then
      if p.lineLen >= (if p.body.isSome then 64 else headerLimit) then .bad "line too long"
      else feed b64 unb64 {p with lineRev := b :: p.lineRev, lineLen := p.lineLen + 1} rest
    else
      let line := p.lineRev.reverse
      match p.body with
      | none =>
        match (str line).splitOn " " with
        | "->" :: typ :: args =>
          if token typ && args.all token then
            feed b64 unb64 {body := some {typ, args}} rest
          else .bad "invalid command fields"
        | _ => .bad "invalid command line"
      | some t =>
        match decode64 b64 unb64 line with
        | none => .bad "invalid Base64 body"
        | some d =>
          let n := t.n + d.length
          if n > bodyLimit then .bad "stanza body too large"
          else if p.lineLen < 64 then .got (cmd t.typ t.args (t.rev.reverse ++ d)) rest
          else feed b64 unb64 {body := some {t with n, rev := d.reverse ++ t.rev}} rest

-- Never interpret terminal controls from a peer as terminal instructions.
private def displayChar (c : Char) : Char :=
  let n := c.toNat
  if n < 32 || (n >= 127 && n <= 159) || n == 1564 || n == 8206 || n == 8207 ||
      (n >= 8232 && n <= 8238) || (n >= 8294 && n <= 8303) then '?' else c

private def display (d : Data) : Option String := do
  guard ((d.drop uiLimit).isEmpty)
  let s ← String.fromUTF8? d.toByteArray
  return s.map displayChar

inductive Question where
  | msg (message : String)
  | confirm (message yes : String) (no : Option String)
  | request (message : String) (secret : Bool)
  deriving Repr

structure Collected where
  rev : List Stanza := []
  labels : Option (List String) := none
  problem : Option String := none
  deriving Inhabited

inductive Action where
  | reply (answer : Stanza) (state : Collected)
  | ask (q : Question)
  | done (result : Except String Wrapped)
  | invalid (detail : String)

private def validIndex (s : String) (n : Nat) : Bool :=
  s.utf8ByteSize <= 8 && (s.toNat?).any fun i => i < n && toString i == s

private def validError (mode : Mode) : List String → Bool
  | ["internal"] => true
  | ["recipient", "0"] => match mode with | .encrypt false => true | _ => false
  | ["identity", "0"] => match mode with | .encrypt false => false | _ => true
  | ["stanza", "0", j] => match mode with | .decrypt n => validIndex j n | _ => false
  | _ => false

private def adjacentDup : List String → Bool
  | a :: b :: more => a == b || adjacentDup (b :: more)
  | _ => false

private def duplicates (xs : List String) : Bool := adjacentDup (xs.mergeSort (· <= ·))

private def finished (mode : Mode) (a : Collected) : Except String Wrapped := do
  if let some e := a.problem then throw e
  if let .encrypt _ := mode then
    if a.rev.isEmpty then throw "plugin returned no recipient stanzas"
  return ⟨a.rev.reverse, a.labels.getD []⟩

-- Only a fully parsed command enters this function. No action here can
-- construct a process name or request a spawn.
def interpret (b64 : Data → String) (unb64 : String → Option Data)
    (mode : Mode) (a : Collected) (s : Stanza) : Action :=
  let fail := Action.reply (cmd "fail") a
  let ok := fun next => Action.reply (cmd "ok") next
  match s.typ with
  | "done" =>
    if s.args.isEmpty && s.body.isEmpty then .done (finished mode a)
    else .invalid "invalid done command"
  | "error" =>
    if !validError mode s.args then .invalid "invalid error command"
    else if !a.rev.isEmpty then .invalid "plugin returned both a result and an error"
    else
      let msg := (display s.body).getD "plugin reported an error"
      ok {a with problem := a.problem.orElse fun _ => some (if msg.isEmpty then "plugin error" else msg)}
  | "msg" | "request-public" | "request-secret" =>
    if !s.args.isEmpty then .invalid "invalid user interface request"
    else match display s.body with
      | none => fail
      | some m => .ask (if s.typ == "msg" then .msg m else .request m (s.typ == "request-secret"))
  | "confirm" =>
    let button := fun label => (decode64 b64 unb64 (bytes label)).bind display
    match s.args with
    | [y] =>
      match display s.body, button y with
      | some m, some yes => .ask (.confirm m yes none)
      | _, _ => fail
    | [y, n] =>
      match display s.body, button y, button n with
      | some m, some yes, some no => .ask (.confirm m yes (some no))
      | _, _, _ => fail
    | _ => .invalid "invalid confirm command"
  | _ =>
    match mode, s.typ with
    | .encrypt _, "recipient-stanza" =>
      match s.args with
      | "0" :: ty :: args =>
        if a.problem.isSome then .invalid "recipient stanza after error"
        else ok {a with rev := cmd ty args s.body :: a.rev}
      | _ => .invalid "invalid recipient-stanza command"
    | .encrypt _, "labels" =>
      if a.labels.isSome || !s.body.isEmpty || duplicates s.args then .invalid "invalid labels command"
      else ok {a with labels := some s.args}
    | .decrypt n, "file-key" =>
      if n == 0 || s.args != ["0"] || s.body.length != 16 || !a.rev.isEmpty || a.problem.isSome then
        .invalid "invalid file-key command"
      else ok {a with rev := [s]}
    | _, _ => .reply (cmd "unsupported") a

private abbrev F := FreeSys CoreCaps

private def hIo : .fdIoCap ∈ CoreCaps := .head _
private def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
private def hTty : .ttyCap ∈ CoreCaps := .tail _ (.tail _ (.head _))
private def hNet : .netCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.head _)))
private def hClock : .clockCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
private def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
private def hProc : .procCap ∈ CoreCaps :=
  .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

private def intr {α : Type} (op : F (Ret α)) : Nat → F (Ret α)
  | 0 => op
  | n+1 => do
    match ← op with
    | .err .EINTR => intr op n
    | r => return r

private def closeFd (fd : Fd) : F Unit := do
  -- Do not retry Linux close: the descriptor slot has already been released.
  let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
  return ()

private def missing (name : String) : String :=
  "couldn't start plugin: \"" ++ name ++ "\" plugin not found: exec: \"age-plugin-" ++
  name ++ "\": executable file not found in $PATH\nage: hint: you might want to install the \"" ++
  name ++ "\" plugin\nage: hint: visit https://age-encryption.org/awesome#plugins for a list of available plugins"

-- Keep filenames as bytes (PATH is not necessarily UTF-8). Empty and relative
-- components NEVER denote a search directory, including the initial/final one.
private structure ExplicitName where
  text : String
  checked : validName text = true

private structure AbsoluteDir where
  path : Data
  rooted : path.head? = some 47

private def absoluteDir? (dir : Data) : Option AbsoluteDir :=
  if h : dir.head? = some 47 then
    if dir.contains 0 then none else some ⟨dir, h⟩
  else none

private def directories (path : Data) : List AbsoluteDir :=
  let (rev, acc) := path.foldl (fun (a : Data × List Data) b =>
    if b == 58 then ([], a.1.reverse :: a.2) else (b :: a.1, a.2)) ([], [])
  ((rev.reverse :: acc).reverse).filterMap absoluteDir?

-- A spawn accepts only a resolved directory indexed by the explicit name.
-- The final executable component is constructed, never accepted from a peer.
private structure Executable (name : ExplicitName) where
  dir : AbsoluteDir

private def Executable.program {name : ExplicitName} (x : Executable name) : Data :=
  x.dir.path ++ (if x.dir.path.getLast? == some 47 then [] else [47]) ++
    bytes ("age-plugin-" ++ name.text)

private theorem Executable.program_rooted {name : ExplicitName} (x : Executable name) :
    x.program.head? = some 47 := by
  obtain ⟨⟨dir, rooted⟩⟩ := x
  cases dir with
  | nil => cases rooted
  | cons _ _ => exact rooted

private def searchPath (name : ExplicitName) : List AbsoluteDir → F (Option (Executable name))
  | [] => return none
  | d :: ds => do
    let exe : Executable name := ⟨d⟩
    if d.path.length + name.text.utf8ByteSize + 12 < 4096 then
      let p := exe.program
      let stat ← intr (FreeSys.call (PolyOp.getAttr (.stat (.atPath none p true))).toSys hFs) 8
      if let .ok {kind := .regular, ..} := stat then
        let x ← intr (FreeSys.call (PolyOp.getAttr (.access none p 1 true)).toSys hFs) 8
        if let .ok () := x then return some exe
    searchPath name ds

private def resolve (name : ExplicitName) : F (Except String (Executable name)) := do
  let .ok env ← intr (FreeSys.call (PolyOp.getAttr .environ).toSys hEnv) 8
    | return .error "couldn't read the environment"
  let some (_, path) := env.find? (fun kv => kv.1 == bytes "PATH")
    | return .error (missing name.text)
  if !(path.drop 65536).isEmpty then return .error "PATH too long"
  let dirs := directories path
  if !(dirs.drop 1024).isEmpty then return .error "too many PATH entries"
  match ← searchPath name dirs with
  | some p => return .ok p
  | none => return .error (missing name.text)

-- Move remap sources out of 0/1/2 even when the caller has closed a
-- standard descriptor. Takes ownership of fd on all paths.
private def aboveStdio (fd : Fd) : F (Option Fd) := do
  if fd >= 3 then return some fd
  let moved ← intr (FreeSys.call (PolyOp.acquire (.dupFrom fd 3 true)).toSys hIo) 8
  closeFd fd
  match moved with
  | .ok f => return some f
  | _ => return none

private def spawn {name : ExplicitName} (exe : Executable name) (mode : Mode) : F (Except String (Fd × Fd)) := do
  let program := exe.program
  let .ok (sock, other) ← intr (FreeSys.call
      (PolyOp.acquire (.socketPair false false true)).toSys hNet) 8
    | return .error "couldn't open plugin socket pair"
  let .ok () ← intr (FreeSys.call (PolyOp.setAttr (.nonblock sock true)).toSys hIo) 8
    | closeFd sock
      closeFd other
      return .error "couldn't configure plugin socket"
  let some peer ← aboveStdio other
    | closeFd sock
      return .error "couldn't prepare plugin descriptors"
  let .ok nullFd ← intr (FreeSys.call (PolyOp.acquire (.openFile none (bytes "/dev/null")
      {access := .writeOnly, cloexec := true} 0)).toSys hFs) 8
    | closeFd sock
      closeFd peer
      return .error "couldn't open /dev/null"
  let some logFd ← aboveStdio nullFd
    | closeFd sock
      closeFd peer
      return .error "couldn't prepare plugin stderr"
  let flag := match mode with
    | .encrypt _ => "--age-plugin=recipient-v1"
    | .decrypt _ => "--age-plugin=identity-v1"
  let spec : SpawnSpec := {
    program, argv := [program, bytes flag],
    fdMap := [(peer, 0), (peer, 1), (logFd, 2)], newProcessGroup := true }
  let child ← intr (FreeSys.call (PolyOp.acquire (.spawnChild spec)).toSys hProc) 8
  closeFd peer
  closeFd logFd
  match child with
  | .ok c => return .ok (c, sock)
  | .err e =>
    closeFd sock
    return .error ("couldn't start plugin: exec failed (errno " ++ toString e.code ++ ")")
  | .wouldBlock _ =>
    closeFd sock
    return .error "couldn't start plugin"

private theorem spawn_ignores_stanzas {name : ExplicitName} (x : Executable name)
    (ss ts : List Stanza) : spawn x (.decrypt ss.length) = spawn x (.decrypt ts.length) := rfl

private def clock : F (Ret Nat) :=
  intr (FreeSys.call (PolyOp.getAttr (.clock false)).toSys hClock) 8

private def again {α : Type} : Ret α → Bool
  | .err .EINTR | .err .EAGAIN | .wouldBlock _ => true
  | _ => false

-- The client side of the socket and the private tty fd are nonblocking.
-- Recompute the wall-time bound after EINTR and readiness races.
private def timed {α : Type} (fd events endNs idleMs : Nat) (op : F (Ret α)) :
    Nat → F (Ret α)
  | 0 => return .err .ETIMEDOUT
  | n+1 => do
    let .ok now ← clock | return .err .EIO
    if now >= endNs then return .err .ETIMEDOUT
    let waitMs := min idleMs ((endNs - now + 999999) / 1000000)
    let polled ← FreeSys.call (PolyOp.await (.poll [{fd, events}] (some waitMs) false)).toSys hIo
    if again polled then return ← timed fd events endNs idleMs op n
    match polled with
    | .ok [mask] =>
      if mask == 0 then return .err .ETIMEDOUT
      if mask &&& (events ||| 24) == 0 then return .err .EIO
      let r ← op
      if again r then timed fd events endNs idleMs op n else return r
    | .err e => return .err e
    | _ => return .err .EIO

private def readSome (fd endNs maxBytes idleMs : Nat) : F (Ret Data) := do
  let r ← timed fd 1 endNs idleMs
    (FreeSys.call (PolyOp.observe (.stream fd maxBytes none)).toSys hIo) 32
  match r with
  | .ok ba => return if ba.size <= maxBytes then .ok ba.data.toList else .err .EIO
  | .err e => return .err e
  | .wouldBlock w => return .wouldBlock w

private def writeSome (fd endNs : Nat) (xs : Data) : F (Ret Nat) := do
  let ba := (xs.take 4096).toByteArray
  let r ← timed (α := Nat) fd 4 endNs 120000
    (FreeSys.call (PolyOp.mutate (.stream fd ba none)).toSys hIo) 32
  match r with
  | .ok n => return if n > 0 && n <= ba.size then .ok n else .err .EIO
  | _ => return r

private def writeSmall (fd endNs : Nat) : Nat → Data → F Bool
  | 0, xs => return xs.isEmpty
  | _+1, [] => return true
  | n+1, xs => do
    let .ok k ← writeSome fd endNs xs | return false
    writeSmall fd endNs n (xs.drop k)

private def put (fd endNs : Nat) (s : String) : F Bool :=
  let xs := bytes s
  writeSmall fd endNs xs.length xs

private def readLine (fd endNs : Nat) : Nat → Nat → Data → F (Option Data)
  | 0, _, _ => return none
  | n+1, left, rev => do
    let .ok chunk ← readSome fd endNs (min 512 (left + 1)) 180000 | return none
    if chunk.isEmpty then return none
    let chars := chunk.takeWhile fun b => b != 10
    if chars.length > left || !(chars.all fun b => b == 9 || (b >= 32 && b != 127)) then
      return none
    if chars.length < chunk.length then
      let line := rev.reverse ++ chars
      if (String.fromUTF8? line.toByteArray).isNone then return none
      return some line
    readLine fd endNs n (left - chars.length) (chars.reverse ++ rev)

private def prompt (name : String) (q : Question) : String :=
  let pre := "age: " ++ name ++ " plugin: "
  match q with
  | .msg m => pre ++ m ++ "\n"
  | .request m _ => pre ++ m ++ ": "
  | .confirm m y no =>
    pre ++ m ++ "\n  y: " ++ y ++ (no.map (fun n => "\n  n: " ++ n)).getD "" ++
      "\nSelect " ++ (if no.isSome then "y or n" else "y") ++ " and press Enter: "

private def uiReply (q : Question) (d : Data) : Stanza :=
  match q with
  | .msg _ => cmd "ok"
  | .request _ _ => cmd "ok" [] d
  | .confirm _ _ no =>
    match (str d).toLower with
    | "y" | "yes" => cmd "ok" ["yes"]
    | "n" | "no" => if no.isSome then cmd "ok" ["no"] else cmd "fail"
    | _ => cmd "fail"

private def onTty (fd endNs : Nat) (name : String) (q : Question) : F (Except String Stanza) := do
  let fail := Except.ok (cmd "fail")
  let .ok saved ← intr (FreeSys.call (PolyOp.getAttr (.ttyAttr fd)).toSys hTty) 8
    | return fail
  if let .msg _ := q then
    let shown ← put fd endNs (prompt name q)
    return .ok (cmd (if shown then "ok" else "fail"))
  let secret := match q with | .request _ s => s | _ => false
  -- Discard stale typeahead before a fresh question. Disable tty-generated
  -- stop/interrupt signals while attributes are borrowed. Never enable echo
  -- when the original mode had disabled it.
  let changed := {saved with icanon := true, icrnl := true, isig := false,
                             echo := saved.echo && !secret}
  let .ok () ← intr (FreeSys.call (PolyOp.setAttr (.ttyAttr fd .flush changed)).toSys hTty) 8
    | return fail
  let shown ← put fd endNs (prompt name q)
  let answer ← if shown then readLine fd endNs (uiLimit + 1) uiLimit [] else pure none
  let restored ← intr (FreeSys.call (PolyOp.setAttr (.ttyAttr fd .flush saved)).toSys hTty) 32
  let .ok () := restored | return .error "couldn't restore terminal settings"
  if secret then
    let _ ← put fd endNs "\n"
    pure ()
  return .ok ((answer.map (uiReply q)).getD (cmd "fail"))

private def interact (endNs : Nat) (name : String) (q : Question) : F (Except String Stanza) := do
  -- Never borrow stdin: it may be a ciphertext stream or plaintext.
  let .ok fd ← intr (FreeSys.call (PolyOp.acquire (.openFile none (bytes "/dev/tty")
      {access := .readWrite, cloexec := true, nonblock := true} 0)).toSys hFs) 8
    | return .ok (cmd "fail")
  let res ← onTty fd endNs name q
  closeFd fd
  return res

structure Channel where
  sock : Fd
  child : Fd
  endNs : Nat
  rxLeft : Nat := wireLimit
  replyLeft : Nat := wireLimit
  commandsLeft : Nat := commandLimit
  unread : Data := []
  acc : Collected := {}
  deriving Inhabited

-- Both exported machines have this exact state type. Once spawned, all
-- normal/error branches carry a child handle until reap, never just a PID.
inductive PluginState where
  | start
  | send (s : Channel) (remaining : Data)
  | receive (s : Channel) (p : Decoder)
  | waitExit (child : Fd) (result : Except String Wrapped) (grace : Nat)
  | reap (child : Fd) (reason : String)
  deriving Inhabited

private abbrev Step := F (PluginState ⊕ Except String Wrapped)

private def forceExit (child : Fd) (reason : String) : Step := do
  let killed ← intr (FreeSys.call (PolyOp.mutate (.signalChild child 9 true)).toSys hProc) 32
  if let .ok () := killed then return .inl (.reap child reason)
  let _ ← intr (FreeSys.call (PolyOp.mutate (.signalChild child 9 false)).toSys hProc) 32
  return .inl (.reap child reason)

private def abortSession (s : Channel) (reason : String) : Step := do
  closeFd s.sock
  forceExit s.child reason

private def resultError (result : Except String Wrapped) (fallback : String) : String :=
  match result with | .error e => e | .ok _ => fallback

private def waitExit (child : Fd) (result : Except String Wrapped) (grace : Nat) : Step := do
  let r ← FreeSys.call (PolyOp.observe (.childReap child true)).toSys hProc
  match r with
  | .ok (some reaped) =>
    closeFd child
    match reaped.status with
    | .exited 0 => return .inr result
    | .exited n => return .inr (.error (resultError result ("plugin exited with status " ++ toString n)))
    | .signaled n => return .inr (.error (resultError result ("plugin terminated by signal " ++ toString n)))
  | .err .ECHILD =>
    closeFd child
    return .inr (.error (resultError result "plugin exit status unavailable"))
  | .err .EINTR | .ok none | .wouldBlock _ =>
    match grace with
    | 0 => forceExit child (resultError result "plugin did not exit")
    | n+1 =>
      let _ ← FreeSys.call (PolyOp.await (.sleep 20000000)).toSys hClock
      return .inl (.waitExit child result n)
  | _ => forceExit child (resultError result "couldn't wait for plugin")

private def reap (child : Fd) (reason : String) : Step := do
  let r ← FreeSys.call (PolyOp.observe (.childReap child false)).toSys hProc
  match r with
  | .err .EINTR => return .inl (.reap child reason)
  | .ok none | .wouldBlock _ | .err .EAGAIN =>
    let _ ← FreeSys.call (PolyOp.await (.sleep 20000000)).toSys hClock
    return .inl (.reap child reason)
  | .ok (some _) | .err .ECHILD =>
    closeFd child
    return .inr (.error reason)
  | .err e =>
    closeFd child
    return .inr (.error (reason ++ "; couldn't reap plugin (errno " ++ toString e.code ++ ")"))

private def sendReply (b64 : Data → String) (s : Channel) (reply : Stanza) : Step := do
  match frame b64 reply with
  | .error e => abortSession s e
  | .ok wire =>
    let n := wire.length
    if n > s.replyLeft then abortSession s "reply budget exceeded"
    else return .inl (.send {s with replyLeft := s.replyLeft - n} wire)

private def endExchange (s : Channel) (result : Except String Wrapped) : Step := do
  if !s.unread.isEmpty then return ← abortSession s "data after done"
  -- Some plugins wait for EOF on stdin before exiting. Half-close first;
  -- a trailing command is invalid even if it straddled a read boundary.
  let shut ← intr (FreeSys.call (PolyOp.release (.sockHalf s.sock false true)).toSys hNet) 8
  match shut with
  | .ok () | .err .ENOTCONN => pure ()
  | _ => return ← abortSession s (resultError result "couldn't close plugin input")
  let last ← readSome s.sock s.endNs 1 2000
  match last with
  | .ok [] =>
    closeFd s.sock
    return .inl (.waitExit s.child result 100)
  | .ok _ => abortSession s "data after done"
  | _ => abortSession s (resultError result "plugin did not close the protocol")

private def received (b64 : Data → String) (unb64 : String → Option Data)
    (name : String) (mode : Mode) (s : Channel) (p : Decoder) (chunk : Data) : Step := do
  match feed b64 unb64 p chunk with
  | .bad e => abortSession s e
  | .more p' => return .inl (.receive {s with unread := []} p')
  | .got command rest =>
    if s.commandsLeft == 0 then return ← abortSession s "too many plugin commands"
    let next := {s with commandsLeft := s.commandsLeft - 1, unread := rest}
    match interpret b64 unb64 mode s.acc command with
    | .invalid e => abortSession next e
    | .done result => endExchange next result
    | .reply ack acc => sendReply b64 {next with acc} ack
    | .ask q =>
      match ← interact s.endNs name q with
      | .ok ack => sendReply b64 next ack
      | .error e => abortSession next e

private def startSession (name : ExplicitName) (mode : Mode) (payload : Data) : Step := do
  match ← resolve name with
  | .error e => return .inr (.error e)
  | .ok path =>
    let .ok now ← clock | return .inr (.error "couldn't read monotonic clock")
    match ← spawn path mode with
    | .error e => return .inr (.error e)
    | .ok (child, sock) =>
      let s := {child, sock, endNs := now + 600000000000 : Channel}
      return .inl (.send s payload)

private def step (b64 : Data → String) (unb64 : String → Option Data)
    (name : ExplicitName) (mode : Mode) (initial : Unit → Except String Data) : PluginState → Step
  | .start => match initial () with
    | .error e => return .inr (.error e)
    | .ok payload => startSession name mode payload
  | .send s [] => return .inl (.receive s {})
  | .send s xs => do
    match ← writeSome s.sock s.endNs xs with
    | .ok n => return .inl (.send s (xs.drop n))
    | .err .ETIMEDOUT => abortSession s "timed out writing to plugin"
    | _ => abortSession s "couldn't write to plugin"
  | .receive s p => do
    if !s.unread.isEmpty then return ← received b64 unb64 name.text mode s p s.unread
    if s.rxLeft == 0 then return ← abortSession s "incoming transcript too large"
    match ← readSome s.sock s.endNs (min 4096 s.rxLeft) 120000 with
    | .ok [] => abortSession s (s.acc.problem.getD "unexpected EOF before done")
    | .ok chunk => received b64 unb64 name.text mode {s with rxLeft := s.rxLeft - chunk.length} p chunk
    | .err .ETIMEDOUT => abortSession s "timed out reading from plugin"
    | _ => abortSession s "couldn't read from plugin"
  | .waitExit c r n => waitExit c r n
  | .reap c e => reap c e

private def exchange (b64 : Data → String) (unb64 : String → Option Data)
    (name value : String) (mode : Mode) (key : Data) (ss : List Stanza) :
    PosixMachine CoreCaps PluginState (Except String Wrapped) :=
  if checked : validName name = true then
    let m : PosixMachine CoreCaps PluginState (Except String Wrapped) :=
      ⟨.start, step b64 unb64 ⟨name, checked⟩ mode (fun _ => phaseOne b64 mode value key ss)⟩
    m.map (fun r => r.mapError (fun e => name ++ " plugin: " ++ e))
  else ⟨.start, fun _ => pure (.inr (.error "invalid plugin name"))⟩

/-- Negotiates extension-labels. A caller combining recipients must compare
    all returned sets, including the implicit sets of its built-in recipients. -/
def wrapLabeled (b64 : Data → String) (unb64 : String → Option Data)
    (name value : String) (isIdentity : Bool) (fileKey : Data) :
    PosixMachine CoreCaps PluginState (Except String Wrapped) :=
  exchange b64 unb64 name value (.encrypt isIdentity) fileKey []

/-- Stanza-only compatibility interface: fail closed rather than discard
    nonempty combination constraints. Use wrapLabeled when aggregating labels. -/
def wrap (b64 : Data → String) (unb64 : String → Option Data)
    (name value : String) (isIdentity : Bool) (fileKey : Data) :
    PosixMachine CoreCaps PluginState (Except String (List Stanza)) :=
  (wrapLabeled b64 unb64 name value isIdentity fileKey).map fun r => do
    let w ← r
    if !w.labels.isEmpty then throw (name ++ " plugin: nonempty recipient labels require label-aware wrapping")
    return w.stanzas

/-- Only the caller-supplied identity selects the binary; every stanza is
    transmitted as data. No match is a successful empty list, not an IPC error. -/
def unwrap (b64 : Data → String) (unb64 : String → Option Data)
    (name value : String) (ss : List Stanza) :
    PosixMachine CoreCaps PluginState (Except String (List Stanza)) :=
  (exchange b64 unb64 name value (.decrypt ss.length) [] ss).map (fun r => r.map Wrapped.stanzas)

theorem invalid_unwrap_has_no_effects (b64 : Data → String) (unb64 : String → Option Data)
    (name value : String) (ss : List Stanza) (h : validName name = false) :
    (unwrap b64 unb64 name value ss).step .start = .pure (.inr (.error "invalid plugin name")) := by
  simp [unwrap, exchange, h, PosixMachine.map]
  rfl

theorem invalid_wrap_has_no_effects (b64 : Data → String) (unb64 : String → Option Data)
    (name value : String) (identity : Bool) (key : Data) (h : validName name = false) :
    (wrap b64 unb64 name value identity key).step .start = .pure (.inr (.error "invalid plugin name")) := by
  simp [wrap, wrapLabeled, exchange, h, PosixMachine.map]
  rfl

end Age.Plugin

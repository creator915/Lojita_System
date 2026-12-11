import Age.Types
import Age.Format
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
namespace Age.Stream

open Age.Types LojitaCtx.Posix

private def chunk : Nat := 65536
private def tagLen : Nat := 16
private def magic := bytes "age-encryption.org/v1"
private def marker := bytes "-----BEGIN AGE ENCRYPTED FILE-----"
private def footerLine := bytes "-----END AGE ENCRYPTED FILE-----"
private def white (b : UInt8) := b == 32 || b == 9 || b == 13 || b == 10

private def wrap (col : Nat) (bs : Data) (acc : Data) : Nat × Data :=
  match bs with
  | [] => (col, acc)
  | b :: more =>
    if col == 63 then wrap 0 more (10 :: b :: acc)
    else wrap (col+1) more (b :: acc)

private def stanzaWire (s : Stanza) (tail : Data) : Data :=
  let (_, rev) := wrap 0 (bytes (Format.b64 s.body)) []
  bytes (String.intercalate " " ("->" :: s.typ :: s.args)) ++
    (10 :: rev.reverseAux (10 :: tail))

private def macFor (c : CryptoOps) (fileKey auth : Data) :=
  c.hmac (c.hkdf fileKey [] (bytes "header")) auth

private def headerWire (c : CryptoOps) (sts : List Stanza) (fileKey nonce : Data) :=
  let auth := magic ++ (10 :: sts.foldr stanzaWire (bytes "---"))
  auth ++ (32 :: (bytes (Format.b64 (macFor c fileKey auth)) ++ (10 :: nonce)))

-- At most two bytes are held across writes. Emit complete triples even
-- when the output line is not yet full (in particular at startup).
private structure Encoder where
  carry : Data := []
  col : Nat := 0

private def armorPart (e : Encoder) (bs : Data) (last : Bool) : Data × Encoder :=
  let raw := e.carry ++ bs
  let n := raw.length
  let (body, carry) := if last then (raw, []) else raw.splitAt (n - n % 3)
  let padding : Data := if last && n % 3 != 0 then List.replicate (3 - n % 3) 61 else []
  let (col, rev) := wrap e.col (bytes (Format.b64 body) ++ padding) []
  let out := if last && col != 0 then 10 :: rev else rev
  (out.reverse, ⟨carry, col⟩)

private def frameNonce (i : Nat) (last : Bool) : Data :=
  toBE 11 i ++ [if last then 1 else 0]

private def payloadKey (c : CryptoOps) (fileKey nonce : Data) :=
  c.hkdf fileKey nonce (bytes "payload")

private def sameMAC : Data → Data → UInt8 → Bool
  | [], [], diff => diff == 0
  | a :: as', b :: bs, diff => sameMAC as' bs (diff ||| (a ^^^ b))
  | _, _, _ => false

-- The decoder cursor is independent of the descriptor. The bytes in
-- Parsed.stream have already passed it; never decode those bytes again.
inductive Cursor where
  | plain
  | detect (whiteRev : Data) (size : Nat)
  | matchBegin (whiteRev seenRev need : Data)
  | opening (lineRev : Data)
  | armor (short : Bool) (lineRev : Data) (len : Nat)
  | trailing (size : Nat)
  | stopped (why : String)
  deriving Repr, Inhabited

inductive Value where
  | written
  | header (p : Parsed) (cursor : Cursor)
  deriving Repr, Inhabited

private inductive Stop where
  | live | eof | fault (msg : String)

private structure Packet where
  cursor : Cursor
  data : Data := []
  stop : Stop := .live

private def armorLine (rev : Data) :=
  match rev with
  | 13 :: more => more.reverse
  | _ => rev.reverse

private def bad (cur : Cursor) (rev : Data) (msg : String) : Packet :=
  ⟨cur, rev.reverse, .fault ("invalid armor: " ++ msg)⟩

-- Pass through binary files unmodified, including whitespace when a marker
-- doesn't match. The armor auto-detection window is 1024 whitespace bytes.
private def feed : Data → Cursor → Data → Packet
  | [], cur, rev => ⟨cur, rev.reverse, .live⟩
  | b :: bs, .plain, rev => ⟨.plain, rev.reverseAux (b :: bs), .live⟩
  | b :: bs, .detect w len, rev =>
    if white b && len < 1024 then feed bs (.detect (b :: w) (len+1)) rev
    else if b == 45 then feed bs (.matchBegin w [b] marker.tail) rev
    else ⟨.plain, w.reverseAux (b :: bs), .live⟩
  | b :: bs, .matchBegin w matched need, rev =>
    match need with
    | t :: ts =>
      if b == t then
        if ts.isEmpty then feed bs (.opening (b :: matched ++ w.takeWhile (· != 10))) rev
        else feed bs (.matchBegin w (b :: matched) ts) rev
      else ⟨.plain, w.reverseAux (matched.reverseAux (b :: bs)), .live⟩
    | [] => ⟨.plain, w.reverseAux (matched.reverseAux (b :: bs)), .live⟩
  | b :: bs, .opening lineRev, rev =>
    if b != 10 then feed bs (.opening (b :: lineRev)) rev
    else
      let line := armorLine lineRev
      if line == marker then feed bs (.armor false [] 0) rev
      else bad (.opening lineRev) rev ("invalid first line: " ++ Format.quoteBytes line)
  | b :: bs, .armor short lineRev len, rev =>
    if b != 10 then
      if len < (if short then 8192 else 66) then feed bs (.armor short (b :: lineRev) (len+1)) rev
      else feed bs (.armor short lineRev len) rev
    else
      let line := armorLine lineRev
      let cur := Cursor.armor short [] 0
      if line == footerLine then feed bs (.trailing 0) rev
      else if short then bad cur rev ("invalid closing line: " ++ Format.quoteBytes line)
      else if line.isEmpty then bad cur rev "empty line in armored data"
      else if line.length > 64 then bad cur rev "column limit exceeded"
      else match Format.armorDecodeLine line with
        | .error e => ⟨cur, rev.reverse, .fault e⟩
        | .ok raw => feed bs (.armor (raw.length < 48) [] 0) (raw.reverseAux rev)
  | b :: bs, .trailing len, rev =>
    if !white b || !bs.all white then bad (.trailing len) rev "trailing data after armored file"
    else if len + bs.length + 1 >= 1024 then bad (.trailing len) rev "too much trailing whitespace"
    else ⟨.trailing (len + bs.length + 1), rev.reverse, .live⟩
  | _ :: _, .stopped why, rev => ⟨.stopped why, rev.reverse, .fault why⟩

private def endInput : Cursor → Packet
  | .plain => ⟨.plain, [], .eof⟩
  | .detect w _ => ⟨.plain, w.reverse, .eof⟩
  | .matchBegin w matched _ => ⟨.plain, w.reverseAux matched.reverse, .eof⟩
  | .opening rev =>
    let line := armorLine rev
    if line == marker then bad (.opening rev) [] "unexpected EOF"
    else bad (.opening rev) [] ("invalid first line: " ++ Format.quoteBytes line)
  | .armor short lineRev len =>
    let cur := Cursor.armor short lineRev len
    if lineRev.isEmpty then bad cur [] "unexpected EOF"
    else
      let p := feed [10] cur []
      match p.cursor, p.stop with
      | .trailing _, .live => {p with stop := .eof}
      | _, .live => {p with stop := .fault "invalid armor: unexpected EOF"}
      | _, _ => p
  | .trailing len => ⟨.trailing len, [], .eof⟩
  | .stopped why => ⟨.stopped why, [], .fault why⟩

private inductive Phase where
  | intro | opening | body

private structure HeaderBuf where
  phase : Phase := .intro
  linesRev : Data := []
  lineRev : Data := []

private def HeaderBuf.raw (h : HeaderBuf) (suffix : Data := []) :=
  h.linesRev.reverseAux (h.lineRev.reverseAux suffix)

private inductive Scan where
  | more (h : HeaderBuf)
  | parseNow (raw : Data)

-- This scan identifies a complete MAC or a definitely malformed line.
-- It never manufactures Parsed or quotes error text. The definitive parse
-- is performed once, not once per fragment of a potentially large header.
private def nextPhase (line : Data) : Phase → Option Phase
  | .intro => if line == magic then some .opening else none
  | .opening =>
    match (str line).splitOn " " with
    | "->" :: ty :: args =>
      let word := fun (s : String) => !s.isEmpty && s.toList.all (fun c => 33 ≤ c.toNat && c.toNat ≤ 126)
      if word ty && args.all word then some .body else none
    | _ => none
  | .body =>
    if line.length > 64 then none
    else match Format.unb64 (str line) with
      | some raw => some (if raw.length == 48 then .body else .opening)
      | none => none

private def scan : Data → Phase → Data → Data → Scan
  | [], ph, doneRev, lineRev => .more ⟨ph, doneRev, lineRev⟩
  | b :: bs, ph, doneRev, lineRev =>
    if b != 10 then scan bs ph doneRev (b :: lineRev)
    else match nextPhase lineRev.reverse ph with
      | some next => scan bs next (10 :: (lineRev ++ doneRev)) []
      | none => .parseNow (doneRev.reverseAux (lineRev.reverseAux (10 :: bs)))

private def parseAt (p : Packet) (raw : Data) : Except String Value :=
  match p.stop with
  | .fault reason =>
    match Format.parseHeaderData raw with
    | .ok h => .ok (.header h (.stopped reason))
    | .error _ => (Format.parseHeaderData raw (some reason)).map (fun h => .header h (.stopped reason))
  | _ => (Format.parseHeaderData raw).map (fun h => .header h p.cursor)

private structure Input where
  fd : Fd
  name : String

private structure Sink where
  fd : Fd
  name : String
  owned : Bool := false

private inductive Target where
  | path (name : String)
  | ready (sink : Sink)

private def targetFor (path : String) : Target :=
  if path == "" || path == "-" then .ready ⟨1, "/dev/stdout", false⟩ else .path path

private def Target.opened : Target → Option Sink
  | .path _ => none
  | .ready s => some s

private structure Codec where
  ops : CryptoOps
  src : Input

private structure Encryptor extends Codec where
  dst : Sink
  key : Data
  enc : Option Encoder
  index : Nat := 0

private inductive Frame where
  | enc (e : Encryptor)
  | nonce (d : Codec) (dst : Target) (fileKey : Data)
  | dec (d : Codec) (dst : Target) (key : Data) (index : Nat)

private def Frame.src : Frame → Input
  | .enc e => e.src
  | .nonce d .. | .dec d .. => d.src

private def Frame.opened : Frame → Option Sink
  | .enc e => some e.dst
  | .nonce _ dst _ | .dec _ dst .. => dst.opened

private def Frame.size : Frame → Nat
  | .enc _ => chunk
  | .dec .. => chunk + tagLen
  | .nonce .. => 16

-- Reversed fragments + cached length: a sequence of short reads never
-- re-copies or re-counts the bytes already collected for this frame.
private structure Block where
  rev : Data := []
  size : Nat := 0

-- Consume directly into reverse storage; no intermediate take/drop list.
private def collect : Nat → Data → Block → Block × Data
  | 0, xs, b => (b, xs)
  | _+1, [], b => (b, [])
  | n+1, x :: xs, b => collect n xs ⟨x :: b.rev, b.size+1⟩

private def fillBlock (limit : Nat) (b : Block) (xs : Data) :=
  collect (limit - b.size) xs b

private theorem collect_bound (n : Nat) (xs : Data) (b : Block) :
    (collect n xs b).1.size ≤ b.size + n := by
  induction n generalizing xs b with
  | zero => simp [collect]
  | succ n ih =>
    cases xs with
    | nil => simp [collect]
    | cons x xs =>
      simpa [collect, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
        ih xs ⟨x :: b.rev, b.size+1⟩

private theorem fillBlock_bound (limit : Nat) (b : Block) (xs : Data) (h : b.size ≤ limit) :
    (fillBlock limit b xs).1.size ≤ limit := by
  have hc := collect_bound (limit - b.size) xs b
  unfold fillBlock
  omega

private theorem collect_conserves (n : Nat) (xs : Data) (b : Block) :
    (collect n xs b).1.rev.reverse ++ (collect n xs b).2 = b.rev.reverse ++ xs := by
  induction n generalizing xs b with
  | zero => rfl
  | succ n ih =>
    cases xs with
    | nil => rfl
    | cons x xs => simpa [collect, List.append_assoc] using ih xs ⟨x :: b.rev, b.size+1⟩

private abbrev Result := Except String Value

private inductive AfterPlain where
  | finish (result : Result)
  | more (d : Codec) (key : Data) (index : Nat) (packet : Packet)

-- Explicit resume points, shared by all three public operations. Only a
-- ready Sink marked owned may be released. No continuations accumulate
-- across frames: sending one block leads directly back to the pump.
inductive State where
  | encInit (c : Codec) (dst : Sink) (sts : List Stanza) (fileKey nonce : Data) (armor : Bool)
  | decInit (c : Codec) (dst : Target) (p : Parsed) (cursor : Cursor) (fileKey : Data)
  | headerRead (src : Input) (cursor : Cursor) (h : HeaderBuf)
  | pump (frame : Frame) (packet : Packet) (buf : Block)
  | checkEnd (src : Input) (dst : Target) (index : Nat) (plain : Data) (packet : Packet)
  | chooseFull (d : Codec) (dst : Target) (key : Data) (index : Nat) (regular final : Data) (packet : Packet)
  | openPlain (path : String) (plain : ByteArray) (after : AfterPlain)
  | send (sink : Sink) (data : ByteArray) (off window : Nat) (next : State)
  | waitFd (fd : Fd) (writing : Bool) (label : String) (sink : Option Sink) (retry : State)
  | finish (sink : Option Sink) (result : Result)
  deriving Inhabited

abbrev Machine := PosixMachine CoreCaps State (Except String Value)

private abbrev Round := FreeSys CoreCaps (State ⊕ Result)

private def go (s : State) : Round := .pure (.inl s)
private def ret (r : Result) : Round := .pure (.inr r)
private def failWith (s : Option Sink) (msg : String) : Round := go (.finish s (.error msg))

private def fdCap : .fdIoCap ∈ CoreCaps := .head _
private def fsCap : .fsPathCap ∈ CoreCaps := .tail _ (.head _)

private def errText : Errno → String
  | .ENOENT => "no such file or directory" | .EINTR => "interrupted system call"
  | .EIO => "input/output error" | .EBADF => "bad file descriptor"
  | .EAGAIN => "resource temporarily unavailable" | .EACCES => "permission denied"
  | .EEXIST => "file exists" | .EXDEV => "invalid cross-device link"
  | .ENOTDIR => "not a directory" | .EISDIR => "is a directory"
  | .EINVAL => "invalid argument" | .EMFILE => "too many open files"
  | .ENOSPC => "no space left on device" | .ESPIPE => "illegal seek"
  | .EROFS => "read-only file system" | .EPIPE => "broken pipe"
  | .ENAMETOOLONG => "file name too long" | .ENOTEMPTY => "directory not empty"
  | .ELOOP => "too many levels of symbolic links" | .ECONNREFUSED => "connection refused"
  | .ETIMEDOUT => "connection timed out" | .EPERM => "operation not permitted"
  | .ENOTTY => "inappropriate ioctl for device" | .ENXIO => "no such device or address"
  | .ERANGE => "numerical result out of range" | .EOPNOTSUPP => "operation not supported"
  | .ENOTCONN => "transport endpoint is not connected" | .EISCONN => "transport endpoint is already connected"
  | .ENOTSOCK => "socket operation on non-socket" | .ESRCH => "no such process"
  | .ECHILD => "no child processes" | .ENOSYS => "function not implemented"
  | .EADDRINUSE => "address already in use" | .other n => "errno " ++ toString n

private def recv (src : Input) (n : Nat) (cur : Cursor) (sink : Option Sink)
    (retry : State) (k : Packet → Round) : Round := do
  let r ← FreeSys.call (PolyOp.observe (.stream src.fd n none)).toSys fdCap
  let pre := match retry with
    | .headerRead _ _ h => match h.phase with
      | .intro => "failed to read header: parsing age header: failed to read intro: "
      | .opening => "failed to read header: parsing age header: failed to read header: "
      | .body => "failed to read header: failed to parse header: failed to read line: "
    | _ => ""
  let label := pre ++ "read " ++ src.name ++ ": "
  match r with
  | .ok bs =>
    if bs.size > n then failWith sink (label ++ errText .EIO)
    else if bs.size == 0 then k (endInput cur)
    else k (feed bs.data.toList cur [])
  | .err .EINTR => go retry
  | .err .EAGAIN | .wouldBlock _ => go (.waitFd src.fd false label sink retry)
  | .err e => failWith sink (label ++ errText e)

private def headerStep (src : Input) (cursor : Cursor) (h : HeaderBuf) : Round :=
  recv src 8192 cursor none (.headerRead src cursor h) fun packet =>
    match scan packet.data h.phase h.linesRev h.lineRev with
    | .parseNow raw => ret (parseAt packet raw)
    | .more h' => match packet.stop with
      | .live => go (.headerRead src packet.cursor h')
      | _ => ret (parseAt packet h'.raw)

private def sendTo (sink : Sink) (bs : ByteArray) (next : State) : State :=
  if bs.size == 0 then next else .send sink bs 0 chunk next

private def sendPlain (sink : Sink) (pt : ByteArray) (after : AfterPlain) : State :=
  let next := match after with
    | .more d key index p => State.pump (.dec d (.ready sink) key index) p {}
    | .finish result => .finish (some sink) result
  sendTo sink pt next

private def releasePlain (dst : Target) (pt : Data) (after : AfterPlain) : Round :=
  match dst with
  | .ready sink => go (sendPlain sink pt.toByteArray after)
  | .path name => go (.openPlain name pt.toByteArray after)

private def encStart (d : Codec) (dst : Sink) (sts : List Stanza) (fileKey nonce : Data)
    (armored : Bool) : Round :=
  let head := headerWire d.ops sts fileKey nonce
  let (wire, enc) := if armored then
    let (out, e) := armorPart {} head false
    (marker ++ (10 :: out), some e)
    else (head, none)
  let e : Encryptor := ⟨d, dst, payloadKey d.ops fileKey nonce, enc, 0⟩
  go (sendTo dst wire.toByteArray (.pump (.enc e) ⟨.plain, [], .live⟩ {}))

private def indexLimit : Nat := 2^88

private def encBlock (e : Encryptor) (p : Packet) (raw : Data) (last : Bool) : Round :=
  if e.index ≥ indexLimit then failWith (some e.dst) "payload chunk counter exhausted"
  else
    let ct := e.ops.aeadEnc e.key (frameNonce e.index last) raw
    let (wire, nextEnc) := match e.enc with
      | none => (ct, none)
      | some arm =>
        let (out, arm') := armorPart arm ct last
        ((if last then out ++ footerLine ++ [10] else out), some arm')
    let next := if last then State.finish (some e.dst) (.ok .written)
      else .pump (.enc {e with index := e.index+1, enc := nextEnc}) p {}
    go (sendTo e.dst wire.toByteArray next)

private def damaged := "failed to decrypt and authenticate payload chunk, file may be corrupted or tampered with"
private def trailing := "trailing data after end of encrypted file"

-- Delay a verified last block until physical EOF (including the armor
-- footer and any trailing whitespace). Only authenticated plaintext is written.
private def releaseLast (dst : Target) (i : Nat) (pt : Data) : Round :=
  if i != 0 && pt.isEmpty then failWith dst.opened "last chunk is empty, try age v1.0.0, and please consider reporting this"
  else releasePlain dst pt (.finish (.ok .written))

private def checkEndStep (src : Input) (dst : Target) (i : Nat) (pt : Data) (p : Packet) : Round :=
  if !p.data.isEmpty then failWith dst.opened trailing
  else match p.stop with
    | .eof => releaseLast dst i pt
    | .fault f => failWith dst.opened f
    | .live =>
      recv src chunk p.cursor dst.opened (.checkEnd src dst i pt p)
        (fun q => go (.checkEnd src dst i pt q))

-- CryptoOps is abstract: a test implementation can accept the same
-- ciphertext under *both* nonce flags. Only in this ambiguous case do we
-- need lookahead to select Format.decryptFile's result for a full frame.
private def chooseFullStep (d : Codec) (dst : Target) (key : Data) (i : Nat) (regular final : Data)
    (p : Packet) : Round :=
  if !p.data.isEmpty then releasePlain dst regular (.more d key (i+1) p)
  else match p.stop with
    | .fault _ => releasePlain dst regular (.more d key (i+1) p)
    | .eof => releaseLast dst i final
    | .live => recv d.src chunk p.cursor dst.opened (.chooseFull d dst key i regular final p)
        (fun q => go (.chooseFull d dst key i regular final q))

private def decFull (d : Codec) (dst : Target) (key : Data) (i : Nat) (ct : Data)
    (p : Packet) : Round :=
  if i ≥ indexLimit then failWith dst.opened "payload chunk counter exhausted"
  else
    -- A full, nonfinal authenticated frame is independently releasable:
    -- no lookahead read of the next (possibly corrupt) frame is needed.
    match d.ops.aeadDec key (frameNonce i false) ct with
    | some pt =>
      if !p.data.isEmpty then releasePlain dst pt (.more d key (i+1) p)
      else match d.ops.aeadDec key (frameNonce i true) ct with
        | none => releasePlain dst pt (.more d key (i+1) p)
        | some final => go (.chooseFull d dst key i pt final p)
    | none => match d.ops.aeadDec key (frameNonce i true) ct with
      | none => failWith dst.opened damaged
      | some pt =>
        if !p.data.isEmpty then failWith dst.opened trailing
        else go (.checkEnd d.src dst i pt p)

private def decShort (d : Codec) (dst : Target) (key : Data) (i : Nat) (b : Block) : Round :=
  if b.size == 0 then failWith dst.opened "unexpected EOF"
  else if b.size < tagLen then failWith dst.opened damaged
  else if i != 0 && b.size == tagLen then failWith dst.opened "last chunk is empty, try age v1.0.0, and please consider reporting this"
  else if i ≥ indexLimit then failWith dst.opened "payload chunk counter exhausted"
  else match d.ops.aeadDec key (frameNonce i true) b.rev.reverse with
    | none => failWith dst.opened damaged
    | some pt => releaseLast dst i pt

private def pumpStep (frame : Frame) (packet : Packet) (b : Block) : Round :=
  let (b', rest) := fillBlock frame.size b packet.data
  let p := {packet with data := rest}
  let getMore := fun (_ : Unit) =>
    recv frame.src chunk p.cursor frame.opened (.pump frame p b')
      (fun q => go (.pump frame q b'))
  match frame with
  | .nonce d dst fileKey =>
    if b'.size == 16 then releasePlain dst [] (.more d (payloadKey d.ops fileKey b'.rev.reverse) 0 p)
    else match p.stop with
      | .live => getMore ()
      | .eof => failWith dst.opened (if b'.size == 0 then "failed to read nonce: EOF"
          else "failed to read nonce: unexpected EOF")
      | .fault f => failWith dst.opened f
  | .enc e =>
    if !rest.isEmpty then encBlock e p b'.rev.reverse false
    else match p.stop with
      | .eof => encBlock e p b'.rev.reverse true
      | .fault f => failWith (some e.dst) f
      | .live => getMore ()
  | .dec d dst key i =>
    if b'.size == chunk + tagLen then decFull d dst key i b'.rev.reverse p
    else match p.stop with
      | .live => getMore ()
      | .eof => decShort d dst key i b'
      | .fault f => failWith dst.opened f

def validHeaderMAC (c : CryptoOps) (p : Parsed) (fileKey : Data) : Bool :=
  sameMAC (macFor c fileKey p.authenticated) p.mac 0

private def step : State → Round
  | .encInit d dst sts fk n arm => encStart d dst sts fk n arm
  | .decInit d dst p cur fk =>
    if validHeaderMAC d.ops p fk then
      go (.pump (.nonce d dst fk) ⟨cur, p.stream, match cur with | .stopped why => .fault why | _ => .live⟩ {})
    else ret (.error "bad header MAC")
  | .headerRead src cur h => headerStep src cur h
  | .pump f p b => pumpStep f p b
  | .checkEnd src dst i pt p => checkEndStep src dst i pt p
  | .chooseFull d dst key i regular final p => chooseFullStep d dst key i regular final p
  | .openPlain path pt after => do
    let flags : OpenFlags := {access := .writeOnly, create := true, trunc := true, cloexec := true}
    let r ← FreeSys.call (PolyOp.acquire (.openFile none (bytes path) flags 0o666)).toSys fsCap
    match r with
    | .ok fd => go (sendPlain ⟨fd, path, true⟩ pt after)
    | .err .EINTR => go (.openPlain path pt after)
    | .err e => ret (.error ("open " ++ path ++ ": " ++ errText e))
    | .wouldBlock _ => ret (.error ("open " ++ path ++ ": " ++ errText .EAGAIN))
  | .send s data off window next => do
    let limit := min data.size (off+window)
    let block := if off == 0 && limit == data.size then data else data.extract off limit
    let r : Ret Nat ← FreeSys.call (PolyOp.mutate (.stream s.fd block none)).toSys fdCap
    let retry := State.send s data off window next
    let label := "write " ++ s.name ++ ": "
    match r with
    | .ok n =>
      if n == 0 || n > block.size then failWith (some s) (label ++ errText .EIO)
      else if off+n == data.size then go next
      else
        -- Adapt after short writes instead of copying the entire unwritten
        -- suffix on every retry of a nearly-full pipe.
        let window' := if n < block.size then n else min chunk (2*n)
        go (.send s data (off+n) window' next)
    | .err .EINTR => go retry
    | .wouldBlock _ | .err .EAGAIN => go (.waitFd s.fd true label (some s) retry)
    | .err e => failWith (some s) (label ++ errText e)
  | .waitFd fd writing label owner retry => do
    let r ← FreeSys.call (PolyOp.await (.poll [{ fd, events := if writing then 4 else 1 }] none false)).toSys fdCap
    match r with
    | .ok _ => go retry
    | .err .EINTR | .wouldBlock _ | .err .EAGAIN => go (.waitFd fd writing label owner retry)
    | .err e => failWith owner (label ++ errText e)
  | .finish owner result => do
    let some s := owner | ret result
    if !s.owned then ret result
    else
      -- Never retry close on EINTR: the slot may already be released.
      let r ← FreeSys.call (PolyOp.release (.fd s.fd)).toSys fdCap
      match result, r with
      | .ok _, .err e => ret (.error ("close " ++ s.name ++ ": " ++ errText e))
      | .ok _, .wouldBlock _ => ret (.error ("close " ++ s.name ++ ": " ++ errText .EAGAIN))
      | _, _ => ret result

def encrypt (c : CryptoOps) (sts : List Stanza) (fileKey nonce : Data) (armor : Bool)
    (inputFd outputFd : Fd) (inName outName : String) : Machine :=
  ⟨.encInit ⟨c, inputFd, inName⟩ ⟨outputFd, outName, false⟩ sts fileKey nonce armor, step⟩

def readHeader (fd : Fd) (inName : String) : Machine :=
  ⟨.headerRead ⟨fd, inName⟩ (.detect [] 0) {}, step⟩

def decrypt (c : CryptoOps) (p : Parsed) (cursor : Cursor) (fileKey : Data) (inputFd : Fd)
    (inName outPath : String) : Machine :=
  ⟨.decInit ⟨c, inputFd, inName⟩ (targetFor outPath) p cursor fileKey, step⟩

theorem badMAC_no_syscall (c : CryptoOps) (p : Parsed) (cur : Cursor) (fileKey : Data)
    (fd : Fd) (inName outPath : String) (bad : validHeaderMAC c p fileKey = false) :
    let m := decrypt c p cur fileKey fd inName outPath
    m.step m.init = .pure (.inr (.error "bad header MAC")) := by
  simp [decrypt, step, bad, ret]

end Age.Stream

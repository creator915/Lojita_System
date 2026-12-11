import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Oracle.Spec
import LojitaCtx.Oracle.PosixFunctor
import LojitaSys.Scope.ScopedPath
import LojitaSys.Component.Spec
import LojitaSys.Ui.Base

namespace LojitaSys.Catalog.UiTools
open LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle
open LojitaSys.Scope.ScopedPath LojitaSys.Component.Spec LojitaSys.Ui.Base

/-- Inputs for one local browser observation. Supply exactly one of `html` and `url`. -/
structure UiRenderProbeArgs where
  /-- Inline UTF-8 HTML to atomically materialize in a fresh scratch directory. Use this for raw markup and scripts. -/
  html : String := ""
  /-- Initial target instead of html: canonical loopback HTTP with explicit port and optional path, or data:text/html, with percent-encoded markup. No file URLs. -/
  url : String := ""
  /-- Viewport width in CSS pixels, from 1 through 4096. -/
  width : Nat := 1280
  /-- Viewport height in CSS pixels, from 1 through 4096. -/
  height : Nat := 800
  /-- Chromium virtual-time allowance in milliseconds (at most 120000); distinct from the wall timeout. -/
  virtualTimeBudgetMs : Nat := 1500
  /-- Optional non-hidden relative .png destination under .node/scratch. Parent directories are created without following symlinks. -/
  screenshotRel : String := ""
  /-- Literal substrings all required in the complete UTF-8 DOM serialization (not just the preview). -/
  expectSubstrings : List String := []
  /-- Literal substrings none of which may occur in the complete DOM serialization. -/
  forbidSubstrings : List String := []
  /-- Shared wall-clock deadline for DOM and optional screenshot loads, in milliseconds (1–120000). -/
  timeoutMs : Nat := 20000
  deriving Repr, Inhabited

/-- Inputs for a parent-authorized sealed server integration test. -/
structure UiServerVerifyArgs where
  /-- Safe relative staged executable under .node/testbed, or cas:<binBlobHash>. Relative executables must match the sealed CAS bytes. -/
  exeRel : String
  /-- Lowercase 64-hex SHA-256 of the executable blob; checked with entry at the resident seal ledger. -/
  binBlobHash : String
  /-- Fully qualified PosixMachine entry name recorded in the ExeSeal. -/
  entry : String
  /-- Server arguments after argv[0], e.g. ["--port", "18787"]. No shell or implicit port argument. -/
  args : List String := []
  /-- Local TCP port to probe on 127.0.0.1 (1–65535); must be available before launch. -/
  port : Nat := 18787
  /-- Absolute path component at that origin (e.g. /app); no authority, query, fragment or traversal. -/
  path : String := "/"
  /-- Startup grace period in milliseconds within the shared deadline; early server exit is an error. -/
  startupWaitMs : Nat := 1500
  /-- Viewport width in CSS pixels, from 1 through 4096. -/
  width : Nat := 1280
  /-- Viewport height in CSS pixels, from 1 through 4096. -/
  height : Nat := 800
  /-- Chromium virtual-time allowance in milliseconds, at most 120000. -/
  virtualTimeBudgetMs : Nat := 2000
  /-- Optional non-hidden relative .png path under .node/scratch for the fresh screenshot. -/
  screenshotRel : String := ""
  /-- Literal strings that must all occur in the complete rendered DOM. -/
  expectSubstrings : List String := []
  /-- Literal strings that must all be absent from the complete rendered DOM. -/
  forbidSubstrings : List String := []
  /-- Shared startup and browser wall timeout, milliseconds (1–120000); expiry preempts process groups. -/
  timeoutMs : Nat := 30000
  deriving Repr, Inhabited

private def hIo : .fdIoCap ∈ CoreCaps := .head _
private def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
private def hNet : .netCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.head _)))
private def hClock : .clockCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
private def hProc : .procCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

private def b (s : String) : Bytes := s.toUTF8.data.toList
private abbrev X := ExceptT String (FreeSys CoreCaps)
private abbrev Job (S A : Type) := PosixMachine CoreCaps S (Except String A)

private def fromRet (op : String) : Ret A → Except String A
  | .ok a => .ok a
  | .err e => .error (op ++ ": " ++ reprStr e)
  | .wouldBlock _ => .error (op ++ ": would block")

private def need (label : String) (p : FreeSys CoreCaps (Ret A)) : X A :=
  ExceptT.mk (fromRet label <$> p)

private def once (a : X A) : Job Unit A := PosixMachine.ofFree a.run

private def next (j : Job S A) (k : A → Job T B) :=
  j.bind fun r => PosixMachine.doneOr (A := Except String B) <| match r with
    | .ok a => .inr (k a)
    | .error e => .inl (.error e)

private def loopX (s : S) (f : S → X (S ⊕ A)) : Job S A :=
  ⟨s, fun t => (f t).run.bind fun
    | .error e => pure (.inr (.error e))
    | .ok (.inr a) => pure (.inr (.ok a))
    | .ok (.inl u) => pure (.inl u)⟩

private def withResource (get : Job R A) (use : A → Job S B) (release : A → Job T Unit) :=
  next get fun a => (use a).bind fun result =>
    (release a).map fun cleanup => cleanup.bind fun _ => result

private def closeFd (fd : Fd) : X Unit :=
  need "close" (FreeSys.call (PolyOp.release (.fd fd)).toSys hIo)

private def withFdX (get : X Fd) (use : Fd → X A) : X A := do
  let fd ← get
  ExceptT.mk do
    let result ← (use fd).run
    -- This continuation may transfer a live child or another owned fd. Never lose that
    -- handle to a late close error on its auxiliary descriptor.
    let _ ← (closeFd fd).run
    return result

private def withFdJob (get : X Fd) (use : Fd → Job S A) :=
  withResource (once get) use (fun fd => once (closeFd fd))

private def openAt (dir : DirFd) (path : Bytes) (flags : OpenFlags) (mode : Nat := 0) : X Fd :=
  need "openat" (FreeSys.call (PolyOp.acquire (.openFile dir path {flags with nofollow := true, cloexec := true} mode)).toSys hFs)

private def mkdirAt (d : Fd) (name : Bytes) (existOk : Bool) : X Unit := ExceptT.mk do
  let r ← FreeSys.call (PolyOp.mutate (.graph (.mkdir (some d) name 0o700))).toSys hFs
  match r with
  | .err .EEXIST => if existOk then return .ok () else return .error "scratch name collision"
  | other => return fromRet "mkdirat" other

private def childDir (d : Fd) (name : Bytes) (create : Bool) : X Fd := do
  if create then mkdirAt d name true
  openAt (some d) name {directory := true}

private def withDirs (d : Fd) (create : Bool) (cs : List Bytes) (use : Fd → X A) : X A :=
  match cs with
  | [] => use d
  | c :: rest => withFdX (childDir d c create) fun fd => withDirs fd create rest use

private def nodeSubdir (ctx : NodeRuntimeCtx) (name : String) (create : Bool) : X Fd :=
  withFdX (openAt none ctx.nodeDir {directory := true}) fun n =>
    withDirs n create [b ".node"] fun d => childDir d (b name) create

private def nowMs : X Nat := do
  let ns : Nat ← need "monotonic clock" (FreeSys.call (PolyOp.getAttr (.clock false)).toSys hClock)
  return ns / 1000000

private def remaining (deadline : Nat) : X Nat := do
  let now ← nowMs
  if now ≥ deadline then throw "TIMEOUT"
  return deadline - now

private def hexDigit (v : Nat) : UInt8 := UInt8.ofNat (if v < 10 then 48 + v else 55 + v)

private def hexPair (c : UInt8) : Bytes := [hexDigit (c.toNat / 16), hexDigit (c.toNat % 16)]

private structure RunDir where
  scratch : Fd
  fd : Fd
  name : Bytes
  abs : Bytes
  deadline : Nat

private def newRun (ctx : NodeRuntimeCtx) (d : Fd) (ms : Nat) : X RunDir := do
  let deadline := (← nowMs) + ms
  let nonce ← need "getrandom" (FreeSys.call (PolyOp.observe (.entropy 16)).toSys hClock)
  if nonce.size != 16 then throw "short scratch nonce"
  let name := b ".ui-" ++ nonce.data.toList.flatMap hexPair
  mkdirAt d name false
  try
    let fd ← childDir d name false
    return ⟨d, fd, name, ctx.nodeDir ++ b "/.node/scratch/" ++ name, deadline⟩
  catch e =>
    let _ ← liftM (FreeSys.call (PolyOp.mutate (.graph (.unlink (some d) name true))).toSys hFs)
    throw e

/- Descriptor-relative postorder cleanup. No path returned by Chromium is resolved as an absolute
   path. Every open directory has a pending close, even when enumeration or unlink fails. -/
private inductive Sweep
  | scan (fd : Fd)
  | visit (parent : Fd) (entry : DirEntry)
  | finish (parent fd : Fd) (name : Bytes)

private def removeAt (d : Fd) (name : Bytes) (dir : Bool) : X Unit :=
  need "unlinkat" (FreeSys.call (PolyOp.mutate (.graph (.unlink (some d) name dir))).toSys hFs)

private def cleanRun (w : RunDir) :=
  let start := [Sweep.scan w.fd, .finish w.scratch w.fd w.name]
  loopX (start, (true : Bool)) fun (todo, good) => do
    match todo with
    | [] => if good then return .inr () else throw "SCRATCH_CLEANUP_FAILED"
    | task :: rest =>
      match task with
      | .scan fd =>
        match ← liftM (FreeSys.call (PolyOp.observe (.dirEntries fd 128)).toSys hFs) with
        | .ok [] => return .inl (rest, good)
        | .ok es =>
          let live := es.filter (fun e => e.name != [46] && e.name != [46,46])
          return .inl (live.map (.visit fd ·) ++ task :: rest, good)
        | .err .EINTR => return .inl (todo, good)
        | _ => return .inl (rest, false)
      | .visit p e =>
        if e.kind == .directory then
          match ← liftM (childDir p e.name false).run with
          | .ok fd => return .inl (.scan fd :: .finish p fd e.name :: rest, good)
          | .error _ => return .inl (rest, false)
        else
          let r ← liftM (removeAt p e.name false).run
          return .inl (rest, good && r.isOk)
      | .finish p fd name =>
        let c ← liftM (closeFd fd).run
        let u ← liftM (removeAt p name true).run
        return .inl (rest, good && c.isOk && u.isOk)

private def withRun (ctx : NodeRuntimeCtx) (ms : Nat) (use : RunDir → Job S A) :=
  withFdJob (nodeSubdir ctx "scratch" true) fun scratch =>
    withResource (once (newRun ctx scratch ms)) use cleanRun

private def makeSpec (a : UiRenderProbeArgs) : Except String UiProbeSpec := do
  if a.html.isEmpty == a.url.isEmpty then throw "supply exactly one of html and url"
  if a.html.utf8ByteSize > 2097152 || a.url.utf8ByteSize > 98304 then throw "input too large"
  if a.width == 0 || a.width > 4096 || a.height == 0 || a.height > 4096 then throw "invalid viewport"
  if a.timeoutMs == 0 || a.timeoutMs > 120000 || a.virtualTimeBudgetMs > 120000 then throw "invalid time budget"
  let some target := UiTargetUrl.parse (if a.html.isEmpty then a.url else "page.html")
    | throw "TARGET_DENIED: expected local HTTP or data:text/html, URL"
  if a.html.isEmpty then
    match target with
    | .scratchHtml _ => throw "TARGET_DENIED: use html for scratch files"
    | _ => pure ()
  let mode ←
    if a.screenshotRel.isEmpty then pure UiProbeMode.dom
    else if h : safeRel a.screenshotRel && a.screenshotRel.endsWith ".png" then pure (.domAndPng ⟨_, h⟩)
    else throw "INVALID_SCREENSHOT_PATH"
  return ⟨target, mode, a.width, a.height, a.virtualTimeBudgetMs, a.timeoutMs,
    a.expectSubstrings.map .contains ++ a.forbidSubstrings.map .excludes⟩

private def exclusive : OpenFlags := {access := .writeOnly, create := true, excl := true}

private def renameAt (src : Fd) (a : Bytes) (dst : Fd) (z : Bytes) : X Unit :=
  need "renameat" (FreeSys.call (PolyOp.mutate (.graph (.rename (some src) a (some dst) z false false))).toSys hFs)

private def fileUrl (abs : Bytes) : Bytes :=
  b "file://" ++ abs.flatMap fun c =>
    if c == 47 || nameChar (Char.ofNat c.toNat) then [c] else 37 :: hexPair c

private def pageUrl (w : RunDir) (s : UiProbeSpec) (html : String) :=
  PosixMachine.doneOr (A := Except String Bytes) <| match s.target with
    | .scratchHtml rel =>
      .inr <| next (withFdJob (openAt (some w.fd) (b "page.tmp") exclusive 0o600) fun fd =>
        (writeAll hIo {fd, remaining := b html}).map (fun r => fromRet "write HTML" r.1)) fun _ =>
          once do
            renameAt w.fd (b "page.tmp") w.fd (b rel.val)
            return fileUrl (w.abs ++ [47] ++ b rel.val)
    | t => .inl (.ok (b t.spelling))

private def chrome := b "/opt/lojita-ui/chrome-headless-shell-linux64/chrome-headless-shell"

private def spawn (w : RunDir) (prog : Bytes) (args : List Bytes) (out : Option Fd) (err : Option Fd := none) : X Fd :=
  withFdX (openAt none (b "/dev/null") {access := .readWrite}) fun nullFd => do
    let _ ← remaining w.deadline
    let spec : SpawnSpec := {
      program := prog, argv := prog :: args, cwd := some w.abs
      envOverride := some [(b "HOME", w.abs), (b "TMPDIR", w.abs), (b "LC_ALL", b "C.UTF-8"),
        (b "PATH", b "/usr/bin:/bin")]
      fdMap := [(nullFd, 0), (out.getD nullFd, 1), (err.getD nullFd, 2)]
      newProcessGroup := true }
    need "spawnChild" (FreeSys.call (PolyOp.acquire (.spawnChild spec)).toSys hProc)

private def poll (reqs : List PollReq) (ms : Nat) : X (List Nat) := ExceptT.mk do
  let r ← FreeSys.call (PolyOp.await (.poll reqs (some ms) false)).toSys hIo
  match r with
  | .err .EINTR => return .ok []
  | other => return fromRet "ppoll" other

private inductive EndPhase | signal | reap (groupOk : Bool)

/-- Signal before wait: a pollable exited leader still pins the process-group identity.
    Reaping it first and then signalling a numeric PGID would introduce a reuse race. -/
private def retire (fd : Fd) : Job EndPhase Nat :=
  loopX EndPhase.signal fun phase => do
    match phase with
    | .signal =>
      match ← liftM (FreeSys.call (PolyOp.mutate (.signalChild fd 9 true)).toSys hProc) with
      | .err .EINTR => return .inl .signal
      | .ok () | .err .ESRCH => return .inl (.reap true)
      | _ =>
        let _ ← liftM (FreeSys.call (PolyOp.mutate (.signalChild fd 9 false)).toSys hProc)
        return .inl (.reap false)
    | .reap groupOk =>
      let r : Ret (Option ChildReap) ← liftM (FreeSys.call (PolyOp.observe (.childReap fd false)).toSys hProc)
      match r with
      | .err .EINTR | .ok none => return .inl phase
      | _ =>
        closeFd fd
        if !groupOk then throw "GROUP_KILL_FAILED"
        match r with
        | .ok (some cr) =>
          return .inr (match cr.status with | .exited c => c | .signaled sig => 128 + sig)
        | _ => throw "CHILD_REAP_FAILED"

private def browserArgs (w : RunDir) (s : UiProbeSpec) (url : Bytes) (png : Bool) : List Bytes :=
  [b "--no-sandbox", b "--disable-gpu", b "--disable-dev-shm-usage", b "--no-first-run",
   b "--disable-breakpad", b "--disable-background-networking", b "--disable-quic",
   b "--proxy-server=http://ui-egress.invalid:9",
   b "--proxy-bypass-list=<-loopback>;127.0.0.1;localhost",
   b "--host-resolver-rules=MAP * ~NOTFOUND, EXCLUDE localhost, EXCLUDE 127.0.0.1",
   b "--force-webrtc-ip-handling-policy=disable_non_proxied_udp",
   b "--user-data-dir=" ++ w.abs ++ b "/profile",
   b ("--window-size=" ++ toString s.width ++ "," ++ toString s.height),
   b ("--virtual-time-budget=" ++ toString s.virtualTimeBudgetMs),
   if png then b "--screenshot=" ++ w.abs ++ b "/capture.png" else b "--dump-dom", url]

private def outputPipe (use : Fd → X A) : X (Fd × A) := do
  let (rd, wr) : Fd × Fd ← need "pipe" (FreeSys.call (PolyOp.acquire (.pipe false true)).toSys hIo)
  try
    -- Only the reader is nonblocking. Chromium sees ordinary blocking output descriptors.
    need "nonblocking reader" (FreeSys.call (PolyOp.setAttr (.nonblock rd true)).toSys hIo)
    let a ← use wr
    let _ ← liftM (closeFd wr).run
    return (rd, a)
  catch e =>
    let _ ← liftM (closeFd wr).run
    let _ ← liftM (closeFd rd).run
    throw e

private structure Capture where
  dom : ByteArray := ByteArray.empty
  logTail : ByteArray := ByteArray.empty
  domEof : Bool := false
  logEof : Bool := false

private def drain (st : Capture) (fd mask : Nat) (log : Bool) : X Capture := do
  if mask == 0 then return st
  let rd : Ret ByteArray ← liftM (FreeSys.call (PolyOp.observe (.stream fd 65536 none)).toSys hIo)
  match rd with
  | .ok chunk =>
    if chunk.isEmpty then
      return if log then {st with logEof := true} else {st with domEof := true}
    if log then
      let buf := st.logTail ++ chunk
      return {st with logTail := buf.extract (buf.size - 4096) buf.size}
    if st.dom.size + chunk.size > 4194304 then throw "DOM_LIMIT: full serialization exceeds 4 MiB"
    return {st with dom := st.dom ++ chunk}
  | .err .EINTR | .err .EAGAIN | .wouldBlock _ => return st
  | .err e => throw ("BROWSER_PIPE_READ: " ++ reprStr e)

private def capture (deadline : Nat) (child : Option Fd) (stdout stderr : Fd) (init : Capture) :=
  loopX init fun st => do
    if child.isNone && st.domEof && st.logEof then return .inr st
    let ms ← remaining deadline
    let leaders : List PollReq := child.toList.map (fun fd => {fd, events := 1})
    let reqs := leaders ++ (if st.domEof then [] else [{fd := stdout, events := 1}]) ++
      (if st.logEof then [] else [{fd := stderr, events := 1}])
    let masks ← poll reqs ms
    if masks.any (fun m => m &&& 32 != 0) then throw "POLLNVAL"
    let base := leaders.length
    let om := if st.domEof then 0 else masks[base]?.getD 0
    let em := if st.logEof then 0 else masks[if st.domEof then base else base+1]?.getD 0
    let st ← drain st stdout om false
    let st ← drain st stderr em true
    -- Switch to teardown as soon as the pidfd is ready, even if a helper still holds a
    -- pipe writer. A second (pipes-only) pass after the group signal drains through EOF.
    if child.isSome && masks[0]?.getD 0 != 0 then return .inr st
    return .inl st

private structure BrowserExit where
  code : Nat
  dom : ByteArray
  note : String

private def collect (w : RunDir) (out err child : Fd) :=
  (capture w.deadline (some child) out err {}).bind fun before =>
    (retire child).bind fun status =>
      let prep := status.bind fun code => before.map (fun st => (code, st))
      PosixMachine.doneOr (A := Except String BrowserExit) <| match prep with
        | .error e => .inl (.error e)
        | .ok (code, st) =>
          .inr <| (capture w.deadline none out err st).map fun final => final.map fun done =>
            let diagnostic := if code == 0 then "" else
              "CHROMIUM_STDERR: " ++ ((String.fromUTF8? done.logTail).getD "(invalid UTF-8)")
            ⟨code, done.dom, diagnostic⟩

private def browser (w : RunDir) (s : UiProbeSpec) (url : Bytes) (png : Bool) :=
  let launch := outputPipe fun out => outputPipe fun err =>
    spawn w chrome (browserArgs w s url png) (some out) (some err)
  next (once launch) fun (out, err, child) =>
    (collect w out err child).bind fun result =>
      PosixMachine.ofFree (A := Except String BrowserExit) do
        let oc ← (closeFd out).run
        let ec ← (closeFd err).run
        return oc.bind fun _ => ec.bind fun _ => result

private def publish (w : RunDir) (path : String) : X Nat := do
  let some rel := ScopedRelPath.ofString path | throw "INVALID_SCREENSHOT_PATH"
  let bytes ← withFdX (openAt (some w.fd) (b "capture.png") {nonblock := true}) fun fd => do
    let st : StatObs ← need "fstat PNG" (FreeSys.call (PolyOp.getAttr (.stat (.fd fd))).toSys hIo)
    if st.kind != .regular || st.size ≤ 8 then throw "PNG_MISSING_OR_EMPTY"
    let sig : ByteArray ← need "PNG signature" (FreeSys.call (PolyOp.observe (.stream fd 8 (some 0))).toSys hIo)
    if sig.data.toList != [137,80,78,71,13,10,26,10] then throw "INVALID_PNG"
    return st.size
  let (dirs, leaf) := rel.parentAndLeaf
  withDirs w.scratch true (dirs.map PathSeg.bytes) fun parent => do
    match ← liftM (FreeSys.call (PolyOp.getAttr (.stat (.atPath (some parent) leaf.bytes false))).toSys hFs) with
    | .err .ENOENT => pure ()
    | .ok st => if st.kind != .regular then throw "PNG_DEST_NOT_REGULAR"
    | _ => throw "PNG_DEST_STAT_FAILED"
    -- renameat replaces a name, never opens the caller's leaf for writing.
    renameAt w.fd (b "capture.png") parent leaf.bytes
    return bytes

private def shot (w : RunDir) (s : UiProbeSpec) (url : Bytes) (dom : BrowserExit) :=
  PosixMachine.doneOr (A := Except String (Nat × Option Nat × String)) <|
    match s.mode with
    | .dom => .inl (.ok (dom.code, none, dom.note))
    | .domAndPng rel =>
      if dom.code != 0 then .inl (.ok (dom.code, some 0, dom.note))
      else .inr <| next (browser w s url true) fun png => once do
        if png.code != 0 then return (png.code, some 0, png.note)
        return (0, some (← publish w rel.val), "")

private def formatResult (r : UiProbeResult) (note : String := "") : ToolOutcome :=
  let msg := "EXIT=" ++ toString r.exitCode ++ "\nDOM_BYTES=" ++ toString r.domBytes ++
    (match r.pngBytes with | some n => "\nPNG_BYTES=" ++ toString n | none => "") ++
    "\nASSERTIONS=" ++ (if r.passed then "PASS" else "FAIL") ++
    (if note.isEmpty then "" else "\n" ++ note) ++ "\nDOM:\n" ++ r.preview
  if r.passed then .okStr msg else .errStr msg

private def failureCode (reason : String) :=
  if reason == "TIMEOUT" || reason == "SERVER_STARTUP_TIMEOUT" then 124 else 1

private def failedAssertion (dom : String) (checks : List UiAssertion) : Option String :=
  (checks.find? fun a => !a.holds dom).map fun
    | .contains s => "MISSING: " ++ reprStr (s.take 128).toString
    | .excludes s => "FORBIDDEN: " ++ reprStr (s.take 128).toString

private def probe (w : RunDir) (s : UiProbeSpec) (html : String) :=
  next (pageUrl w s html) fun url =>
    next (browser w s url false) fun dump =>
      (shot w s url dump).map fun sr => do
        let (exitCode, pngBytes, reason) := match sr with
          | .ok info => info
          | .error e => (failureCode e, some 0, e)
        let dom := String.fromUTF8? dump.dom
        let serialized := dom.getD ""
        let failure := failedAssertion serialized s.assertions
        let pass := exitCode == 0 && !serialized.isEmpty && failure.isNone
        let note := if !reason.isEmpty then reason else if dom.isNone then "INVALID_DOM_UTF8"
          else if serialized.isEmpty then "EMPTY_DOM" else failure.getD ""
        return formatResult ⟨exitCode, dump.dom.size, pngBytes, pass, (serialized.take 8192).toString⟩ note

private def outcome (png : Bool) : Except String ToolOutcome → ToolOutcome
  | .ok out => out
  | .error e => formatResult ⟨failureCode e, 0, if png then some 0 else none, false, ""⟩ e

private def renderRun (ctx : NodeRuntimeCtx) (a : UiRenderProbeArgs) :=
  PosixMachine.doneOr (A := ToolOutcome) <| match makeSpec a with
    | .error e => .inl (.errStr e)
    | .ok spec => .inr <| (withRun ctx spec.timeoutMs fun w => probe w spec a.html).map
        (outcome (!a.screenshotRel.isEmpty))

/-- Observe a trusted local UI with the pinned headless Chromium binary (direct exec, no shell).
    Supply inline HTML or a validated local/data URL. A PNG uses a second page load sharing the
    same deadline. Groups are preempted and reaped on all paths. The 8192-character preview is
    independent of assertions over the entire DOM; over-limit DOMs fail rather than partially pass.
    Target validation concerns the initial navigation, not an OS sandbox for hostile web content. -/
def uiRenderProbeTool :=
  NativeToolDef.mk "lojita_ui_render_probe" .metaWorkbench
    {opClasses := [.acquire, .release, .observe, .mutate, .getAttr, .setAttr, .await],
     mutatesOutsideSrc := false, spawnsProcesses := true, requiresParentAuth := false}
    renderRun

private def serverInputs (a : UiServerVerifyArgs) : Except String (UiProbeSpec × Option ScopedRelPath) := do
  if a.binBlobHash.length != 64 || !a.binBlobHash.toList.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')) then
    throw "INVALID_BIN_BLOB_HASH"
  if a.entry.isEmpty || a.entry.contains (Char.ofNat 0) then throw "INVALID_SEAL_ENTRY"
  if a.args.any (fun arg => arg.contains (Char.ofNat 0)) then throw "NUL_IN_ARGV"
  if a.port == 0 || a.port > 65535 || !a.path.startsWith "/" || !safeRoute a.path then
    throw "INVALID_LOOPBACK_ROUTE"
  if a.startupWaitMs > 120000 then throw "INVALID_STARTUP_WAIT"
  let selection ←
    if a.exeRel.startsWith "cas:" then
      if a.exeRel == "cas:" ++ a.binBlobHash then pure none else throw "CAS_HASH_MISMATCH"
    else
      if !safeRel a.exeRel then throw "INVALID_TESTBED_PATH"
      let some rel := ScopedRelPath.ofString a.exeRel | throw "INVALID_TESTBED_PATH"
      if rel.hasHiddenSegment then throw "INVALID_TESTBED_PATH"
      pure (some rel)
  let s ← makeSpec {
    url := LoopHost.ipv4.base ++ toString a.port ++ a.path,
    width := a.width, height := a.height, timeoutMs := a.timeoutMs,
    virtualTimeBudgetMs := a.virtualTimeBudgetMs, screenshotRel := a.screenshotRel,
    expectSubstrings := a.expectSubstrings, forbidSubstrings := a.forbidSubstrings}
  return (s, selection)

private abbrev SealState := Unit ⊕ UnixOracleConn ×
  (Except Bytes (KernelReply .sealValid) ⊕ IpcCallState .sealValid ⊕
    (UnixOracleConn × KernelReply .sealValid) × Unit)

private def verifyServerSeal (ctx : NodeRuntimeCtx) (a : UiServerVerifyArgs) : Job SealState Unit :=
  let exeSeal : ExeSeal := {binBlobHash := b a.binBlobHash, entry := b a.entry}
  (runOverUnixOracle hIo hNet ctx.kernelSock (.verifyExeSeal exeSeal)).map fun
    | .ok (.ok true) => Except.ok ()
    | .ok (.ok false) => Except.error "EXE_SEAL_NOT_VERIFIED"
    | .error _ | .ok (.error _) => Except.error "EXE_SEAL_ORACLE_FAILED"

private def regularSize (fd : Fd) : X Nat := do
  let st : StatObs ← need "fstat executable" (FreeSys.call (PolyOp.getAttr (.stat (.fd fd))).toSys hIo)
  if st.kind != .regular || st.size == 0 then throw "NOT_A_REGULAR_EXECUTABLE"
  return st.size

private def openBlob (ctx : NodeRuntimeCtx) (hash : String) : X Fd :=
  withFdX (openAt none ctx.casDir {directory := true}) fun root =>
    withDirs root false [b "blob"] fun d => openAt (some d) (b hash) {nonblock := true}

private def openSelection (ctx : NodeRuntimeCtx) : Option ScopedRelPath → X (Option Fd)
  | none => pure none
  | some rel => withFdX (nodeSubdir ctx "testbed" false) fun tb => do
    let (parents, leaf) := rel.parentAndLeaf
    withDirs tb false (parents.map PathSeg.bytes) fun d =>
      some <$> openAt (some d) leaf.bytes {nonblock := true}

private def readChunk (fd count off : Nat) : X (Option ByteArray) := ExceptT.mk do
  match ← FreeSys.call (PolyOp.observe (.stream fd count (some off))).toSys hIo with
  | .err .EINTR => return .ok none
  | r => return (fromRet "read executable" r).map some

/-- The executable bytes come only from the trusted CAS blob named by the verified seal.
    A relative name is also checked byte-for-byte on a pinned fd. Never exec a mutable alias,
    or trust a .seal sidecar as evidence of its contents. Advance by actual bytes written. -/
private def copyChecked (w : RunDir) (blob dst : Fd) (aliasFd : Option Fd) (size : Nat) :=
  loopX (0 : Nat) fun off => do
    if off == size then return .inr ()
    let _ ← remaining w.deadline
    let some chunk ← readChunk blob (min 65536 (size - off)) off | return .inl off
    if chunk.isEmpty then throw "SHORT_CAS_BLOB"
    let piece? ← match aliasFd with
      | none => pure (some chunk)
      | some fd => do
        let some actual ← readChunk fd chunk.size off | pure none
        if actual.isEmpty then throw "TESTBED_BYTES_DO_NOT_MATCH_SEAL"
        let part := if actual.size == chunk.size then chunk else chunk.extract 0 actual.size
        if part != actual then throw "TESTBED_BYTES_DO_NOT_MATCH_SEAL"
        pure (some part)
    let some piece := piece? | return .inl off
    let written : Ret Nat ← liftM (FreeSys.call (PolyOp.mutate (.stream dst piece (some off))).toSys hIo)
    match written with
    | .err .EINTR => return .inl off
    | .ok n =>
      if n == 0 || n > piece.size then throw "SHORT_EXECUTABLE_WRITE"
      return .inl (off + n)
    | _ => throw "EXECUTABLE_WRITE_FAILED"

private def stageServer (ctx : NodeRuntimeCtx) (w : RunDir) (hash : String) (rel : Option ScopedRelPath) :=
  withFdJob (openBlob ctx hash) fun blob =>
    withResource (once (openSelection ctx rel)) (fun aliasFd =>
      next (once do
        let size ← regularSize blob
        if let some fd := aliasFd then
          if (← regularSize fd) != size then throw "TESTBED_BYTES_DO_NOT_MATCH_SEAL"
        return size) fun size =>
        withFdJob (openAt (some w.fd) (b "server") exclusive 0o700) fun dst =>
          copyChecked w blob dst aliasFd size)
      (fun aliasFd => once (aliasFd.elim (pure ()) closeFd))

private def tcpSocket : X Fd :=
  need "loopback socket" (FreeSys.call (PolyOp.acquire (.socket .inet .stream true true)).toSys hNet)

private def checkAvailable (port : Nat) : X Unit :=
  withFdX tcpSocket fun fd => do
    -- SO_REUSEADDR permits a recently stopped service (TIME_WAIT), not a second listener.
    need "SO_REUSEADDR" (FreeSys.call (PolyOp.setAttr (.sockOptBool fd 2 true)).toSys hNet)
    need "PORT_NOT_AVAILABLE" (FreeSys.call (PolyOp.setAttr (.sockBind fd (.loopback port))).toSys hNet)

private def serverAlive (fd : Fd) (ms : Nat) : X Unit := do
  let masks ← poll [{fd, events := 1}] ms
  if masks.any (· != 0) then throw "SERVER_EXITED"

private def ready (port ms : Nat) : X Bool :=
  withFdX tcpSocket fun fd => do
    let conn : Ret Unit ← liftM (FreeSys.call (PolyOp.setAttr (.sockConnect fd (.loopbackPort port))).toSys hNet)
    match conn with
    | .ok () | .err .EISCONN => return true
    | .err .ECONNREFUSED | .err .EINTR => return false
    | .err (.other 115) | .err .EAGAIN | .wouldBlock _ =>
      let masks ← poll [{fd, events := 4}] ms
      if !masks.any (· != 0) then return false
      let err : Nat ← need "getsockopt(SO_ERROR)" (FreeSys.call (PolyOp.observe (.sockError fd)).toSys hNet)
      return err == 0
    | .err e => throw ("readiness connect: " ++ reprStr e)

private def awaitReady (w : RunDir) (fd port grace : Nat) :=
  next (once nowMs) fun start =>
    let stop := min w.deadline (start + grace)
    loopX () fun () => do
      let _ ← remaining w.deadline
      serverAlive fd 0
      let left := stop - (← nowMs)
      if ← ready port (min left 25) then return .inr ()
      let ms := stop - (← nowMs)
      if ms == 0 then throw "SERVER_STARTUP_TIMEOUT"
      serverAlive fd (min 25 ms)
      return .inl ()

private def serve (ctx : NodeRuntimeCtx) (a : UiServerVerifyArgs) (s : UiProbeSpec)
    (selection : Option ScopedRelPath) :=
  next (verifyServerSeal ctx a) fun _ =>
    withRun ctx s.timeoutMs fun w =>
      next (stageServer ctx w a.binBlobHash selection) fun _ =>
        withResource (once do
          mkdirAt w.fd (b "service") false
          checkAvailable a.port
          spawn {w with abs := w.abs ++ b "/service"} (w.abs ++ b "/server") (a.args.map b) none) (fun child =>
          next (awaitReady w child a.port a.startupWaitMs) fun () =>
            next (probe w s "") fun out => once do
              if !out.isError then serverAlive child 0
              return out)
          (fun child => (retire child).map (fun r => r.map (fun _ => ())))

private def serverRun (ctx : NodeRuntimeCtx) (a : UiServerVerifyArgs) :=
  PosixMachine.doneOr (A := ToolOutcome) <| match serverInputs a with
    | .error e => .inl (.errStr e)
    | .ok (spec, selection) =>
      .inr ((serve ctx a spec selection).map (outcome (!a.screenshotRel.isEmpty)))

/-- Verify a persistent local web server end-to-end. Requires parent integration authority.
    First verify the (blob,entry) seal at kerneld and stage only sealed bytes. Launch the server
    in a fresh process group and scratch cwd, await loopback TCP readiness, then run the same
    DOM/assertion/optional screenshot contract as lojita_ui_render_probe. The server should accept
    a readiness connection followed by page loads. Both process groups are signalled and their
    leaders reaped before returning, including on timeout and assertion failure. -/
def uiServerVerifyTool :=
  NativeToolDef.mk "lojita_ui_server_verify" .metaDeliverable
    {opClasses := [.acquire, .release, .observe, .mutate, .getAttr, .setAttr, .await],
     mutatesOutsideSrc := false, spawnsProcesses := true, requiresParentAuth := true}
    serverRun

end LojitaSys.Catalog.UiTools

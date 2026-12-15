import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Oracle.PosixFunctor
import Ownership.PosixFunctor
import LojitaSys.Scope.ScopedPath
import LojitaSys.Closure.Sha256
import LojitaSys.Chassis.JsonRpc
import LojitaSys.Chassis.ProtocolSpec
import LojitaSys.Chassis.BoundedIo
import LojitaSys.Component.Spec

namespace LojitaSys.Catalog.WorkdirIo
open LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle Ownership.PosixFunctor
open LojitaSys.Scope.ScopedPath LojitaSys.Closure.Sha256
open LojitaSys.Chassis.JsonRpc LojitaSys.Chassis.ProtocolSpec LojitaSys.Chassis.BoundedIo
open LojitaSys.Component.Spec

private def hIo    : .fdIoCap   ∈ CoreCaps := .head _
private def hFs    : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
private def hClock : .clockCap  ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
private def hEnv   : .envCap    ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
private def hProc  : .procCap   ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

def utf8 (s : String) : Bytes :=
  s.toUTF8.data.toList

def bytesToStr (bs : Bytes) : String :=
  (String.fromUTF8? (ByteArray.mk bs.toArray)).getD ""

def natBytes (n : Nat) : Bytes :=
  (toString n).toUTF8.data.toList

def joinPath (dir sub : Bytes) : Bytes :=
  if dir.isEmpty then sub
  else if sub.isEmpty then dir
  else if dir.getLast? == some 47 then dir ++ sub
  else dir ++ [47] ++ sub

private def eitherMach {Δ : List Cap} {S₁ S₂ A : Type} :
    PosixMachine Δ S₁ A ⊕ PosixMachine Δ S₂ A → PosixMachine Δ (S₁ ⊕ S₂) A
  | .inl m =>
    { init := .inl m.init
      step := fun
        | .inl s => (m.step s).bind fun
          | .inl s' => .pure (.inl (.inl s'))
          | .inr a  => .pure (.inr a)
        | .inr _ => .pure (.inl (.inl m.init)) }
  | .inr m =>
    { init := .inr m.init
      step := fun
        | .inr s => (m.step s).bind fun
          | .inl s' => .pure (.inl (.inr s'))
          | .inr a  => .pure (.inr a)
        | .inl _ => .pure (.inl (.inr m.init)) }

private def loopMach {Δ : List Cap} {I S A : Type} (init : I)
    (body : I → PosixMachine Δ S (I ⊕ A)) : PosixMachine Δ (I × S) A where
  init := (init, (body init).init)
  step := fun (i, s) =>
    ((body i).step s).bind fun
      | .inl s'       => .pure (.inl (i, s'))
      | .inr (.inl j) => .pure (.inl (j, (body j).init))
      | .inr (.inr a) => .pure (.inr a)

/- ## 1. Declarative Cleanroom Fixture & Interactive PTY Argument Schemas -/

/-- An input filesystem entry materialized inside the isolated `workDir` before execution.
    Supports regular files (UTF-8 or Base64 binary), empty directories, symlinks, FIFOs,
    custom octal permission bits (`modeOctal`), and custom modification timestamps (`mtimeSec`). -/
structure WorkdirInputFile where
  /-- Safe relative path inside `workDir` (e.g. `sample.elf` or `sub/run.sh`; no leading `/` or `..`). -/
  path          : String
  /-- File contents for `kind = "file"`: UTF-8 text when `isBase64 = false`, or Base64 bytes when `isBase64 = true`. -/
  content       : String := ""
  /-- Set `true` to Base64-decode `content` into raw binary bytes (for ELF, PNG, gzip, zstd, SQLite, WAV, etc.). -/
  isBase64      : Bool := false
  /-- Entry type: `"file"` (default), `"dir"`, `"symlink"`, or `"fifo"`. -/
  kind          : String := "file"
  /-- Optional octal permission mode (e.g. `"0755"`, `"0600"`, `"0444"`, `"0000"`; empty uses `0644`/`0755`). -/
  modeOctal     : String := ""
  /-- Symlink target path when `kind = "symlink"` (e.g. `"target.txt"` or `"../broken"`). -/
  symlinkTarget : String := ""
  /-- Optional Unix epoch seconds for `atime`/`mtime` via `utimensat` (`0` keeps current time). -/
  mtimeSec      : Nat := 0
  deriving Repr, DecidableEq, Inhabited

/-- A safe environment variable override passed to the black-box oracle or sealed deliverable
    (e.g. `RICHGO_FORCE_COLOR`, `LS_COLORS`, `NO_COLOR`, `TZ`, `COLUMNS`, `TERM`, `XDG_CONFIG_HOME`). -/
structure WorkdirEnvVar where
  /-- Valid ASCII environment variable name (blocks `LD_*`, `DYLD_*`, `LOJITA_*`, `PATH`, `BASH_ENV`, `PYTHON*`, `NODE_OPTIONS`, etc.). -/
  key   : String
  /-- UTF-8 environment variable value (must not contain NUL bytes). -/
  value : String
  deriving Repr, DecidableEq, Inhabited

/-- A single timed interactive action for PTY/TUI probing (`pty = true`). Delays are cumulative. -/
structure PtyAction where
  /-- Delay in milliseconds before executing this action (cumulative after spawn / previous action). -/
  delayMs    : Nat := 200
  /-- Keystrokes or bytes written to the PTY master (e.g. `"q"`, `"\u001b[B"`, `"\r"`, `"\u0003"`). -/
  send       : String := ""
  /-- Set `true` to Base64-decode `send` into raw bytes before writing to PTY master. -/
  isBase64   : Bool := false
  /-- If both `resizeRows > 0` and `resizeCols > 0`, resizes PTY (`TIOCSWINSZ`) and sends `SIGWINCH`. -/
  resizeRows : Nat := 0
  /-- New terminal width in columns for mid-session resize. -/
  resizeCols : Nat := 0
  /-- Optional signal name delivered to target process group: `""`, `"INT"`, `"TERM"`, `"HUP"`, or `"WINCH"`. -/
  signal     : String := ""
  deriving Repr, DecidableEq, Inhabited

/-- A declarative, zero-shell Git repository setup action executed inside `/work` before target launch
    (runs direct `execve /usr/bin/git` with `core.hooksPath=/dev/null` and deterministic author/date). -/
structure GitFixtureOp where
  /-- Closed operation: `"init"`, `"initBare"`, `"addAll"`, `"commit"`, `"branch"`, `"checkout"`, `"tag"`, `"remoteAdd"`, or `"push"`. -/
  op     : String
  /-- Optional safe relative subdirectory inside `workDir` (empty targets `workDir` itself). -/
  dirRel : String := ""
  /-- Primary operand: commit message (`commit`), branch/tag/remote name (`branch`/`checkout`/`tag`/`remoteAdd`/`push`). -/
  arg1   : String := ""
  /-- Secondary operand: safe relative remote repo dir (`remoteAdd`) or branch ref (`push`). -/
  arg2   : String := ""
  deriving Repr, DecidableEq, Inhabited

/-- An in-container loopback-only (`127.0.0.1`) mock HTTP/1.1 route served while the target runs. -/
structure MockHttpRoute where
  /-- Request path matcher (exact path like `"/api/v1"`, prefix ending with `"*"` like `"/items/*"`, or `"*"` fallback). -/
  path        : String := "/"
  /-- Optional HTTP method filter (e.g. `"GET"`, `"POST"`; empty matches any method). -/
  method      : String := ""
  /-- HTTP status code (default `200`). -/
  status      : Nat := 200
  /-- Value for `Content-Type` header (default `"text/plain"`). -/
  contentType : String := "text/plain"
  /-- Optional extra response headers (each formatted as `"Header-Name: value"`). -/
  headers     : List String := []
  /-- Response body (UTF-8 text or Base64 bytes when `isBase64 = true`). -/
  body        : String := ""
  /-- Set `true` to Base64-decode `body` into raw response bytes. -/
  isBase64    : Bool := false
  /-- Optional response delay in milliseconds (capped at 5000ms). -/
  delayMs     : Nat := 0
  deriving Repr, DecidableEq, Inhabited

/-- An in-container loopback-only (`127.0.0.1`) TCP/HTTP probe executed against a running target server
    (e.g. `miniserve`, `bore`, `dropbear`, `quinn`). -/
structure LoopbackProbe where
  /-- Milliseconds after target launch before attempting connection (with automatic retry until port listens). -/
  delayMs         : Nat := 300
  /-- Target TCP port on `127.0.0.1` (`1..65535`). -/
  port            : Nat
  /-- Raw TCP/HTTP request payload (e.g. `"GET / HTTP/1.1\r\nHost: localhost\r\nConnection: close\r\n\r\n"`). -/
  request         : String := ""
  /-- Set `true` to Base64-decode `request` into raw binary bytes. -/
  isBase64        : Bool := false
  /-- Timeout in milliseconds for connect+read of this probe (default 2000, max 15000). -/
  readTimeoutMs   : Nat := 2000
  /-- If `true`, sends `SIGINT` to the target process group after this probe completes (cleanly stops servers). -/
  stopTargetAfter : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- A concurrent filesystem mutation executed inside `/work` while the target is running
    (e.g. triggering file-watchers like `entr` or `hwatch`). -/
structure TimedFsEvent where
  /-- Milliseconds after target launch before performing this mutation. -/
  delayMs  : Nat := 300
  /-- Mutation op: `"write"`, `"append"`, `"unlink"`, `"mkdir"`, or `"rename"`. -/
  op       : String
  /-- Safe relative path inside `workDir`. -/
  path     : String
  /-- Destination safe relative path inside `workDir` for `op = "rename"`. -/
  destPath : String := ""
  /-- Content payload for `"write"` / `"append"`. -/
  content  : String := ""
  /-- Set `true` to Base64-decode `content`. -/
  isBase64 : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- Unified request payload executed identically by both `lojita_probe_ref_oracle` and `lojita_test_sealed_exe`. -/
structure CleanroomProbeRequest where
  args            : List String := []
  stdin           : String := ""
  stdinIsBase64   : Bool := false
  stdoutBase64    : Bool := false
  timeoutMs       : Nat := 30000
  workDirRel      : String := ""
  inputFiles      : List WorkdirInputFile := []
  readOutputFiles : List String := []
  env             : List WorkdirEnvVar := []
  pty             : Bool := false
  ptyRows         : Nat := 24
  ptyCols         : Nat := 80
  ptyScript       : List PtyAction := []
  gitOps          : List GitFixtureOp := []
  mockHttpPort    : Nat := 0
  mockHttpRoutes  : List MockHttpRoute := []
  loopbackProbes  : List LoopbackProbe := []
  timedFsEvents   : List TimedFsEvent := []
  deriving Repr, DecidableEq, Inhabited

def CleanroomProbeRequest.needsFixtureInit (r : CleanroomProbeRequest) : Bool :=
  !r.gitOps.isEmpty || (!r.mockHttpRoutes.isEmpty && r.mockHttpPort > 0) ||
  !r.loopbackProbes.isEmpty || !r.timedFsEvents.isEmpty

/- ## 2. Environment Validation, Octal Mode Parsing & Base64 Codec -/

private def isEnvKeyChar (first : Bool) (c : UInt8) : Bool :=
  let n := c.toNat
  (65 ≤ n && n ≤ 90) || (97 ≤ n && n ≤ 122) || n == 95 || (!first && 48 ≤ n && n ≤ 57)

private def hasDotDotSeg (s : String) : Bool :=
  (s.splitOn "/").any (· == "..")

private def isBlockedEnvKey (inContainer : Bool) (k v : String) : Bool :=
  let u := k.toUpper
  if u == "HOME" then
    -- Allow safe container-scoped HOME under `/work` only; always block arbitrary HOME.
    !(inContainer && (v == "/work" || (v.startsWith "/work/" && !hasDotDotSeg v)))
  else
    u.startsWith "LD_" || u.startsWith "DYLD_" || u.startsWith "LOJITA_" ||
    u.startsWith "PYTHON" || u.startsWith "PERL" ||
    u == "PATH" || u == "IFS" || u == "ENV" || u == "BASH_ENV" ||
    u == "GCONV_PATH" || u == "LOCPATH" || u == "NODE_OPTIONS"

/-- Validate and merge user-supplied `WorkdirEnvVar`s onto a base environment list. -/
def mergeSafeEnv (base : List (Bytes × Bytes)) (extra : List WorkdirEnvVar)
    (inContainer : Bool := false) : Except Bytes (List (Bytes × Bytes)) := do
  let mut acc := base
  for ev in extra do
    let kb := utf8 ev.key
    let vb := utf8 ev.value
    match kb with
    | [] => throw (utf8 "INVALID_ENV_KEY: empty")
    | c0 :: cs =>
      if !isEnvKeyChar true c0 || !cs.all (isEnvKeyChar false) then
        throw (utf8 "INVALID_ENV_KEY: " ++ kb)
      if isBlockedEnvKey inContainer ev.key ev.value then
        throw (utf8 "BLOCKED_ENV_KEY: " ++ kb)
      if vb.any (· == 0) then
        throw (utf8 "INVALID_ENV_VALUE_NUL: " ++ kb)
      acc := acc.filter (fun p => p.1 != kb) ++ [(kb, vb)]
  return acc

def parseOctalMode (s : String) : Option FileMode :=
  let t := s.trimAscii.toString
  if t.isEmpty then none
  else
    let bs := utf8 t
    let rec go (acc : Nat) : List UInt8 → Option Nat
      | [] => some (acc &&& 0o7777)
      | c :: rest =>
        if 48 ≤ c.toNat && c.toNat ≤ 55 then go (acc * 8 + (c.toNat - 48)) rest
        else none
    go 0 bs

private def octDigit (n : Nat) : UInt8 :=
  UInt8.ofNat (48 + (n % 8))

def formatOctalMode (m : FileMode) : Bytes :=
  let perm := m &&& 0o7777
  [octDigit (perm / 512), octDigit ((perm / 64) % 8), octDigit ((perm / 8) % 8), octDigit (perm % 8)]

private def b64Val (c : UInt8) : Option Nat :=
  let n := c.toNat
  if 65 ≤ n && n ≤ 90 then some (n - 65)
  else if 97 ≤ n && n ≤ 122 then some (n - 71)
  else if 48 ≤ n && n ≤ 57 then some (n + 4)
  else if n == 43 then some 62
  else if n == 47 then some 63
  else none

private def isWs (c : UInt8) : Bool :=
  c == 32 || c == 9 || c == 10 || c == 13

def decodeBase64Bytes (s : String) : Except Bytes Bytes :=
  let clean := s.toUTF8.data.toList.filter (!isWs ·)
  let rec go (xs : List UInt8) (acc : List UInt8) : Except Bytes Bytes :=
    match xs with
    | [] => .ok acc.reverse
    | a :: b :: c :: d :: rest =>
      match b64Val a, b64Val b with
      | some v0, some v1 =>
        let b0 : UInt8 := UInt8.ofNat ((v0 <<< 2) ||| (v1 >>> 4))
        if c == 61 && d == 61 then
          if rest.isEmpty then .ok (b0 :: acc).reverse
          else .error (utf8 "INVALID_BASE64_PADDING")
        else if d == 61 then
          match b64Val c with
          | some v2 =>
            let b1 : UInt8 := UInt8.ofNat (((v1 &&& 0x0f) <<< 4) ||| (v2 >>> 2))
            if rest.isEmpty then .ok (b1 :: b0 :: acc).reverse
            else .error (utf8 "INVALID_BASE64_PADDING")
          | none => .error (utf8 "INVALID_BASE64_CHAR")
        else
          match b64Val c, b64Val d with
          | some v2, some v3 =>
            let b1 : UInt8 := UInt8.ofNat (((v1 &&& 0x0f) <<< 4) ||| (v2 >>> 2))
            let b2 : UInt8 := UInt8.ofNat (((v2 &&& 0x03) <<< 6) ||| v3)
            go rest (b2 :: b1 :: b0 :: acc)
          | _, _ => .error (utf8 "INVALID_BASE64_CHAR")
      | _, _ => .error (utf8 "INVALID_BASE64_CHAR")
    | _ => .error (utf8 "INVALID_BASE64_LENGTH")
  go clean []

private def b64Chars : Array UInt8 :=
  "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/".toUTF8.data

private def b64Enc (idx : Nat) : UInt8 :=
  b64Chars[idx]?.getD 65

def encodeBase64Bytes (bs : Bytes) : Bytes :=
  let rec go (xs : List UInt8) (acc : List UInt8) : Bytes :=
    match xs with
    | [] => acc.reverse
    | [a] =>
      let n := a.toNat
      let c0 := b64Enc (n >>> 2)
      let c1 := b64Enc ((n &&& 0x03) <<< 4)
      (61 :: 61 :: c1 :: c0 :: acc).reverse
    | [a, b] =>
      let n := (a.toNat <<< 8) ||| b.toNat
      let c0 := b64Enc (n >>> 10)
      let c1 := b64Enc ((n >>> 4) &&& 0x3f)
      let c2 := b64Enc ((n &&& 0x0f) <<< 2)
      (61 :: c2 :: c1 :: c0 :: acc).reverse
    | a :: b :: c :: rest =>
      let n := (a.toNat <<< 16) ||| (b.toNat <<< 8) ||| c.toNat
      let c0 := b64Enc (n >>> 18)
      let c1 := b64Enc ((n >>> 12) &&& 0x3f)
      let c2 := b64Enc ((n >>> 6) &&& 0x3f)
      let c3 := b64Enc (n &&& 0x3f)
      go rest (c3 :: c2 :: c1 :: c0 :: acc)
  go bs []

/- ## 3. Safe Directory Creation, Rich FS Fixture Materialization & Recursive Cleanup -/

private def mkdirIfMissingFree (path : Bytes) (mode : FileMode := 0o755) :
    FreeSys CoreCaps (Except Errno Unit) := do
  match ← FreeSys.call (PolyOp.mutate (.graph (.mkdir none path mode))).toSys hFs with
  | .ok ()        => return .ok ()
  | .err .EEXIST  => return .ok ()
  | .err e        => return .error e
  | .wouldBlock _ => return .error .EAGAIN

private def ensureSegsFree (base : Bytes) (segs : List Bytes) : FreeSys CoreCaps (Except Bytes Bytes) := do
  let mut cur := base
  for seg in segs do
    cur := joinPath cur seg
    match ← mkdirIfMissingFree cur 0o755 with
    | .ok () => pure ()
    | .error _ => return .error (utf8 "MKDIR_FAILED: " ++ cur)
  return .ok cur

/-- Resolve `workDir` for oracle / testbed execution.
    - `workDirRel = ""` -> ephemeral `<tbRoot>/<prefix><stamp>` (`ephemeral = true`).
    - `workDirRel != ""` -> persisted `<nodeDir>/.node/scratch/<rel>` (`ephemeral = false`). -/
def resolveWorkDirFree (nodeDir tbRoot prefixName stamp : Bytes) (workDirRel : String) :
    FreeSys CoreCaps (Except Bytes (Bytes × Bool)) := do
  if workDirRel.isEmpty then
    let workDir := joinPath tbRoot (prefixName ++ stamp)
    match ← mkdirIfMissingFree workDir 0o755 with
    | .ok () => return .ok (workDir, true)
    | .error _ => return .error (utf8 "MKDIR_WORKDIR_FAILED: " ++ workDir)
  else
    match ScopedRelPath.ofBytes (utf8 workDirRel) with
    | none => return .error (utf8 "INVALID_WORKDIR_REL: " ++ utf8 workDirRel)
    | some rel =>
      if rel.hasHiddenSegment then
        return .error (utf8 "HIDDEN_WORKDIR_REL_DENIED: " ++ utf8 workDirRel)
      else
        let dotNode := joinPath nodeDir (utf8 ".node")
        let scratchRoot := joinPath dotNode (utf8 "scratch")
        match ← mkdirIfMissingFree nodeDir 0o755 with
        | .error _ => return .error (utf8 "MKDIR_FAILED: " ++ nodeDir)
        | .ok () =>
          match ← mkdirIfMissingFree dotNode 0o755 with
          | .error _ => return .error (utf8 "MKDIR_FAILED: " ++ dotNode)
          | .ok () =>
            match ← mkdirIfMissingFree scratchRoot 0o755 with
            | .error _ => return .error (utf8 "MKDIR_FAILED: " ++ scratchRoot)
            | .ok () =>
              match ← ensureSegsFree scratchRoot (rel.segments.map (·.bytes)) with
              | .error e => return .error e
              | .ok dirPath => return .ok (dirPath, false)

def writeFileRawMachine (path content : Bytes) (mode : FileMode := 0o644) :=
  let flags : OpenFlags := { access := .writeOnly, create := true, trunc := true, cloexec := true }
  let openAct : FreeSys CoreCaps (Ret Fd) :=
    FreeSys.call (PolyOp.acquire (.openFile none path flags mode)).toSys hFs
  (PosixMachine.ofFree openAct).bind fun oRes =>
    PosixMachine.doneOr (A := Except Bytes Unit) <|
      match oRes with
      | .ok fd =>
        .inr <|
          (writeAll hIo { fd := fd, remaining := content }).bind fun (wRes, _) =>
            PosixMachine.ofFree (A := Except Bytes Unit) do
              let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
              match wRes with
              | .ok () => return .ok ()
              | _      => return .error (utf8 "WRITE_INPUT_FILE_FAILED: " ++ path)
      | _ => .inl (.error (utf8 "OPEN_INPUT_FILE_FAILED: " ++ path))

private def baToBytesWd (ba : ByteArray) : Bytes :=
  let rec go : Nat → Bytes → Bytes
    | 0, acc => acc
    | k + 1, acc =>
      if h : k < ba.size then go k (ba[k] :: acc)
      else go k acc
  go ba.size []

def readFileRawMachine (path : Bytes) :=
  let flags : OpenFlags := { access := .readOnly, cloexec := true }
  let openAct : FreeSys CoreCaps (Ret Fd) :=
    FreeSys.call (PolyOp.acquire (.openFile none path flags 0)).toSys hFs
  (PosixMachine.ofFree openAct).bind fun oRes =>
    PosixMachine.doneOr (A := Except Bytes Bytes) <|
      match oRes with
      | .ok fd =>
        .inr <|
          (LojitaSys.Chassis.JsonRpc.readAllFdMachineBA hIo fd).bind fun ba? =>
            PosixMachine.ofFree (A := Except Bytes Bytes) do
              let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
              match ba? with
              | some ba => return .ok (baToBytesWd ba)
              | none    => return .error (utf8 "READ_OUTPUT_FILE_FAILED: " ++ path)
      | _ => .inl (.error (utf8 "OPEN_OUTPUT_FILE_FAILED: " ++ path))

private def applyPostMetaFree (fullPath : Bytes) (isSymlink : Bool)
    (modeOpt : Option FileMode) (mtimeSec : Nat) : FreeSys CoreCaps Unit := do
  if !isSymlink then
    match modeOpt with
    | some m =>
      let _ ← FreeSys.call (PolyOp.setAttr (.chmod (.atPath none fullPath) m)).toSys hFs
      pure ()
    | none => pure ()
  if mtimeSec > 0 then
    let ts : TimeSpec := .ns (mtimeSec * 1000000000)
    let _ ← FreeSys.call (PolyOp.setAttr (.utimes none (some fullPath) ts ts false)).toSys hFs
    pure ()

/-- Materialize `inputFiles` (regular files, dirs, symlinks, FIFOs, modes, mtimes) inside `workDir`. -/
def materializeInputFilesMachine (workDir : Bytes) (files : List WorkdirInputFile) (inContainer : Bool := true) :=
  loopMach files fun rem =>
    PosixMachine.doneOr (A := List WorkdirInputFile ⊕ Except Bytes Unit) <|
      match rem with
      | [] => .inl (.inr (.ok ()))
      | f :: rest =>
        match ScopedRelPath.ofBytes (utf8 f.path) with
        | none => .inl (.inr (.error (utf8 "INVALID_INPUT_FILE_PATH: " ++ utf8 f.path)))
        | some rel =>
          let modeRes : Except Bytes (Option FileMode) :=
            if f.modeOctal.trimAscii.toString.isEmpty then .ok none
            else
              match parseOctalMode f.modeOctal with
              | some m => .ok (some m)
              | none   => .error (utf8 "INVALID_MODE_OCTAL: " ++ utf8 f.modeOctal)
          match modeRes with
          | .error e => .inl (.inr (.error e))
          | .ok modeOpt =>
            let parentSegs := (rel.segments.map (·.bytes)).dropLast
            let fullPath := joinPath workDir rel.toBytes
            let kindStr := if f.kind.isEmpty then "file" else f.kind.toLower
            if kindStr == "dir" then
              .inr <| eitherMach <| .inl <|
                PosixMachine.ofFree (A := List WorkdirInputFile ⊕ Except Bytes Unit) do
                  match ← ensureSegsFree workDir parentSegs with
                  | .error e => return .inr (.error e)
                  | .ok _ =>
                    match ← mkdirIfMissingFree fullPath (modeOpt.getD 0o755) with
                    | .error _ => return .inr (.error (utf8 "MKDIR_INPUT_DIR_FAILED: " ++ utf8 f.path))
                    | .ok () =>
                      applyPostMetaFree fullPath false modeOpt f.mtimeSec
                      return .inl rest
            else if kindStr == "symlink" then
              if f.symlinkTarget.isEmpty then
                .inl (.inr (.error (utf8 "EMPTY_SYMLINK_TARGET: " ++ utf8 f.path)))
              else if !inContainer && f.symlinkTarget.startsWith "/" then
                .inl (.inr (.error (utf8 "ABS_SYMLINK_DENIED_ON_HOST: " ++ utf8 f.path)))
              else
                .inr <| eitherMach <| .inl <|
                  PosixMachine.ofFree (A := List WorkdirInputFile ⊕ Except Bytes Unit) do
                    match ← ensureSegsFree workDir parentSegs with
                    | .error e => return .inr (.error e)
                    | .ok _ =>
                      let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none fullPath false))).toSys hFs
                      match ← FreeSys.call (PolyOp.mutate (.graph (.symlink (utf8 f.symlinkTarget) none fullPath))).toSys hFs with
                      | .ok () =>
                        applyPostMetaFree fullPath true none f.mtimeSec
                        return .inl rest
                      | _ => return .inr (.error (utf8 "SYMLINK_FAILED: " ++ utf8 f.path))
            else if kindStr == "fifo" then
              .inr <| eitherMach <| .inl <|
                PosixMachine.ofFree (A := List WorkdirInputFile ⊕ Except Bytes Unit) do
                  match ← ensureSegsFree workDir parentSegs with
                  | .error e => return .inr (.error e)
                  | .ok _ =>
                    let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none fullPath false))).toSys hFs
                    match ← FreeSys.call (PolyOp.mutate (.graph (.mkfifo none fullPath (modeOpt.getD 0o644)))).toSys hFs with
                    | .ok () =>
                      applyPostMetaFree fullPath false modeOpt f.mtimeSec
                      return .inl rest
                    | _ => return .inr (.error (utf8 "MKFIFO_FAILED: " ++ utf8 f.path))
            else if kindStr == "file" then
              let decoded : Except Bytes Bytes :=
                if f.isBase64 then decodeBase64Bytes f.content
                else .ok (utf8 f.content)
              match decoded with
              | .error e => .inl (.inr (.error (e ++ utf8 " in " ++ utf8 f.path)))
              | .ok payload =>
                .inr <| eitherMach <| .inr <|
                  (PosixMachine.ofFree (ensureSegsFree workDir parentSegs)).bind fun dRes =>
                    PosixMachine.doneOr (A := List WorkdirInputFile ⊕ Except Bytes Unit) <|
                      match dRes with
                      | .error e => .inl (.inr (.error e))
                      | .ok _ =>
                        .inr <|
                          -- Write with 0o644 first so even `0o444`/`0o000` modeOctal applies cleanly after write!
                          (writeFileRawMachine fullPath payload 0o644).bind fun wRes =>
                            PosixMachine.ofFree (A := List WorkdirInputFile ⊕ Except Bytes Unit) do
                              match wRes with
                              | .error e => return .inr (.error e)
                              | .ok () =>
                                applyPostMetaFree fullPath false modeOpt f.mtimeSec
                                return .inl rest
            else
              .inl (.inr (.error (utf8 "UNSUPPORTED_INPUT_KIND: " ++ utf8 f.kind)))

/- ## 4. Bounded Recursive Listing, ANSI Rendering, Output Capture & Cleanup -/

private structure WorkdirEntryMeta where
  rel           : Bytes
  kind          : FileKind
  mode          : FileMode
  size          : Nat
  symlinkTarget : Bytes := []
  deriving Repr, Inhabited

private def listWorkdirTreeFree (workDir : Bytes) (maxEntries : Nat := 96) :
    FreeSys CoreCaps (List WorkdirEntryMeta) := do
  let mut queue : List (Bytes × Bytes × Nat) := [(workDir, [], 0)]
  let mut found : List WorkdirEntryMeta := []
  let mut steps : Nat := 0
  while steps < 256 do
    steps := steps + 1
    match queue with
    | [] => break
    | (absDir, relPrefix, depth) :: rest =>
      queue := rest
      let dFlags : OpenFlags := { access := .readOnly, directory := true, cloexec := true }
      match ← FreeSys.call (PolyOp.acquire (.openFile none absDir dFlags 0)).toSys hFs with
      | .ok dfd =>
        let r : Ret (List DirEntry) ← FreeSys.call (PolyOp.observe (.dirEntries dfd 256)).toSys hFs
        let _ ← FreeSys.call (PolyOp.release (.fd dfd)).toSys hIo
        match r with
        | .ok entries =>
          let mut subEntries := 0
          for e in entries do
            if e.name != [46] && e.name != [46, 46] && found.length < maxEntries then
              subEntries := subEntries + 1
              let rel := if relPrefix.isEmpty then e.name else joinPath relPrefix e.name
              let abs := joinPath absDir e.name
              let stR : Ret StatObs ← FreeSys.call (PolyOp.getAttr (.stat (.atPath none abs false))).toSys hFs
              match stR with
              | .ok st =>
                if st.kind == .directory then
                  -- Skip giant `.git/` internal listing bloat unless top-level indicator
                  if e.name == utf8 ".git" then
                    found := found ++ [{ rel := rel, kind := .directory, mode := st.mode, size := 0 }]
                  else if depth < 4 then
                    queue := queue ++ [(abs, rel, depth + 1)]
                else if st.kind == .symlink then
                  let rlR : Ret Bytes ← FreeSys.call (PolyOp.getAttr (.readlink none abs)).toSys hFs
                  let tgt := match rlR with | .ok t => t | _ => []
                  found := found ++ [{ rel := rel, kind := .symlink, mode := st.mode, size := st.size, symlinkTarget := tgt }]
                else
                  found := found ++ [{ rel := rel, kind := st.kind, mode := st.mode, size := st.size }]
              | _ => pure ()
          if subEntries == 0 && !relPrefix.isEmpty && found.length < maxEntries then
            let stD : Ret StatObs ← FreeSys.call (PolyOp.getAttr (.stat (.atPath none absDir false))).toSys hFs
            let dm := match stD with | .ok st => st.mode | _ => 0o755
            found := found ++ [{ rel := relPrefix, kind := .directory, mode := dm, size := 0 }]
        | _ => pure ()
      | _ => pure ()
  return found

def isLikelyUtf8Text (bs : Bytes) : Bool :=
  if bs.any (· == 0) then false
  else (String.fromUTF8? (ByteArray.mk bs.toArray)).isSome

private def hexDigitByte (n : Nat) : UInt8 :=
  let v := n % 16
  if v < 10 then UInt8.ofNat (48 + v) else UInt8.ofNat (87 + v)

/-- Escape non-printable / ANSI ESC bytes as `\x1b` etc. so LLMs can inspect raw TUI control sequences cleanly. -/
def escapeControlBytes (bs : Bytes) (maxOut : Nat := 16384) : Bytes :=
  let rec go (rem : Bytes) (acc : Bytes) (n : Nat) : Bytes :=
    if n >= maxOut then acc.reverse
    else
      match rem with
      | [] => acc.reverse
      | c :: cs =>
        let v := c.toNat
        if c == 10 then go cs (10 :: acc) (n + 1)
        else if c == 9 then go cs (9 :: acc) (n + 1)
        else if v < 32 || v == 127 then
          let esc := [hexDigitByte (v % 16), hexDigitByte (v / 16), 120, 92] -- reversed `\xHH`
          go cs (esc ++ acc) (n + 4)
        else go cs (c :: acc) (n + 1)
  go bs [] 0

/-- Strip ANSI CSI (`ESC [ ... final`) and OSC (`ESC ] ... BEL/ST`) sequences for human-readable TUI text preview. -/
def stripAnsiBytes (bs : Bytes) : Bytes :=
  -- mode: 0 = normal, 1 = saw ESC, 2 = in CSI, 3 = in OSC, 4 = OSC saw ESC
  let rec go (mode : Nat) (rem : Bytes) (acc : Bytes) : Bytes :=
    match rem with
    | [] => acc.reverse
    | c :: cs =>
      match mode with
      | 0 =>
        if c == 27 then go 1 cs acc
        else if c == 13 then go 0 cs acc
        else go 0 cs (c :: acc)
      | 1 =>
        if c == 91 then go 2 cs acc      -- '[' CSI
        else if c == 93 then go 3 cs acc -- ']' OSC
        else if c == 40 || c == 41 then  -- charset designate ESC ( X
          match cs with | _ :: cs2 => go 0 cs2 acc | [] => acc.reverse
        else go 0 cs acc
      | 2 =>
        if 0x40 ≤ c.toNat && c.toNat ≤ 0x7E then go 0 cs acc
        else go 2 cs acc
      | 3 =>
        if c == 7 then go 0 cs acc
        else if c == 27 then go 4 cs acc
        else go 3 cs acc
      | _ =>
        if c == 92 then go 0 cs acc else go 3 cs acc
  go 0 bs []

private def formatCapturedFile (rel : Bytes) (raw : Bytes) (maxBytes : Nat) (persistedHint : Bool) : Bytes :=
  let total := raw.length
  let slice := raw.take maxBytes
  let digest := sha256HexBytes raw
  let truncNote : Bytes :=
    if total > maxBytes then
      if persistedHint then
        utf8 "\n... [truncated " ++ natBytes maxBytes ++ utf8 "/" ++ natBytes total ++
        utf8 " bytes; full file persisted in workDirRel under .node/scratch/]"
      else
        utf8 "\n... [truncated " ++ natBytes maxBytes ++ utf8 "/" ++ natBytes total ++
        utf8 " bytes; pass workDirRel to persist and inspect full file via lojita_workbench_run]"
    else []
  if isLikelyUtf8Text slice then
    utf8 "\nFILE " ++ rel ++ utf8 " (" ++ natBytes total ++ utf8 " bytes, sha256=" ++ digest.take 16 ++ utf8 "):\n" ++
      slice ++ truncNote ++ [10]
  else
    let capBin := min maxBytes 65536
    let b64 := encodeBase64Bytes (raw.take capBin)
    let bNote :=
      if total > capBin then
        utf8 "\n... [binary base64 truncated at " ++ natBytes capBin ++ utf8 "/" ++ natBytes total ++ utf8 " raw bytes]"
      else []
    utf8 "\nFILE_BASE64 " ++ rel ++ utf8 " (" ++ natBytes total ++ utf8 " bytes, sha256=" ++ digest ++ utf8 "):\n" ++
      b64 ++ bNote ++ [10]

private def kindTagBytes : FileKind → Bytes
  | .regular   => utf8 "file"
  | .directory => utf8 "dir"
  | .symlink   => utf8 "symlink"
  | .fifo      => utf8 "fifo"
  | .tty       => utf8 "tty"
  | .socket    => utf8 "socket"
  | .block     => utf8 "block"

/-- Inspect `workDir` after child exit: returns `WORKDIR_FILES` (with kind, octal mode, symlink target, size)
    plus inline previews (with SHA-256) of `readOutputFiles` or newly created non-input files. -/
def collectWorkdirOutputsMachine (workDir : Bytes) (workDirRel : String)
    (inputFiles : List WorkdirInputFile) (readOutputFiles : List String) :=
  let persisted := !workDirRel.isEmpty
  let inputRels : List Bytes := inputFiles.filterMap fun f =>
    (ScopedRelPath.ofBytes (utf8 f.path)).map (·.toBytes)
  (PosixMachine.ofFree (listWorkdirTreeFree workDir 96)).bind fun listed =>
    let headerPart : Bytes :=
      (if persisted then utf8 "\nWORKDIR_PERSISTED=.node/scratch/" ++ utf8 workDirRel ++ [10] else []) ++
      (if listed.isEmpty then []
       else
         listed.foldl (init := utf8 "\nWORKDIR_FILES:\n") fun acc em =>
           let symTail := if em.kind == .symlink then utf8 " -> " ++ em.symlinkTarget else []
           acc ++ utf8 "  " ++ em.rel ++ utf8 " [" ++ kindTagBytes em.kind ++
           utf8 " mode=" ++ formatOctalMode em.mode ++ utf8 " " ++
           natBytes em.size ++ utf8 "B]" ++ symTail ++ [10])
    let explicitTargets : List Bytes := readOutputFiles.filterMap fun p =>
      (ScopedRelPath.ofBytes (utf8 p)).map (·.toBytes)
    let (targets, totalBudget) : List Bytes × Nat :=
      if !explicitTargets.isEmpty then
        (explicitTargets.take 16, 262144)
      else
        let newFiles := listed.filterMap fun em =>
          if em.kind == .regular && !(inputRels.any (· == em.rel)) then some em.rel else none
        (newFiles.take 4, 65536)
    (loopMach (targets, totalBudget, headerPart) fun (rem, budget, acc) =>
      PosixMachine.doneOr (A := (List Bytes × Nat × Bytes) ⊕ Bytes) <|
        match rem with
        | [] => .inl (.inr acc)
        | rel :: rest =>
          if budget == 0 then .inl (.inr acc)
          else
            let fullPath := joinPath workDir rel
            .inr <|
              (readFileRawMachine fullPath).map fun rRes =>
                match rRes with
                | .ok raw =>
                  let chunkBudget := min budget 65536
                  let block := formatCapturedFile rel raw chunkBudget persisted
                  let used := min raw.length chunkBudget
                  .inl (rest, budget - used, acc ++ block)
                | .error _ =>
                  .inl (rest, budget, acc ++ utf8 "\nFILE_READ_MISSING " ++ rel ++ [10])
    )

/-- Best-effort bounded recursive removal for ephemeral `workDir` cleanup (handles read-only modes via `chmod`). -/
def rmTreeWorkdirFree (root : Bytes) : FreeSys CoreCaps Unit := do
  let mut toVisit : List (Bytes × Nat) := [(root, 0)]
  let mut dirsToRmdir : List Bytes := []
  let mut steps : Nat := 0
  while steps < 512 do
    steps := steps + 1
    match toVisit with
    | [] => break
    | (d, depth) :: rest =>
      toVisit := rest
      let _ ← FreeSys.call (PolyOp.setAttr (.chmod (.atPath none d) 0o755)).toSys hFs
      dirsToRmdir := d :: dirsToRmdir
      let dFlags : OpenFlags := { access := .readOnly, directory := true, cloexec := true }
      match ← FreeSys.call (PolyOp.acquire (.openFile none d dFlags 0)).toSys hFs with
      | .ok dfd =>
        let r : Ret (List DirEntry) ← FreeSys.call (PolyOp.observe (.dirEntries dfd 256)).toSys hFs
        let _ ← FreeSys.call (PolyOp.release (.fd dfd)).toSys hIo
        match r with
        | .ok entries =>
          for e in entries do
            if e.name != [46] && e.name != [46, 46] then
              let p := joinPath d e.name
              let stR : Ret StatObs ← FreeSys.call (PolyOp.getAttr (.stat (.atPath none p false))).toSys hFs
              match stR with
              | .ok st =>
                if st.kind == .directory && depth < 6 then
                  toVisit := (p, depth + 1) :: toVisit
                else
                  let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none p false))).toSys hFs
                  pure ()
              | _ =>
                let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none p false))).toSys hFs
                pure ()
        | _ => pure ()
      | _ => pure ()
  for d in dirsToRmdir do
    let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none d true))).toSys hFs
    pure ()

/- ## 5. JSON Serialization of In-Container Fixture Plan (`/opt/lojita_probe/plan.json`) -/

private def jStr (s : String) : JVal := .str s
private def jNat (n : Nat) : JVal := .num (toString n)

private def encodeGitOpJson (g : GitFixtureOp) : JVal :=
  .obj [
    ("op",     jStr g.op),
    ("dirRel", jStr g.dirRel),
    ("arg1",   jStr g.arg1),
    ("arg2",   jStr g.arg2)
  ]

private def encodeMockRouteJson (r : MockHttpRoute) : JVal :=
  .obj [
    ("path",        jStr r.path),
    ("method",      jStr r.method),
    ("status",      jNat r.status),
    ("contentType", jStr r.contentType),
    ("headers",     .arr (r.headers.map jStr)),
    ("body",        jStr r.body),
    ("isBase64",    .bool r.isBase64),
    ("delayMs",     jNat r.delayMs)
  ]

private def encodeLoopbackProbeJson (p : LoopbackProbe) : JVal :=
  .obj [
    ("delayMs",         jNat p.delayMs),
    ("port",            jNat p.port),
    ("request",         jStr p.request),
    ("isBase64",        .bool p.isBase64),
    ("readTimeoutMs",   jNat p.readTimeoutMs),
    ("stopTargetAfter", .bool p.stopTargetAfter)
  ]

private def encodeTimedFsJson (ev : TimedFsEvent) : JVal :=
  .obj [
    ("delayMs",  jNat ev.delayMs),
    ("op",       jStr ev.op),
    ("path",     jStr ev.path),
    ("destPath", jStr ev.destPath),
    ("content",  jStr ev.content),
    ("isBase64", .bool ev.isBase64)
  ]

def serializeProbePlanJson (role : ProbeRole) (req : CleanroomProbeRequest) (capMs : Nat) : Bytes :=
  renderJVal <| .obj [
    ("targetExe",      jStr (cleanroomTargetExe role)),
    ("targetArgs",     .arr (req.args.map jStr)),
    ("timeoutMs",      jNat capMs),
    ("gitOps",         .arr (req.gitOps.map encodeGitOpJson)),
    ("mockHttpPort",   jNat req.mockHttpPort),
    ("mockHttpRoutes", .arr (req.mockHttpRoutes.map encodeMockRouteJson)),
    ("loopbackProbes", .arr (req.loopbackProbes.map encodeLoopbackProbeJson)),
    ("timedFsEvents",  .arr (req.timedFsEvents.map encodeTimedFsJson))
  ]

/- ## 6. Unified Cleanroom Container + PTY + Binary-IO Execution Engine -/

private def parseSignalName (s : String) : Except Bytes Nat :=
  let u := s.trimAscii.toString.toUpper
  if u.isEmpty then .ok 0
  else if u == "INT" || u == "SIGINT" then .ok 2
  else if u == "HUP" || u == "SIGHUP" then .ok 1
  else if u == "TERM" || u == "SIGTERM" then .ok 15
  else if u == "WINCH" || u == "SIGWINCH" then .ok 28
  else .error (utf8 "UNSUPPORTED_PTY_SIGNAL: " ++ utf8 s)

private def compilePtyActions (acts : List PtyAction) : Except Bytes (List PtyScheduleStep) := do
  let mut out : List PtyScheduleStep := []
  for a in acts do
    let bs ← if a.isBase64 then decodeBase64Bytes a.send else .ok (utf8 a.send)
    let sig ← parseSignalName a.signal
    out := out ++ [{
      delayMs    := a.delayMs
      sendBytes  := bs
      resizeRows := a.resizeRows
      resizeCols := a.resizeCols
      sigNum     := sig
    }]
  return out

private def lookupEnvBytes (env : List (Bytes × Bytes)) (k : String) : Bytes :=
  let kb := utf8 k
  match env.find? (fun p => p.1 == kb) with
  | some (_, v) => v
  | none        => []

private def parentDirBytes (p : Bytes) : Bytes :=
  match p.reverse.dropWhile (· != 47) with
  | [] => []
  | _ :: revDir => revDir.reverse

private def resolveProbeInitBinFree (ctx : NodeRuntimeCtx) : FreeSys CoreCaps (Option Bytes) := do
  let cands : List Bytes := [
    joinPath (parentDirBytes ctx.orchBinPath) (utf8 "lojita-probe-init"),
    joinPath (joinPath (joinPath ctx.workspaceDir (utf8 ".lojita/active-closures")) ctx.closureTreeHash) (utf8 "bin/lojita-probe-init"),
    joinPath ctx.workspaceDir (utf8 ".lojita/lojita-probe-init")
  ]
  for c in cands do
    if !c.isEmpty then
      match ← FreeSys.call (PolyOp.getAttr (.access none c 1 false)).toSys hFs with
      | .ok () => return some c
      | _      => pure ()
  return none

private def clockNsFree : FreeSys CoreCaps Nat := do
  match ← FreeSys.call (PolyOp.getAttr (.clock false)).toSys hClock with
  | .ok ns => return ns
  | _      => return 0

private def formatStreamOutput (label : String) (raw : Bytes) (forceBase64 : Bool) : Bytes :=
  let capped := raw.take 1048576
  if !forceBase64 && isLikelyUtf8Text capped then
    let truncNote :=
      if raw.length > 1048576 then
        utf8 "\n... [" ++ utf8 label ++ utf8 " truncated at 1048576/" ++ natBytes raw.length ++ utf8 " bytes]\n"
      else []
    utf8 label ++ utf8 ":\n" ++ capped ++ truncNote
  else
    let capBin := min raw.length 262144
    let b64 := encodeBase64Bytes (raw.take capBin)
    let digest := sha256HexBytes raw
    let truncNote :=
      if raw.length > capBin then
        utf8 "\n... [binary base64 truncated at " ++ natBytes capBin ++ utf8 "/" ++ natBytes raw.length ++ utf8 " raw bytes]"
      else []
    utf8 label ++ utf8 "_BASE64 (" ++ natBytes raw.length ++ utf8 " bytes, sha256=" ++ digest ++ utf8 "):\n" ++
      b64 ++ truncNote ++ [10]

private def formatPtyExtraViews (raw : Bytes) : Bytes :=
  if raw.isEmpty then []
  else
    let hasCtrl := raw.any fun c => c == 27 || (c.toNat < 32 && c != 10 && c != 9)
    if !hasCtrl then []
    else
      let esc := escapeControlBytes raw 16384
      let plain := (stripAnsiBytes raw).take 32768
      utf8 "\nPTY_ESCAPED:\n" ++ esc ++
      utf8 "\nPTY_PLAIN_TEXT:\n" ++ plain ++ [10]

/-- Execute a cleanroom black-box oracle (`role = .refOracle`) or sealed deliverable (`role = .sealedExe`)
    under the unified formally-verified isolation, PTY, binary-I/O, rich-FS, and fixture-supervisor engine.
    - When `LOJITA_TASK_IMAGE` is set in host env, executes inside `task_cleanroom_v6` via
      `ProtocolSpec.buildCleanroomDockerArgs` (`--network=none`, `--read-only`, `--cap-drop=ALL`,
      `--security-opt=no-new-privileges:true`, `/workspace` masked for `.sealedExe`, `/workspace/.git` masked for `.refOracle`).
    - When `LOJITA_TASK_IMAGE` is unset, falls back cleanly to host execution with identical PTY/FS/binary-I/O semantics. -/
def runCleanroomProbeMachine (ctx : NodeRuntimeCtx) (tbRoot : Bytes) (role : ProbeRole)
    (hostExeAbs : Bytes) (cleanupHostExe : Bool) (req : CleanroomProbeRequest)
    (failOnNonZero : Bool) :=
  let capMs := if req.timeoutMs == 0 then 30000 else min req.timeoutMs 120000
  let pfx := match role with | .refOracle => utf8 ".oracle_" | .sealedExe => utf8 ".run_"
  let decodedInRes : Except Bytes Bytes :=
    if req.stdinIsBase64 then decodeBase64Bytes req.stdin else .ok (utf8 req.stdin)
  let compiledPtyRes : Except Bytes (List PtyScheduleStep) := compilePtyActions req.ptyScript
  (PosixMachine.ofFree (A := Nat × Bytes × Option Bytes) do
    let ns ← clockNsFree
    let eRes : Ret (List (Bytes × Bytes)) ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
    let env := match eRes with | .ok xs => xs | _ => []
    let taskImg := if !ctx.taskImage.isEmpty then ctx.taskImage else lookupEnvBytes env "LOJITA_TASK_IMAGE"
    let initBin? ← if req.needsFixtureInit then resolveProbeInitBinFree ctx else pure none
    return (ns, taskImg, initBin?)
  ).bind fun (ns, taskImg, initBin?) =>
    let inContainer := !taskImg.isEmpty
    let stamp := natBytes ns
    let cname := utf8 "lojita_probe_" ++ stamp
    let inPath     := joinPath tbRoot (pfx ++ utf8 "in_"     ++ stamp ++ utf8 ".tmp")
    let outPath    := joinPath tbRoot (pfx ++ utf8 "out_"    ++ stamp ++ utf8 ".tmp")
    let errPath    := joinPath tbRoot (pfx ++ utf8 "err_"    ++ stamp ++ utf8 ".tmp")
    let planPath   := joinPath tbRoot (pfx ++ utf8 "plan_"   ++ stamp ++ utf8 ".json")
    let eventsPath := joinPath tbRoot (pfx ++ utf8 "events_" ++ stamp ++ utf8 ".out")
    let prepCheck : Except Bytes (Bytes × List PtyScheduleStep × Bool) := do
      let stdinBs ← decodedInRes
      let ptySteps ← compiledPtyRes
      let useInit := req.needsFixtureInit
      if useInit && !inContainer then
        throw (utf8 "FIXTURE_REQUIRES_CLEANROOM_CONTAINER: LOJITA_TASK_IMAGE is not set")
      if useInit && initBin?.isNone then
        throw (utf8 "PROBE_INIT_BINARY_MISSING: rebuild closure with LojitaSys.Catalog.ProbeInitMain")
      return (stdinBs, ptySteps, useInit)
    eitherMach <|
      match prepCheck with
      | .error e =>
        .inl <| PosixMachine.ofFree (A := ToolOutcome) do
          if cleanupHostExe then
            let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none hostExeAbs false))).toSys hFs
            pure ()
          return ToolOutcome.err e
      | .ok (stdinBs, ptySteps, useInit) =>
        .inr <|
          (PosixMachine.ofFree (resolveWorkDirFree ctx.nodeDir tbRoot (pfx ++ utf8 "wd_") stamp req.workDirRel)).bind fun wdRes =>
            eitherMach <|
              match wdRes with
              | .error e =>
                .inl <| PosixMachine.ofFree (A := ToolOutcome) do
                  if cleanupHostExe then
                    let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none hostExeAbs false))).toSys hFs
                    pure ()
                  return ToolOutcome.err e
              | .ok (workDir, ephemeral) =>
                .inr <|
                  (materializeInputFilesMachine workDir req.inputFiles inContainer).bind fun mRes =>
                    eitherMach <|
                      match mRes with
                      | .error e =>
                        .inl <| PosixMachine.ofFree (A := ToolOutcome) do
                          if ephemeral then rmTreeWorkdirFree workDir
                          if cleanupHostExe then
                            let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none hostExeAbs false))).toSys hFs
                            pure ()
                          return ToolOutcome.err e
                      | .ok () =>
                        let baseEnv : List (Bytes × Bytes) :=
                          if inContainer then
                            [ (utf8 "HOME",            utf8 "/work"),
                              (utf8 "GOCACHE",         utf8 "/tmp/.gocache"),
                              (utf8 "XDG_CONFIG_HOME", utf8 "/work/.config"),
                              (utf8 "XDG_DATA_HOME",   utf8 "/work/.local/share"),
                              (utf8 "XDG_CACHE_HOME",  utf8 "/tmp/.cache"),
                              (utf8 "LC_ALL",          utf8 "C.UTF-8"),
                              (utf8 "LANG",            utf8 "C.UTF-8") ] ++
                            (if req.pty then [(utf8 "TERM", utf8 "xterm-256color")] else [])
                          else
                            [ (utf8 "HOME", workDir),
                              (utf8 "LOJITA_TESTBED_DIR", workDir),
                              (utf8 "LC_ALL", utf8 "C.UTF-8"),
                              (utf8 "LANG", utf8 "C.UTF-8"),
                              (utf8 "PATH", utf8 "/usr/bin:/bin") ] ++
                            (if req.pty then [(utf8 "TERM", utf8 "xterm-256color")] else [])
                        match mergeSafeEnv baseEnv req.env inContainer with
                        | .error envErr =>
                          .inl <| PosixMachine.ofFree (A := ToolOutcome) do
                            if ephemeral then rmTreeWorkdirFree workDir
                            if cleanupHostExe then
                              let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none hostExeAbs false))).toSys hFs
                              pure ()
                            return ToolOutcome.err envErr
                        | .ok effEnv =>
                          let envPairsStr : List (String × String) :=
                            effEnv.map fun (k, v) => (bytesToStr k, bytesToStr v)
                          let planBytes : Bytes :=
                            if useInit then serializeProbePlanJson role req capMs else []
                          let writePlanMach :=
                            PosixMachine.doneOr (A := Except Bytes Unit) <|
                              if !useInit then .inl (.ok ())
                              else
                                .inr <|
                                  (writeFileRawMachine planPath planBytes 0o644).bind fun r1 =>
                                    PosixMachine.doneOr (A := Except Bytes Unit) <|
                                      match r1 with
                                      | .error e => .inl (.error e)
                                      | .ok () => .inr (writeFileRawMachine eventsPath [] 0o666)
                          .inr <|
                            writePlanMach.bind fun wpRes =>
                              eitherMach <|
                                match wpRes with
                                | .error e =>
                                  .inl <| PosixMachine.ofFree (A := ToolOutcome) do
                                    let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none planPath false))).toSys hFs
                                    let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none eventsPath false))).toSys hFs
                                    if ephemeral then rmTreeWorkdirFree workDir
                                    if cleanupHostExe then
                                      let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none hostExeAbs false))).toSys hFs
                                      pure ()
                                    return ToolOutcome.err e
                                | .ok () =>
                                  let dockerArgs : List Bytes :=
                                    if inContainer then
                                      let dSpec : CleanroomDockerSpec := {
                                        containerName   := bytesToStr cname
                                        image           := bytesToStr taskImg
                                        workDirHost     := bytesToStr workDir
                                        sealedExeHost?  := match role with | .sealedExe => some (bytesToStr hostExeAbs) | .refOracle => none
                                        probeInitHost?  := if useInit then initBin?.map bytesToStr else none
                                        planFileHost?   := if useInit then some (bytesToStr planPath) else none
                                        eventsFileHost? := if useInit then some (bytesToStr eventsPath) else none
                                        usePty          := req.pty
                                        envVars         := envPairsStr
                                        targetArgs      := req.args
                                      }
                                      (buildCleanroomDockerArgs role dSpec).map utf8
                                    else []
                                  let (execProg, execArgv, execCwd, execEnvOpt) :
                                      Bytes × List Bytes × Option Bytes × Option (List (Bytes × Bytes)) :=
                                    if inContainer then
                                      (utf8 "/usr/bin/docker", utf8 "/usr/bin/docker" :: dockerArgs, none, none)
                                    else
                                      (hostExeAbs, hostExeAbs :: req.args.map utf8, some workDir, some effEnv)
                                  let execMachine :=
                                    (PosixMachine.ofFree clockMsFree).bind fun t0Ms =>
                                      eitherMach <|
                                        if req.pty then
                                          .inl <|
                                            (runChildPtyBoundedMachine execProg execArgv execCwd execEnvOpt
                                              req.ptyRows req.ptyCols stdinBs ptySteps capMs 1048576
                                              (if inContainer then some cname else none)).bind fun pRes =>
                                              (PosixMachine.ofFree clockMsFree).map fun t1Ms =>
                                                let dt := if t1Ms >= t0Ms then t1Ms - t0Ms else 0
                                                match pRes with
                                                | .error e => Except.error e
                                                | .ok (code, outBs, timedOut) => Except.ok (!timedOut, code, dt, outBs, [])
                                        else
                                          .inr <|
                                            (writeFileRawMachine inPath stdinBs 0o600).bind fun wInRes =>
                                              PosixMachine.doneOr (A := Except Bytes (Bool × Nat × Nat × Bytes × Bytes)) <|
                                                match wInRes with
                                                | .error e => .inl (.error e)
                                                | .ok () =>
                                                  .inr <|
                                                    (PosixMachine.ofFree (A := Except Bytes Fd) do
                                                      let rFlags : OpenFlags := { access := .readOnly, cloexec := true }
                                                      let wFlags : OpenFlags := { access := .writeOnly, create := true, trunc := true, cloexec := true }
                                                      let iR : Ret Fd ← FreeSys.call (PolyOp.acquire (.openFile none inPath rFlags 0)).toSys hFs
                                                      let oR : Ret Fd ← FreeSys.call (PolyOp.acquire (.openFile none outPath wFlags 0o600)).toSys hFs
                                                      let eR : Ret Fd ← FreeSys.call (PolyOp.acquire (.openFile none errPath wFlags 0o600)).toSys hFs
                                                      match iR, oR, eR with
                                                      | .ok ifd, .ok ofd, .ok efd =>
                                                        let spec : SpawnSpec := {
                                                          program         := execProg
                                                          argv            := execArgv
                                                          envOverride     := execEnvOpt
                                                          cwd             := execCwd
                                                          fdMap           := [(ifd, 0), (ofd, 1), (efd, 2)]
                                                          newProcessGroup := true
                                                        }
                                                        let chR : Ret Fd ← FreeSys.call (PolyOp.acquire (.spawnChild spec)).toSys hProc
                                                        let _ ← FreeSys.call (PolyOp.release (.fd ifd)).toSys hIo
                                                        let _ ← FreeSys.call (PolyOp.release (.fd ofd)).toSys hIo
                                                        let _ ← FreeSys.call (PolyOp.release (.fd efd)).toSys hIo
                                                        match chR with
                                                        | .ok cfd => return .ok cfd
                                                        | _       => return .error (utf8 "PROBE_SPAWN_FAILED")
                                                      | ri, ro, re =>
                                                        match ri with | .ok fd => let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo; pure () | _ => pure ()
                                                        match ro with | .ok fd => let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo; pure () | _ => pure ()
                                                        match re with | .ok fd => let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo; pure () | _ => pure ()
                                                        return .error (utf8 "PROBE_OPEN_IO_FAILED")
                                                    ).bind fun spRes =>
                                                      PosixMachine.doneOr (A := Except Bytes (Bool × Nat × Nat × Bytes × Bytes)) <|
                                                        match spRes with
                                                        | .error e => .inl (.error e)
                                                        | .ok cfd =>
                                                          .inr <|
                                                            (waitChildDeadlineMachine cfd (t0Ms + capMs)).bind fun (finished, code) =>
                                                              let cleanupCtr :=
                                                                if inContainer && !finished then cname else []
                                                              (cleanupDockerContainerMachine cleanupCtr).bind fun () =>
                                                                (PosixMachine.ofFree clockMsFree).bind fun t1Ms =>
                                                                  let dt := if t1Ms >= t0Ms then t1Ms - t0Ms else 0
                                                                  (readFileRawMachine outPath).bind fun oR =>
                                                                    (readFileRawMachine errPath).map fun eR =>
                                                                      let oBs := match oR with | .ok b => b | _ => []
                                                                      let eBs := match eR with | .ok b => b | _ => []
                                                                      Except.ok (finished, code, dt, oBs, eBs)
                                  .inr <|
                                    execMachine.bind fun exRes =>
                                      let readEventsMach :=
                                        PosixMachine.doneOr (A := Bytes) <|
                                          if !useInit then .inl []
                                          else .inr <| (readFileRawMachine eventsPath).map fun r => match r with | .ok bs => bs | _ => []
                                      readEventsMach.bind fun evLogBs =>
                                        (collectWorkdirOutputsMachine workDir req.workDirRel req.inputFiles req.readOutputFiles).bind fun wdReport =>
                                          PosixMachine.ofFree (A := ToolOutcome) do
                                            let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none inPath false))).toSys hFs
                                            let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none outPath false))).toSys hFs
                                            let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none errPath false))).toSys hFs
                                            let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none planPath false))).toSys hFs
                                            let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none eventsPath false))).toSys hFs
                                            if ephemeral then rmTreeWorkdirFree workDir
                                            if cleanupHostExe then
                                              let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none hostExeAbs false))).toSys hFs
                                              pure ()
                                            match exRes with
                                            | .error e => return ToolOutcome.err e
                                            | .ok (finished, code, dt, outBs, errBs) =>
                                              let rtTag := if inContainer then utf8 " RUNTIME=cleanroom_container" else utf8 " RUNTIME=host_fallback"
                                              let ptyTag :=
                                                if req.pty then
                                                  let r0 := if req.ptyRows == 0 then 24 else min req.ptyRows 200
                                                  let c0 := if req.ptyCols == 0 then 80 else min req.ptyCols 400
                                                  utf8 " PTY=" ++ natBytes r0 ++ utf8 "x" ++ natBytes c0
                                                else []
                                              let timeoutPfx :=
                                                match role with
                                                | .refOracle => utf8 "ORACLE_TIMEOUT_KILLED after "
                                                | .sealedExe => utf8 "TESTBED_TIMEOUT_KILLED after "
                                              let hdr :=
                                                if finished then
                                                  utf8 "EXIT=" ++ natBytes code ++ utf8 " ELAPSED_MS=" ++ natBytes dt ++ rtTag ++ ptyTag ++ [10]
                                                else
                                                  timeoutPfx ++ natBytes dt ++ utf8 "ms" ++ rtTag ++ ptyTag ++ [10]
                                              let outSec := formatStreamOutput "STDOUT" outBs req.stdoutBase64
                                              let ptyExtra := if req.pty then formatPtyExtraViews outBs else []
                                              let errSec := if errBs.isEmpty then [] else [10] ++ formatStreamOutput "STDERR" errBs req.stdoutBase64
                                              let evSec := if evLogBs.isEmpty then [] else utf8 "\nFIXTURE_EVENTS:\n" ++ evLogBs.take 65536 ++ [10]
                                              let body := hdr ++ outSec ++ ptyExtra ++ errSec ++ evSec ++ wdReport
                                              let isErr := if failOnNonZero then (!finished || code != 0) else !finished
                                              return { isError := isErr, text := body }

end LojitaSys.Catalog.WorkdirIo

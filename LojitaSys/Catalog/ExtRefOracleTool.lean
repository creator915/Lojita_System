import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Oracle.PosixFunctor
import LojitaSys.Component.Spec
import LojitaSys.Chassis.ProtocolSpec
import LojitaSys.Catalog.WorkdirIo

namespace LojitaSys.Catalog.ExtRefOracleTool
open LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle
open LojitaSys.Component.Spec LojitaSys.Chassis.ProtocolSpec LojitaSys.Catalog.WorkdirIo

private def hFs  : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
private def hEnv : .envCap    ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

private def mkdirIfMissingFree (path : Bytes) : FreeSys CoreCaps (Except Errno Unit) := do
  match ← FreeSys.call (PolyOp.mutate (.graph (.mkdir none path 0o755))).toSys hFs with
  | .ok ()        => return .ok ()
  | .err .EEXIST  => return .ok ()
  | .err e        => return .error e
  | .wouldBlock _ => return .error .EAGAIN

private def ensureOracleTmpRootFree (nodeDir : Bytes) : FreeSys CoreCaps (Except Bytes Bytes) := do
  let _ ← mkdirIfMissingFree nodeDir
  let dotNode := joinPath nodeDir (utf8 ".node")
  let tb := joinPath dotNode (utf8 "testbed")
  match ← mkdirIfMissingFree dotNode with
  | .error _ => return .error (utf8 "MKDIR_FAILED: " ++ dotNode)
  | .ok () =>
    match ← mkdirIfMissingFree tb with
    | .error _ => return .error (utf8 "MKDIR_FAILED: " ++ tb)
    | .ok ()   => return .ok tb

private def lookupEnv (env : List (Bytes × Bytes)) (k : String) : Bytes :=
  let kb := utf8 k
  match env.find? (fun p => p.1 == kb) with
  | some (_, v) => v
  | none        => []

private def resolveOracleTargetFree (ctx : NodeRuntimeCtx) : FreeSys CoreCaps (Except Bytes Bytes) := do
  let eRes : Ret (List (Bytes × Bytes)) ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
  let env := match eRes with | .ok xs => xs | _ => []
  let taskImg := if !ctx.taskImage.isEmpty then ctx.taskImage else lookupEnv env "LOJITA_TASK_IMAGE"
  if !taskImg.isEmpty then
    -- Container cleanroom mode executes `/workspace/executable` directly inside `LOJITA_TASK_IMAGE`.
    return .ok (utf8 "/workspace/executable")
  else
    let cand := if !ctx.refOracleBin.isEmpty then ctx.refOracleBin else lookupEnv env "LOJITA_REF_ORACLE_BIN"
    if cand.isEmpty then
      return .error (utf8 "REF_ORACLE_NOT_CONFIGURED: neither LOJITA_TASK_IMAGE nor LOJITA_REF_ORACLE_BIN is set by host")
    else
      match ← FreeSys.call (PolyOp.getAttr (.access none cand 1 false)).toSys hFs with
      | .ok () => return .ok cand
      | _      => return .error (utf8 "REF_ORACLE_NOT_EXECUTABLE: " ++ cand)

/-- Arguments for probing the execute-only black-box reference binary inside the task's cleanroom runtime. -/
structure RefOracleArgs where
  /-- Command-line arguments passed directly to the pinned black-box reference binary (zero shell). -/
  args            : List String := []
  /-- Optional standard input payload (UTF-8 by default, or Base64 raw bytes when `stdinIsBase64 = true`). -/
  stdin           : String := ""
  /-- Set `true` to Base64-decode `stdin` into raw binary bytes (for gzip/zstd/lz4/xz/PNG/ELF streams). -/
  stdinIsBase64   : Bool := false
  /-- Set `true` to force Base64 encoding of STDOUT/STDERR (binary output is also auto-Base64 encoded with SHA-256). -/
  stdoutBase64    : Bool := false
  /-- Execution timeout in milliseconds (default 30000, maximum 120000). -/
  timeoutMs       : Nat := 30000
  /-- Optional safe relative directory under `$LOJITA_NODE_DIR/.node/scratch/` used as `cwd` (persisted after exit; empty uses an ephemeral auto-cleaned directory). -/
  workDirRel      : String := ""
  /-- Optional input filesystem fixtures (files UTF-8/Base64, dirs, symlinks, FIFOs, octal modes, mtimes) materialized inside `workDir`. -/
  inputFiles      : List WorkdirInputFile := []
  /-- Optional relative file paths inside `workDir` to read back inline (up to 256 KiB total; omitted auto-captures up to 4 newly created files). -/
  readOutputFiles : List String := []
  /-- Optional safe environment variable overrides (e.g. `NO_COLOR`, `TZ`, `COLUMNS`, `TERM`, `XDG_CONFIG_HOME`; blocks `LD_*`/`LOJITA_*`/`PATH`). -/
  env             : List WorkdirEnvVar := []
  /-- Set `true` to attach an interactive PTY (`isatty = true`, `TIOCSWINSZ`) for TUI / color / terminal-width probing. -/
  pty             : Bool := false
  /-- Terminal height in rows when `pty = true` (default 24). -/
  ptyRows         : Nat := 24
  /-- Terminal width in columns when `pty = true` (default 80). -/
  ptyCols         : Nat := 80
  /-- Optional timed interactive PTY actions (keystrokes, mid-session resize/`SIGWINCH`, `INT`/`TERM`/`HUP` signals) when `pty = true`. -/
  ptyScript       : List PtyAction := []
  /-- Optional declarative zero-shell Git repository setup ops executed inside `/work` before target launch. -/
  gitOps          : List GitFixtureOp := []
  /-- Optional loopback-only (`127.0.0.1`) port for the in-container mock HTTP/1.1 server (set `> 0` with `mockHttpRoutes`). -/
  mockHttpPort    : Nat := 0
  /-- Optional HTTP/1.1 mock routes served on `127.0.0.1:mockHttpPort` while the target runs. -/
  mockHttpRoutes  : List MockHttpRoute := []
  /-- Optional loopback-only (`127.0.0.1`) TCP/HTTP client probes executed against a running server target (e.g. `miniserve`, `bore`). -/
  loopbackProbes  : List LoopbackProbe := []
  /-- Optional concurrent filesystem mutations inside `/work` while the target runs (e.g. for `entr` / `hwatch`). -/
  timedFsEvents   : List TimedFsEvent := []
  deriving Repr, DecidableEq, Inhabited

private def toProbeReq (a : RefOracleArgs) : CleanroomProbeRequest where
  args            := a.args
  stdin           := a.stdin
  stdinIsBase64   := a.stdinIsBase64
  stdoutBase64    := a.stdoutBase64
  timeoutMs       := a.timeoutMs
  workDirRel      := a.workDirRel
  inputFiles      := a.inputFiles
  readOutputFiles := a.readOutputFiles
  env             := a.env
  pty             := a.pty
  ptyRows         := a.ptyRows
  ptyCols         := a.ptyCols
  ptyScript       := a.ptyScript
  gitOps          := a.gitOps
  mockHttpPort    := a.mockHttpPort
  mockHttpRoutes  := a.mockHttpRoutes
  loopbackProbes  := a.loopbackProbes
  timedFsEvents   := a.timedFsEvents

private def probeRefOracleRun (ctx : NodeRuntimeCtx) (args : RefOracleArgs) :=
  (PosixMachine.ofFree (A := Except Bytes (Bytes × Bytes)) do
    match ← resolveOracleTargetFree ctx with
    | .error e => return .error e
    | .ok exeAbs =>
      match ← ensureOracleTmpRootFree ctx.nodeDir with
      | .error e => return .error e
      | .ok tbRoot => return .ok (tbRoot, exeAbs)
  ).bind fun res =>
    PosixMachine.doneOr (A := ToolOutcome) <|
      match res with
      | .error e => .inl (ToolOutcome.err e)
      | .ok (tbRoot, exeAbs) =>
        .inr <| runCleanroomProbeMachine ctx tbRoot .refOracle exeAbs false (toProbeReq args) false

/-- Execute the host-configured cleanroom black-box reference binary inside the task's isolated cleanroom runtime (`LOJITA_TASK_IMAGE`, with all task shared libraries, external runtimes, and `$PATH`, `--network=none`, `--read-only`, `--cap-drop=ALL`, zero shell).
    Supports UTF-8/Base64 binary stdin & stdout (with SHA-256), rich FS fixtures (files, dirs, symlinks, FIFOs, octal modes, mtimes), safe `env` overrides, interactive PTY/TUI scripting (`pty`, `ptyRows`/`ptyCols`, `ptyScript`), declarative `gitOps`, loopback-only `mockHttpRoutes`/`loopbackProbes`, and concurrent `timedFsEvents`.
    Returns `EXIT=<rc>`, `STDOUT` (or `STDOUT_BASE64`, plus `PTY_ESCAPED`/`PTY_PLAIN_TEXT` in PTY mode), `STDERR`, `FIXTURE_EVENTS`, `WORKDIR_FILES`, and inline previews of created/requested output files (non-zero exit codes return cleanly with `isError = false`). -/
def probeRefOracleTool :=
  NativeToolDef.mk "lojita_probe_ref_oracle" .metaDeliverable
    { opClasses          := [.acquire, .observe, .mutate, .getAttr, .setAttr, .await, .release]
      mutatesOutsideSrc  := false
      spawnsProcesses    := true
      requiresParentAuth := true }
    probeRefOracleRun

end LojitaSys.Catalog.ExtRefOracleTool

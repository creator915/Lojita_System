import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Oracle.PosixFunctor
import LojitaSys.Component.Spec

namespace LojitaSys.Catalog.ExtRefOracleTool
open LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle LojitaSys.Component.Spec

private def hIo    : .fdIoCap   ∈ CoreCaps := .head _
private def hFs    : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
private def hClock : .clockCap  ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
private def hEnv   : .envCap    ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
private def hProc  : .procCap   ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

private def utf8 (s : String) : Bytes :=
  s.toUTF8.data.toList

private def natBytes (n : Nat) : Bytes :=
  (toString n).toUTF8.data.toList

private def joinPath (dir sub : Bytes) : Bytes :=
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

private def clockNsFree : FreeSys CoreCaps Nat := do
  match ← FreeSys.call (PolyOp.getAttr (.clock false)).toSys hClock with
  | .ok ns => return ns
  | _      => return 0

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

private def readFileRawMachine (path : Bytes) :=
  let flags : OpenFlags := { access := .readOnly, cloexec := true }
  let openAct : FreeSys CoreCaps (Ret Fd) :=
    FreeSys.call (PolyOp.acquire (.openFile none path flags 0)).toSys hFs
  (PosixMachine.ofFree openAct).bind fun oRes =>
    PosixMachine.doneOr (A := Except Bytes Bytes) <|
      match oRes with
      | .ok fd =>
        .inr <|
          (readAll hIo { fd := fd }).bind fun (rRes, _) =>
            PosixMachine.ofFree (A := Except Bytes Bytes) do
              let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
              match rRes with
              | .ok bs => return .ok bs
              | _      => return .error (utf8 "READ_FAILED: " ++ path)
      | _ => .inl (.error (utf8 "OPEN_READ_FAILED: " ++ path))

private def writeFileRawMachine (path content : Bytes) (mode : FileMode := 0o600) :=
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
              | _      => return .error (utf8 "WRITE_FAILED: " ++ path)
      | _ => .inl (.error (utf8 "OPEN_WRITE_FAILED: " ++ path))

private def lookupEnv (env : List (Bytes × Bytes)) (k : String) : Bytes :=
  let kb := utf8 k
  match env.find? (fun p => p.1 == kb) with
  | some (_, v) => v
  | none        => []

private def resolveOracleBinFree : FreeSys CoreCaps (Except Bytes Bytes) := do
  let eRes : Ret (List (Bytes × Bytes)) ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
  let env := match eRes with | .ok xs => xs | _ => []
  let cand := lookupEnv env "LOJITA_REF_ORACLE_BIN"
  if cand.isEmpty then
    return .error (utf8 "REF_ORACLE_NOT_CONFIGURED: LOJITA_REF_ORACLE_BIN is not set by host")
  else
    match ← FreeSys.call (PolyOp.getAttr (.access none cand 1 false)).toSys hFs with
    | .ok () => return .ok cand
    | _      => return .error (utf8 "REF_ORACLE_NOT_EXECUTABLE: " ++ cand)

/-- Arguments for probing the execute-only black-box reference binary (`ref/executable`). -/
structure RefOracleArgs where
  /-- Command-line arguments passed directly to the pinned black-box reference binary via `execve` (zero shell). -/
  args      : List String := []
  /-- Optional UTF-8 standard input payload passed to the reference binary. -/
  stdin     : String := ""
  /-- Execution timeout in milliseconds (default 30000, maximum 120000). -/
  timeoutMs : Nat := 30000
  deriving Repr, DecidableEq, Inhabited

private def runOracleMachine (tbRoot exeAbs : Bytes) (cliArgs : List Bytes)
    (stdinBs : Bytes) (timeoutMs : Nat) :=
  let capMs := if timeoutMs == 0 then 30000 else min timeoutMs 120000
  (PosixMachine.ofFree clockNsFree).bind fun ns =>
    let stamp := natBytes ns
    let workDir := joinPath tbRoot (utf8 ".oracle_wd_" ++ stamp)
    let inPath  := joinPath tbRoot (utf8 ".oracle_in_" ++ stamp ++ utf8 ".tmp")
    let outPath := joinPath tbRoot (utf8 ".oracle_out_" ++ stamp ++ utf8 ".tmp")
    let errPath := joinPath tbRoot (utf8 ".oracle_err_" ++ stamp ++ utf8 ".tmp")
    (PosixMachine.ofFree (mkdirIfMissingFree workDir)).bind fun _ =>
      (writeFileRawMachine inPath stdinBs 0o600).bind fun wRes =>
        eitherMach <|
          match wRes with
          | .error e =>
            .inl <| PosixMachine.ofFree (A := ToolOutcome) do
              let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none workDir true))).toSys hFs
              return ToolOutcome.err e
          | .ok () =>
            .inr <|
              (PosixMachine.ofFree (A := Except Bytes (Fd × Nat)) do
                let rFlags : OpenFlags := { access := .readOnly, cloexec := true }
                let wFlags : OpenFlags := { access := .writeOnly, create := true, trunc := true, cloexec := true }
                let iRes : Ret Fd ← FreeSys.call (PolyOp.acquire (.openFile none inPath rFlags 0)).toSys hFs
                let oRes : Ret Fd ← FreeSys.call (PolyOp.acquire (.openFile none outPath wFlags 0o600)).toSys hFs
                let eRes : Ret Fd ← FreeSys.call (PolyOp.acquire (.openFile none errPath wFlags 0o600)).toSys hFs
                match iRes, oRes, eRes with
                | .ok ifd, .ok ofd, .ok efd =>
                  let t0Ns ← clockNsFree
                  let spec : SpawnSpec := {
                    program         := exeAbs
                    argv            := exeAbs :: cliArgs
                    envOverride     := some [
                      (utf8 "HOME", workDir),
                      (utf8 "LC_ALL", utf8 "C.UTF-8"),
                      (utf8 "LANG", utf8 "C.UTF-8"),
                      (utf8 "PATH", utf8 "/usr/bin:/bin")
                    ]
                    cwd             := some workDir
                    fdMap           := [(ifd, 0), (ofd, 1), (efd, 2)]
                    newProcessGroup := true
                  }
                  let chRes : Ret Fd ← FreeSys.call (PolyOp.acquire (.spawnChild spec)).toSys hProc
                  let _ ← FreeSys.call (PolyOp.release (.fd ifd)).toSys hIo
                  let _ ← FreeSys.call (PolyOp.release (.fd ofd)).toSys hIo
                  let _ ← FreeSys.call (PolyOp.release (.fd efd)).toSys hIo
                  match chRes with
                  | .ok cfd => return .ok (cfd, t0Ns / 1000000)
                  | _       => return .error (utf8 "ORACLE_SPAWN_FAILED")
                | ri, ro, re =>
                  match ri with | .ok fd => let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo; pure () | _ => pure ()
                  match ro with | .ok fd => let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo; pure () | _ => pure ()
                  match re with | .ok fd => let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo; pure () | _ => pure ()
                  return .error (utf8 "ORACLE_OPEN_IO_FAILED")
              ).bind fun spRes =>
                eitherMach <|
                  match spRes with
                  | .error e =>
                    .inl <| PosixMachine.ofFree (A := ToolOutcome) do
                      let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none inPath false))).toSys hFs
                      let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none outPath false))).toSys hFs
                      let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none errPath false))).toSys hFs
                      let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none workDir true))).toSys hFs
                      return ToolOutcome.err e
                  | .ok (cfd, t0Ms) =>
                    let pollOp : SysOp := (PolyOp.await (.poll [{ fd := cfd, events := 1 }] (some capMs) false)).toSys
                    .inr <|
                      (PosixMachine.unfold (none : Option Bool) fun
                        | some doneFlag => .done doneFlag
                        | none =>
                          .ask pollOp hIo fun (pRes : Ret (List Nat)) =>
                            match pRes with
                            | .err .EINTR => none
                            | .ok (m :: _) => some (m != 0)
                            | _ => some false
                      ).bind fun finished =>
                        (PosixMachine.ofFree (A := Bool × Nat × Nat) do
                          if !finished then
                            let _ ← FreeSys.call (PolyOp.mutate (.signalChild cfd 9 true)).toSys hProc
                            pure ()
                          let rRes : Ret (Option ChildReap) ←
                            FreeSys.call (PolyOp.observe (.childReap cfd false)).toSys hProc
                          let _ ← FreeSys.call (PolyOp.release (.fd cfd)).toSys hIo
                          let t1Ns ← clockNsFree
                          let t1Ms := t1Ns / 1000000
                          let dt := if t1Ms >= t0Ms then t1Ms - t0Ms else 0
                          let code :=
                            match rRes with
                            | .ok (some cr) =>
                              match cr.status with
                              | .exited c   => c
                              | .signaled s => 128 + s
                            | _ => 1
                          return (finished, code, dt)
                        ).bind fun (finished, code, dt) =>
                          (readFileRawMachine outPath).bind fun oRead =>
                            (readFileRawMachine errPath).bind fun eRead =>
                              PosixMachine.ofFree (A := ToolOutcome) do
                                let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none inPath false))).toSys hFs
                                let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none outPath false))).toSys hFs
                                let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none errPath false))).toSys hFs
                                let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none workDir true))).toSys hFs
                                let outBs := (match oRead with | .ok b => b | _ => []).take 1048576
                                let errBs := (match eRead with | .ok b => b | _ => []).take 1048576
                                let hdr :=
                                  if finished then
                                    utf8 "EXIT=" ++ natBytes code ++ utf8 " ELAPSED_MS=" ++ natBytes dt ++ [10]
                                  else
                                    utf8 "ORACLE_TIMEOUT_KILLED after " ++ natBytes dt ++ utf8 "ms\n"
                                let body := hdr ++ utf8 "STDOUT:\n" ++ outBs ++
                                  (if errBs.isEmpty then [] else utf8 "\nSTDERR:\n" ++ errBs)
                                return { isError := !finished, text := body }

private def probeRefOracleRun (ctx : NodeRuntimeCtx) (args : RefOracleArgs) :=
  (PosixMachine.ofFree (A := Except Bytes (Bytes × Bytes)) do
    match ← resolveOracleBinFree with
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
        .inr <| runOracleMachine tbRoot exeAbs (args.args.map utf8) (utf8 args.stdin) args.timeoutMs

/-- Execute the host-configured cleanroom black-box reference binary (`LOJITA_REF_ORACLE_BIN`) inside an isolated temp directory via direct `execve` (zero shell) with optional `args` and `stdin`.
    Returns `EXIT=<rc>`, `STDOUT`, and `STDERR` (non-zero exit codes from the oracle are returned cleanly with `isError = false` so you can probe error behavior and exit codes directly). Use this to discover exact CLI flags, schemas, templates, output formatting, and error diagnostics, and to run differential tests against your compiled `lojita_seal_deliverable` binary via `lojita_test_sealed_exe`. -/
def probeRefOracleTool :=
  NativeToolDef.mk "lojita_probe_ref_oracle" .metaDeliverable
    { opClasses          := [.acquire, .observe, .mutate, .getAttr, .await, .release]
      mutatesOutsideSrc  := false
      spawnsProcesses    := true
      requiresParentAuth := true }
    probeRefOracleRun

end LojitaSys.Catalog.ExtRefOracleTool

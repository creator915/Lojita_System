import LojitaCtx.Io.Buf
import LojitaCtx.Oracle.PosixFunctor
import Ownership.PosixFunctor
import LojitaOrch.Spec
import LojitaOrch.PosixFunctor

namespace LojitaOrch.ProgRunnerMain
open LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle
open Ownership.PosixFunctor LojitaOrch.Spec LojitaOrch.PosixFunctor

/-
# 通用纯 Lean 4 冻结 IO `Prog` 脚本执行器静态 ELF（`LojitaOrch.ProgRunnerMain`）

100% 脱离 shell/bash：零 `/bin/bash`、零 Python、零 `IO.*`、零 `sorry`/`partial`/`fuel`。
一次预编译为 ~6.9 MB 静态 ELF（`.lojita/lojita-prog-runner`），毫秒级解释执行 `.prog` 声明式脚本：
- 文件/目录所有权操作：`mkdir`、`rm-tree`、`copy`、`copy-exec`、`write-file ... <EOF>`、`assert-exists`、`assert-dir-empty`
- 进程清洁度审计：`assert-no-proc <marker>`（纯冻结 IO 扫描 `/proc/<pid>/cmdline`，零 `ps`/`grep`）
- 根常驻编译器 `Server` RPC：`ping`、`verify`、`verify-refute`、`build-exe`
- 分形持久节点与并发抢占原语：`node-init`、`ledger-put-solved`、`ledger-show`、`wake`、`race`
-/

/- ## 1. 字节串工具、变量展开与 `.prog` 解析器 -/

private def containsSubstr (needle : Bytes) : Bytes → Bool
  | [] => needle.isEmpty
  | xs@(_ :: tl) => if hasPrefix needle xs then true else containsSubstr needle tl

private def isDigitsNonEmpty (bs : Bytes) : Bool :=
  !bs.isEmpty && bs.all (fun b => b >= 48 && b <= 57)

private theorem splitFirst_snd_lt (sep : UInt8) :
    ∀ (xs l r : Bytes), splitFirst sep xs = some (l, r) → r.length < xs.length
  | [], _, _, h => by simp [splitFirst] at h
  | c :: cs, l, r, h => by
    simp only [splitFirst] at h
    split at h
    · cases h; simp
    · cases h2 : splitFirst sep cs with
      | none => rw [h2] at h; cases h
      | some p =>
        rw [h2] at h
        cases h
        have hlt := splitFirst_snd_lt sep cs p.1 p.2 h2
        simp only [List.length_cons]
        omega

private def expandVars (vars : List (Bytes × Bytes)) (bs : Bytes) : Bytes :=
  let rec go (rem : Bytes) (acc : Bytes) : Bytes :=
    match rem with
    | [] => acc.reverse
    | 36 :: 123 :: rest => -- "${"
      match hSp : splitFirst 125 rest with -- '}'
      | some (k, after) =>
        let val := match vars.find? (fun p => p.1 == k) with
          | some (_, v) => v
          | none        => []
        go after (val.reverse ++ acc)
      | none =>
        go rest (123 :: 36 :: acc)
    | b :: rest => go rest (b :: acc)
  termination_by rem.length
  decreasing_by
    all_goals simp_wf
    · have h := splitFirst_snd_lt 125 rest k after hSp; omega
    · omega
  go bs []

private def tokenizeLine (line : Bytes) : List Bytes :=
  let rec go (rem : Bytes) (cur : Bytes) (inQ : Bool) (hasTok : Bool) (acc : List Bytes) : List Bytes :=
    match rem with
    | [] => (if hasTok then cur.reverse :: acc else acc).reverse
    | 34 :: rest => -- '"'
      if inQ then go rest cur false true acc
      else go rest cur true true acc
    | b :: rest =>
      if !inQ && (b == 32 || b == 9 || b == 13) then
        if hasTok then go rest [] false false (cur.reverse :: acc)
        else go rest [] false false acc
      else
        go rest (b :: cur) inQ true acc
  go line [] false false []

private def upsertVar (vars : List (Bytes × Bytes)) (k v : Bytes) : List (Bytes × Bytes) :=
  (k, v) :: vars.filter (fun p => p.1 != k)

private inductive ProgStmt where
  | setVar (k v : Bytes)
  | echo (msg : Bytes)
  | mkdir (path : Bytes)
  | rmTree (path : Bytes)
  | copyFile (src dst : Bytes) (mode : FileMode)
  | writeFile (path content : Bytes)
  | assertExists (path : Bytes)
  | assertDirEmpty (dir : Bytes)
  | assertNoProc (marker : Bytes)
  | ping
  | nodeInit (dir : Bytes)
  | verify (deps : List Bytes) (file : Bytes)
  | verifyRefute (deps : List Bytes) (specType file witness : Bytes) (expectFail : Bool)
  | buildExe (deps : List Bytes) (mainFile entry outBin : Bytes)
  | verifySeal (binBlob entry : Bytes)
  | runExe (binPath : Bytes) (args : List Bytes)
      (expectRc? : Option Nat) (expectSubstrs : List Bytes)
  | ledgerPutSolved (deps : List Bytes) (nodeDir key file : Bytes)
  | ledgerShow (nodeDir : Bytes)
  | wake (nodeDir key promptFile mode role backend : Bytes)
      (premises deps : List Bytes) (timeout? : Option Nat)
      (expectRc? : Option Nat) (expectSubstrs : List Bytes)
  | race (hostDir key : Bytes) (branchFiles premises deps : List Bytes)
      (timeout? : Option Nat) (expectRc? : Option Nat) (expectSubstrs : List Bytes)

private structure StmtFlags where
  deps       : List Bytes := []
  premises   : List Bytes := []
  mode       : Bytes      := asciiBytes "resume"
  role       : Bytes      := asciiBytes "solve"
  backend    : Bytes      := []
  specType   : Bytes      := []
  timeout?   : Option Nat := none
  expectRc?  : Option Nat := none
  expectSubs : List Bytes := []
  expectFail : Bool       := false
  rest       : List Bytes := []

private def parseStmtFlagsAux (acc : StmtFlags) : (xs : List Bytes) → StmtFlags
  | [] =>
    { acc with
      deps := acc.deps.reverse
      premises := acc.premises.reverse
      expectSubs := acc.expectSubs.reverse
      rest := acc.rest.reverse }
  | k :: tl =>
    if k == asciiBytes "--expect-fail" then
      parseStmtFlagsAux { acc with expectFail := true } tl
    else
      match tl with
      | v :: tl2 =>
        if k == asciiBytes "--dep" then parseStmtFlagsAux { acc with deps := v :: acc.deps } tl2
        else if k == asciiBytes "--premise" then parseStmtFlagsAux { acc with premises := v :: acc.premises } tl2
        else if k == asciiBytes "--mode" then parseStmtFlagsAux { acc with mode := v } tl2
        else if k == asciiBytes "--role" then parseStmtFlagsAux { acc with role := v } tl2
        else if k == asciiBytes "--backend" then parseStmtFlagsAux { acc with backend := v } tl2
        else if k == asciiBytes "--spec" then parseStmtFlagsAux { acc with specType := v } tl2
        else if k == asciiBytes "--timeout" then parseStmtFlagsAux { acc with timeout? := parseNat v } tl2
        else if k == asciiBytes "--expect-rc" then parseStmtFlagsAux { acc with expectRc? := parseNat v } tl2
        else if k == asciiBytes "--expect-substr" then parseStmtFlagsAux { acc with expectSubs := v :: acc.expectSubs } tl2
        else parseStmtFlagsAux { acc with rest := k :: acc.rest } (v :: tl2)
      | [] => parseStmtFlagsAux { acc with rest := k :: acc.rest } []
termination_by xs => xs.length

private def parseStmtFlags (toks : List Bytes) : StmtFlags :=
  parseStmtFlagsAux {} toks

private def parseRunExeFlagsAux (expectRc? : Option Nat) (expectSubs : List Bytes) :
    (xs : List Bytes) → Option Nat × List Bytes × List Bytes
  | [] => (expectRc?, expectSubs.reverse, [])
  | k :: tl =>
    if k == asciiBytes "--" then
      (expectRc?, expectSubs.reverse, tl)
    else if k == asciiBytes "--expect-rc" then
      match tl with
      | v :: tl2 => parseRunExeFlagsAux (parseNat v) expectSubs tl2
      | [] => (expectRc?, expectSubs.reverse, [k])
    else if k == asciiBytes "--expect-substr" then
      match tl with
      | v :: tl2 => parseRunExeFlagsAux expectRc? (v :: expectSubs) tl2
      | [] => (expectRc?, expectSubs.reverse, [k])
    else
      (expectRc?, expectSubs.reverse, k :: tl)
termination_by xs => xs.length

private def parseRunExeFlags (toks : List Bytes) : Option Nat × List Bytes × List Bytes :=
  parseRunExeFlagsAux none [] toks

private def takeHeredoc (endMarker : Bytes) : List Bytes → List Bytes → Option (Bytes × List Bytes)
  | [], _ => none
  | l :: ls', body =>
    if trim l == endMarker then
      let content := joinLines body.reverse ++ (if body.isEmpty then [] else [10])
      some (content, ls')
    else
      takeHeredoc endMarker ls' (l :: body)

private theorem takeHeredoc_snd_lt (endMarker : Bytes) :
    ∀ (ls body : List Bytes) (c : Bytes) (after : List Bytes),
      takeHeredoc endMarker ls body = some (c, after) → after.length < ls.length
  | [], _, _, _, h => by simp [takeHeredoc] at h
  | l :: ls', body, c, after, h => by
    simp only [takeHeredoc] at h
    split at h
    · cases h; simp
    · have hlt := takeHeredoc_snd_lt endMarker ls' (l :: body) c after h
      simp only [List.length_cons]
      omega

private def parseScriptLines (lines : List Bytes) : Except Bytes (List ProgStmt) :=
  let rec go (rem : List Bytes) (acc : List ProgStmt) : Except Bytes (List ProgStmt) :=
    match rem with
    | [] => .ok acc.reverse
    | rawLine :: rest =>
      let t := trim rawLine
      match t with
      | [] => go rest acc
      | 35 :: _ => go rest acc -- '#'
      | _ =>
        let toks := tokenizeLine t
        match toks with
        | [] => go rest acc
        | cmd :: args =>
          if cmd == asciiBytes "write-file" then
            match args with
            | [path, endMarker] =>
              match hHd : takeHeredoc endMarker rest [] with
              | none => .error (asciiBytes "UNTERMINATED_WRITE_FILE: " ++ path)
              | some (body, after) => go after (.writeFile path body :: acc)
            | _ => .error (asciiBytes "SYNTAX_ERROR: write-file <path> <END_MARKER>")
          else if cmd == asciiBytes "set" then
            match args with
            | k :: v :: [] => go rest (.setVar k v :: acc)
            | _ => .error (asciiBytes "SYNTAX_ERROR: set <VAR> <VAL>")
          else if cmd == asciiBytes "echo" then
            let msg := match splitFirst 32 t with | some (_, r) => r | none => []
            go rest (.echo msg :: acc)
          else if cmd == asciiBytes "mkdir" then
            match args with
            | [p] => go rest (.mkdir p :: acc)
            | _ => .error (asciiBytes "SYNTAX_ERROR: mkdir <dir>")
          else if cmd == asciiBytes "rm-tree" then
            match args with
            | [p] => go rest (.rmTree p :: acc)
            | _ => .error (asciiBytes "SYNTAX_ERROR: rm-tree <path>")
          else if cmd == asciiBytes "copy" then
            match args with
            | [s, d] => go rest (.copyFile s d 0o644 :: acc)
            | _ => .error (asciiBytes "SYNTAX_ERROR: copy <src> <dst>")
          else if cmd == asciiBytes "copy-exec" then
            match args with
            | [s, d] => go rest (.copyFile s d 0o755 :: acc)
            | _ => .error (asciiBytes "SYNTAX_ERROR: copy-exec <src> <dst>")
          else if cmd == asciiBytes "assert-exists" then
            match args with
            | [p] => go rest (.assertExists p :: acc)
            | _ => .error (asciiBytes "SYNTAX_ERROR: assert-exists <path>")
          else if cmd == asciiBytes "assert-dir-empty" then
            match args with
            | [d] => go rest (.assertDirEmpty d :: acc)
            | _ => .error (asciiBytes "SYNTAX_ERROR: assert-dir-empty <dir>")
          else if cmd == asciiBytes "assert-no-proc" then
            match args with
            | [m] => go rest (.assertNoProc m :: acc)
            | _ => .error (asciiBytes "SYNTAX_ERROR: assert-no-proc <marker>")
          else if cmd == asciiBytes "ping" then
            go rest (.ping :: acc)
          else if cmd == asciiBytes "node-init" then
            match args with
            | [d] => go rest (.nodeInit d :: acc)
            | _ => .error (asciiBytes "SYNTAX_ERROR: node-init <dir>")
          else if cmd == asciiBytes "verify" then
            let f := parseStmtFlags args
            match f.rest with
            | [file] => go rest (.verify f.deps file :: acc)
            | _ => .error (asciiBytes "SYNTAX_ERROR: verify [--dep D ...] <file>")
          else if cmd == asciiBytes "verify-refute" then
            let f := parseStmtFlags args
            match f.rest with
            | [file, wit] => go rest (.verifyRefute f.deps f.specType file wit f.expectFail :: acc)
            | _ => .error (asciiBytes "SYNTAX_ERROR: verify-refute [--dep D ...] [--spec T] [--expect-fail] <file> <witness>")
          else if cmd == asciiBytes "build-exe" then
            let f := parseStmtFlags args
            match f.rest with
            | [mainFile, entry, outBin] => go rest (.buildExe f.deps mainFile entry outBin :: acc)
            | _ => .error (asciiBytes "SYNTAX_ERROR: build-exe [--dep D ...] <main.lean> <entry> <outBin>")
          else if cmd == asciiBytes "verify-seal" then
            match args with
            | [binBlob, entry] => go rest (.verifySeal binBlob entry :: acc)
            | _ => .error (asciiBytes "SYNTAX_ERROR: verify-seal <binBlob> <entry>")
          else if cmd == asciiBytes "run-exe" then
            let (expectRc?, expectSubs, restToks) := parseRunExeFlags args
            match restToks with
            | binPath :: binArgs => go rest (.runExe binPath binArgs expectRc? expectSubs :: acc)
            | [] => .error (asciiBytes "SYNTAX_ERROR: run-exe [--expect-rc N] [--expect-substr S ...] [--] <elf_path> [args...]")
          else if cmd == asciiBytes "ledger-put-solved" then
            let f := parseStmtFlags args
            match f.rest with
            | [nd, key, file] => go rest (.ledgerPutSolved f.deps nd key file :: acc)
            | _ => .error (asciiBytes "SYNTAX_ERROR: ledger-put-solved [--dep D ...] <node_dir> <key> <file>")
          else if cmd == asciiBytes "ledger-show" then
            match args with
            | [nd] => go rest (.ledgerShow nd :: acc)
            | _ => .error (asciiBytes "SYNTAX_ERROR: ledger-show <node_dir>")
          else if cmd == asciiBytes "wake" then
            let f := parseStmtFlags args
            match f.rest with
            | [nd, key, pr] =>
              go rest (.wake nd key pr f.mode f.role f.backend f.premises f.deps f.timeout? f.expectRc? f.expectSubs :: acc)
            | _ => .error (asciiBytes "SYNTAX_ERROR: wake [opts] <node_dir> <key> <prompt>")
          else if cmd == asciiBytes "race" then
            let f := parseStmtFlags args
            match f.rest with
            | hd :: key :: brs =>
              if brs.isEmpty then .error (asciiBytes "SYNTAX_ERROR: race requires >=1 branch file")
              else go rest (.race hd key brs f.premises f.deps f.timeout? f.expectRc? f.expectSubs :: acc)
            | _ => .error (asciiBytes "SYNTAX_ERROR: race [opts] <host_dir> <key> <branch_conf>...")
          else
            .error (asciiBytes "UNKNOWN_PROG_CMD: " ++ cmd)
  termination_by rem.length
  decreasing_by
    all_goals simp_wf
    have h := takeHeredoc_snd_lt endMarker rest [] body after hHd; omega
  go lines []

/- ## 2. 冻结 IO 辅助原语（`mkdir -p`、空目录校验、`/proc` 孤儿进程扫描） -/

private def pathPrefixes (p : Bytes) : List Bytes :=
  let isAbs := p.head? == some 47
  let segs := (splitByte 47 p).filter (fun s => !s.isEmpty)
  let rec go (rem : List Bytes) (cur : Bytes) (acc : List Bytes) : List Bytes :=
    match rem with
    | [] => acc.reverse
    | s :: ss =>
      let next :=
        if cur.isEmpty then (if isAbs then [47] ++ s else s)
        else cur ++ [47] ++ s
      go ss next (next :: acc)
  go segs [] []

private def mkdirParentsFree (p : Bytes) : FreeSys CoreCaps (Except Bytes Unit) := do
  let rec go : List Bytes → FreeSys CoreCaps (Except Bytes Unit)
    | [] => return .ok ()
    | d :: ds => do
      match ← mkdirIfMissingFree d with
      | .ok () => go ds
      | .error _ => return .error (asciiBytes "MKDIR_FAILED: " ++ d)
  go (pathPrefixes p)

private def isDotOrDotDotBytes (bs : Bytes) : Bool :=
  bs == [46] || bs == [46, 46]

private def checkDirEmptyMachine (dirPath : Bytes) :=
  let dFlags : OpenFlags := { access := .readOnly, directory := true, cloexec := true }
  let openAct : FreeSys CoreCaps (Ret Fd) :=
    FreeSys.call (PolyOp.acquire (.openFile none dirPath dFlags 0)).toSys hFs
  (PosixMachine.ofFree openAct).bind fun oRes =>
    PosixMachine.doneOr (A := Except Bytes Unit) <|
      match oRes with
      | .ok dfd =>
        .inr <|
          (PosixMachine.loop (0 : Nat) fun count =>
            PosixMachine.ofFree (A := Nat ⊕ Nat) do
              let r : Ret (List DirEntry) ← FreeSys.call (PolyOp.observe (.dirEntries dfd 64)).toSys hFs
              match r with
              | .ok [] => return .inr count
              | .ok es =>
                let add := (es.filter (fun e => !isDotOrDotDotBytes e.name)).length
                return .inl (count + add)
              | _ => return .inr count
          ).bind fun total =>
            PosixMachine.ofFree (A := Except Bytes Unit) do
              let _ ← FreeSys.call (PolyOp.release (.fd dfd)).toSys hIo
              if total == 0 then return .ok ()
              else return .error (asciiBytes "DIR_NOT_EMPTY (" ++ natBytes total ++ asciiBytes "): " ++ dirPath)
      | _ => .inl (.error (asciiBytes "OPEN_DIR_FAILED: " ++ dirPath))

private def readProcPidsMachine :=
  let procPath := asciiBytes "/proc"
  let dFlags : OpenFlags := { access := .readOnly, directory := true, cloexec := true }
  let openAct : FreeSys CoreCaps (Ret Fd) :=
    FreeSys.call (PolyOp.acquire (.openFile none procPath dFlags 0)).toSys hFs
  (PosixMachine.ofFree openAct).bind fun oRes =>
    PosixMachine.doneOr (A := List Bytes) <|
      match oRes with
      | .ok dfd =>
        .inr <|
          (PosixMachine.loop ([] : List Bytes) fun acc =>
            PosixMachine.ofFree (A := List Bytes ⊕ List Bytes) do
              let r : Ret (List DirEntry) ← FreeSys.call (PolyOp.observe (.dirEntries dfd 128)).toSys hFs
              match r with
              | .ok [] => return .inr acc
              | .ok es =>
                let pids := es.filterMap fun e => if isDigitsNonEmpty e.name then some e.name else none
                return .inl (pids ++ acc)
              | _ => return .inr acc
          ).bind fun pids =>
            PosixMachine.ofFree (A := List Bytes) do
              let _ ← FreeSys.call (PolyOp.release (.fd dfd)).toSys hIo
              return pids
      | _ => .inl []

/-- 纯冻结 IO 扫描 `/proc/<pid>/cmdline`（零 `ps`、零 `grep`），确认无残留子进程匹配 `marker`。 -/
private def assertNoProcMachine (selfPid marker : Bytes) :=
  readProcPidsMachine.bind fun pids =>
    let StepOut := List Bytes ⊕ Except Bytes Unit
    PosixMachine.loop pids fun rem =>
      PosixMachine.doneOr (A := StepOut) <|
        match rem with
        | [] => .inl (.inr (.ok ()))
        | pid :: rest =>
          if pid == selfPid then .inl (.inl rest)
          else
            let cmdPath := asciiBytes "/proc/" ++ pid ++ asciiBytes "/cmdline"
            .inr <|
              (readFileBytesMachine cmdPath).map fun r =>
                match r with
                | .ok raw =>
                  if containsSubstr marker raw then
                    Sum.inr (.error (asciiBytes "ORPHAN_PROC_FOUND pid=" ++ pid ++ asciiBytes " marker=" ++ marker))
                  else Sum.inl rest
                | .error _ => Sum.inl rest

private def loadBranchSpecsMachine (cwd : Bytes) (paths : List Bytes) :=
  let StepOut := (List Bytes × List BranchSpec) ⊕ Except Bytes (List BranchSpec)
  PosixMachine.loop (paths, ([] : List BranchSpec)) fun (rem, acc) =>
    PosixMachine.doneOr (A := StepOut) <|
      match rem with
      | [] => .inl (.inr (.ok acc.reverse))
      | p :: ps =>
        .inr <|
          (readFileBytesMachine (resolveAbs cwd p)).map fun r =>
            match r with
            | .ok raw  => (Sum.inl (ps, parseBranchSpec raw :: acc) : StepOut)
            | .error _ => (Sum.inr (.error (asciiBytes "READ_BRANCH_SPEC_FAILED: " ++ p)) : StepOut)

private def formatRaceOutcome (out : RaceOutcome) : Nat × Bytes :=
  match out with
  | .wonSolved bName mSeal ses =>
    (0, asciiBytes "WON_SOLVED branch=" ++ bName ++
        asciiBytes " mod=" ++ mSeal.modName ++
        asciiBytes " snap=" ++ mSeal.snapHash ++
        asciiBytes " session=" ++ ses)
  | .wonRefuted bName rSeal ses =>
    (2, asciiBytes "WON_REFUTED branch=" ++ bName ++
        asciiBytes " mod=" ++ rSeal.modName ++
        asciiBytes " snap=" ++ rSeal.snapHash ++
        asciiBytes " session=" ++ ses)
  | .blocked rKey rSeal =>
    (3, asciiBytes "BLOCKED refuted_key=" ++ rKey ++
        asciiBytes " mod=" ++ rSeal.modName ++
        asciiBytes " snap=" ++ rSeal.snapHash)
  | .timeout detail =>
    (4, asciiBytes "TIMEOUT: " ++ detail)
  | .failed detail =>
    (1, asciiBytes "FAILED: " ++ detail)

private def checkOutcomeExpectations (rc : Nat) (line : Bytes)
    (expectRc? : Option Nat) (expectSubs : List Bytes) : Except Bytes Unit :=
  let wantRc := expectRc?.getD 0
  if rc != wantRc then
    .error (asciiBytes "UNEXPECTED_RC got=" ++ natBytes rc ++ asciiBytes " want=" ++ natBytes wantRc ++
            asciiBytes " out=" ++ line)
  else
    match expectSubs.find? (fun sub => !containsSubstr sub line) with
    | some missing =>
      .error (asciiBytes "MISSING_SUBSTR want=" ++ missing ++ asciiBytes " out=" ++ line)
    | none => .ok ()

/- ## 3. 单步 `ProgStmt` 解释器与主状态机 -/

private def pingOracleMachine (sockPath : Bytes) :=
  let pingSrc := asciiBytes "namespace Gen.Ping\ndef ok : Nat := 1\nend Gen.Ping\n"
  (runOverUnixOracle hIo hNet sockPath (.checkModule [] (.inline pingSrc))).map fun r =>
    match r with
    | .ok (.ok mSeal) => Except.ok mSeal
    | .ok (.error e)  => Except.error e
    | .error e        => Except.error e

private abbrev VerifySealRunState : Type :=
  Unit ⊕ UnixOracleConn ×
    (Except Bytes (KernelReply .sealValid) ⊕ IpcCallState .sealValid ⊕
      (UnixOracleConn × KernelReply .sealValid) × Unit)

private def verifySealOracleMachine (sockPath binBlob entry : Bytes) :
    PosixMachine CoreCaps VerifySealRunState (Except Bytes Bool) :=
  let eSeal : ExeSeal := { binBlobHash := binBlob, entry := entry }
  (runOverUnixOracle hIo hNet sockPath (.verifyExeSeal eSeal)).map fun r =>
    match r with
    | .ok (.ok b)    => Except.ok b
    | .ok (.error e) => Except.error e
    | .error e       => Except.error e

private def runExeCaptureMachine (program : Bytes) (argv : List Bytes) (workDir : Bytes) :=
  let spawnAct : FreeSys CoreCaps (Except Bytes (Fd × Fd)) := do
    let spRes ← FreeSys.call (PolyOp.acquire (.socketPair false false true)).toSys hNet
    match spRes with
    | .err _ | .wouldBlock _ => return .error (asciiBytes "SOCKETPAIR_FAILED")
    | .ok (parentFd, childOutFd) =>
      let nullFlags : OpenFlags := { access := .readOnly, cloexec := true }
      let nullRes ← FreeSys.call (PolyOp.acquire (.openFile none (asciiBytes "/dev/null") nullFlags 0)).toSys hFs
      match nullRes with
      | .ok nullFd =>
        let spec : SpawnSpec := {
          program         := program
          argv            := program :: argv
          envOverride     := none
          cwd             := some workDir
          fdMap           := [(nullFd, 0), (childOutFd, 1), (childOutFd, 2)]
          newProcessGroup := false
        }
        let chRes ← FreeSys.call (PolyOp.acquire (.spawnChild spec)).toSys hProc
        let _ ← FreeSys.call (PolyOp.release (.fd nullFd)).toSys hIo
        let _ ← FreeSys.call (PolyOp.release (.fd childOutFd)).toSys hIo
        match chRes with
        | .ok cfd => return .ok (cfd, parentFd)
        | _ =>
          let _ ← FreeSys.call (PolyOp.release (.fd parentFd)).toSys hIo
          return .error (asciiBytes "SPAWN_EXE_FAILED: " ++ program)
      | _ =>
        let _ ← FreeSys.call (PolyOp.release (.fd parentFd)).toSys hIo
        let _ ← FreeSys.call (PolyOp.release (.fd childOutFd)).toSys hIo
        return .error (asciiBytes "OPEN_DEVNULL_FAILED")
  (PosixMachine.ofFree spawnAct).bind fun sRes =>
    PosixMachine.doneOr (A := Except Bytes (Nat × Bytes)) <|
      match sRes with
      | .error e => .inl (.error e)
      | .ok (cfd, parentFd) =>
        .inr <|
          (readAll hIo { fd := parentFd }).bind fun (rRes, _) =>
            PosixMachine.ofFree (A := Except Bytes (Nat × Bytes)) do
              let reapRes : Ret (Option ChildReap) ←
                FreeSys.call (PolyOp.observe (.childReap cfd false)).toSys hProc
              let _ ← FreeSys.call (PolyOp.release (.fd cfd)).toSys hIo
              let _ ← FreeSys.call (PolyOp.release (.fd parentFd)).toSys hIo
              let rc : Nat :=
                match reapRes with
                | .ok (some cr) =>
                  match cr.status with
                  | .exited code  => code
                  | .signaled sig => 128 + sig
                | _ => 1
              let outBytes : Bytes :=
                match rRes with
                | .ok bs => bs
                | _      => []
              return .ok (rc, outBytes)

private def checkExistsFree (p : Bytes) : FreeSys CoreCaps Bool := do
  let flags : OpenFlags := { access := .readOnly, cloexec := true }
  let r : Ret Fd ← FreeSys.call (PolyOp.acquire (.openFile none p flags 0)).toSys hFs
  match r with
  | .ok fd =>
    let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
    return true
  | _ => return false

private def evalOneStmtMachine (cwd orchBin selfPid : Bytes) (cfg : NodeConfig)
    (vars : List (Bytes × Bytes)) (st : ProgStmt) :=
  let ex (bs : Bytes) : Bytes := expandVars vars bs
  let exPath (bs : Bytes) : Bytes := resolveAbs cwd (ex bs)
  let exPaths (ps : List Bytes) : List Bytes := ps.map exPath
  let exList (ps : List Bytes) : List Bytes := ps.map ex
  let Out := Except Bytes (List (Bytes × Bytes))
  eitherMachine <|
    match st with
    -- Group A: vars / echo / fs / proc assertions
    | .setVar k v =>
      .inl <| eitherMachine <| .inl <| eitherMachine <| .inl <|
        PosixMachine.ofFree (A := Out) (pure (.ok (upsertVar vars k (ex v))))
    | .echo msg =>
      .inl <| eitherMachine <| .inl <| eitherMachine <| .inr <|
        (writeStdoutMachine (ex msg ++ [10])).map fun () => (.ok vars : Out)
    | .mkdir p =>
      .inl <| eitherMachine <| .inr <| eitherMachine <| .inl <| eitherMachine <| .inl <|
        PosixMachine.ofFree (A := Out) do
          match ← mkdirParentsFree (exPath p) with
          | .ok ()   => return .ok vars
          | .error e => return .error e
    | .rmTree p =>
      .inl <| eitherMachine <| .inr <| eitherMachine <| .inl <| eitherMachine <| .inr <|
        (rmTreeMachine (exPath p)).map fun () => (.ok vars : Out)
    | .copyFile s d mode =>
      .inl <| eitherMachine <| .inr <| eitherMachine <| .inr <| eitherMachine <| .inl <| eitherMachine <| .inl <|
        (copyFileStreamMachine (exPath s) (exPath d) mode).map fun r =>
          match r with
          | .ok ()   => (.ok vars : Out)
          | .error _ => .error (asciiBytes "COPY_FAILED: " ++ ex s ++ asciiBytes " -> " ++ ex d)
    | .writeFile p content =>
      .inl <| eitherMachine <| .inr <| eitherMachine <| .inr <| eitherMachine <| .inl <| eitherMachine <| .inr <|
        (writeFileBytesMachine (exPath p) (ex content) 0o644).map fun r =>
          match r with
          | .ok ()   => (.ok vars : Out)
          | .error _ => .error (asciiBytes "WRITE_FILE_FAILED: " ++ ex p)
    | .assertExists p =>
      .inl <| eitherMachine <| .inr <| eitherMachine <| .inr <| eitherMachine <| .inr <| eitherMachine <| .inl <|
        PosixMachine.ofFree (A := Out) do
          if ← checkExistsFree (exPath p) then return .ok vars
          else return .error (asciiBytes "ASSERT_EXISTS_FAILED: " ++ ex p)
    | .assertDirEmpty d =>
      .inl <| eitherMachine <| .inr <| eitherMachine <| .inr <| eitherMachine <| .inr <| eitherMachine <| .inr <| eitherMachine <| .inl <|
        (checkDirEmptyMachine (exPath d)).map fun r => r.map fun () => vars
    | .assertNoProc m =>
      .inl <| eitherMachine <| .inr <| eitherMachine <| .inr <| eitherMachine <| .inr <| eitherMachine <| .inr <| eitherMachine <| .inr <|
        (assertNoProcMachine selfPid (ex m)).map fun r => r.map fun () => vars
    -- Group B: Oracle RPCs & Orchestration
    | .ping =>
      .inr <| eitherMachine <| .inl <| eitherMachine <| .inl <| eitherMachine <| .inl <|
        (pingOracleMachine cfg.kernelSock).bind fun r =>
          PosixMachine.doneOr (A := Out) <|
            match r with
            | .ok ms =>
              let msg := asciiBytes "OK mod=" ++ ms.modName ++ asciiBytes " snap=" ++ ms.snapHash ++ [10]
              .inr ((writeStdoutMachine msg).map fun () => .ok vars)
            | .error e => .inl (.error (asciiBytes "PING_FAILED: " ++ e))
    | .nodeInit d =>
      .inr <| eitherMachine <| .inl <| eitherMachine <| .inl <| eitherMachine <| .inr <|
        let nd := exPath d
        (PosixMachine.ofFree (ensureNodeDirsFree nd)).bind fun r =>
          PosixMachine.doneOr (A := Out) <|
            match r with
            | .ok ()   => .inr ((writeStdoutMachine (asciiBytes "OK node=" ++ nd ++ [10])).map fun () => .ok vars)
            | .error _ => .inl (.error (asciiBytes "NODE_INIT_FAILED: " ++ nd))
    | .verify deps file =>
      .inr <| eitherMachine <| .inl <| eitherMachine <| .inr <| eitherMachine <| .inl <|
        (verifyModuleMachine cfg.kernelSock (exPaths deps) (exPath file)).bind fun r =>
          PosixMachine.doneOr (A := Out) <|
            match r with
            | .ok ms =>
              let msg := asciiBytes "OK mod=" ++ ms.modName ++ asciiBytes " snap=" ++ ms.snapHash ++ [10]
              .inr ((writeStdoutMachine msg).map fun () => .ok vars)
            | .error e => .inl (.error (asciiBytes "VERIFY_FAILED: " ++ e))
    | .verifyRefute deps specT file wit expectFail =>
      .inr <| eitherMachine <| .inl <| eitherMachine <| .inr <| eitherMachine <| .inr <|
        (verifyRefuteMachine cfg.kernelSock (exPaths deps) (exPath file) (ex wit) (ex specT)).bind fun r =>
          PosixMachine.doneOr (A := Out) <|
            match r, expectFail with
            | .ok ms, false =>
              let msg := asciiBytes "OK_REFUTE mod=" ++ ms.modName ++ asciiBytes " snap=" ++ ms.snapHash ++ [10]
              .inr ((writeStdoutMachine msg).map fun () => .ok vars)
            | .error _, true =>
              .inr ((writeStdoutMachine (asciiBytes "OK_EXPECTED_REJECT\n")).map fun () => .ok vars)
            | .ok _, true =>
              .inl (.error (asciiBytes "EXPECTED_REFUTE_REJECT_BUT_ACCEPTED"))
            | .error e, false =>
              .inl (.error (asciiBytes "VERIFY_REFUTE_FAILED: " ++ e))
    | .buildExe deps mainFile entry outBin =>
      .inr <| eitherMachine <| .inr <| eitherMachine <| .inl <| eitherMachine <| .inl <| eitherMachine <| .inl <|
        (buildExeAndSealMachine cfg.kernelSock cfg.casDir (exPaths deps) (exPath mainFile) (ex entry) (exPath outBin)).bind fun r =>
          PosixMachine.doneOr (A := Out) <|
            match r with
            | .ok es =>
              let msg := asciiBytes "OK_EXE entry=" ++ es.entry ++ asciiBytes " binBlob=" ++ es.binBlobHash ++
                         asciiBytes " out=" ++ ex outBin ++ [10]
              .inr ((writeStdoutMachine msg).map fun () => .ok vars)
            | .error e => .inl (.error (asciiBytes "BUILD_EXE_FAILED: " ++ e))
    | .verifySeal binBlob entry =>
      .inr <| eitherMachine <| .inr <| eitherMachine <| .inl <| eitherMachine <| .inl <| eitherMachine <| .inr <| eitherMachine <| .inl <|
        (verifySealOracleMachine cfg.kernelSock (ex binBlob) (ex entry)).bind fun r =>
          PosixMachine.doneOr (A := Out) <|
            match r with
            | .ok true =>
              .inr ((writeStdoutMachine (asciiBytes "VALID=true\n")).map fun () => .ok vars)
            | .ok false =>
              .inl (.error (asciiBytes "VERIFY_SEAL_INVALID"))
            | .error e =>
              .inl (.error (asciiBytes "VERIFY_SEAL_FAILED: " ++ e))
    | .runExe binPath binArgs expectRc? expectSubs =>
      .inr <| eitherMachine <| .inr <| eitherMachine <| .inl <| eitherMachine <| .inl <| eitherMachine <| .inr <| eitherMachine <| .inr <|
        let exeAbs := exPath binPath
        (runExeCaptureMachine exeAbs (exList binArgs) cwd).bind fun r =>
          PosixMachine.doneOr (A := Out) <|
            match r with
            | .error e => .inl (.error e)
            | .ok (rc, out) =>
              .inr <|
                (writeStdoutMachine out).map fun () =>
                  match checkOutcomeExpectations rc out expectRc? (exList expectSubs) with
                  | .ok ()   => (.ok vars : Out)
                  | .error e => .error e
    | .ledgerPutSolved deps nodeDir key file =>
      .inr <| eitherMachine <| .inr <| eitherMachine <| .inl <| eitherMachine <| .inr <|
        let nd := exPath nodeDir
        let k  := ex key
        (PosixMachine.ofFree (ensureNodeDirsFree nd)).bind fun _ =>
          (verifyModuleMachine cfg.kernelSock (exPaths deps) (exPath file)).bind fun vRes =>
            PosixMachine.doneOr (A := Out) <|
              match vRes with
              | .error e => .inl (.error (asciiBytes "LEDGER_VERIFY_FAILED: " ++ e))
              | .ok ms =>
                .inr <|
                  (loadNodeStateMachine nd).bind fun st0 =>
                    let (ok, st1) := nodeCoalg.step st0 (.recordSolved k ms)
                    PosixMachine.doneOr (A := Out) <|
                      if !ok then .inl (.error (asciiBytes "LEDGER_CONFLICT_REFUTED: " ++ k))
                      else
                        .inr <|
                          (saveNodeStateMachine nd st1).bind fun sRes =>
                            PosixMachine.doneOr (A := Out) <|
                              match sRes with
                              | .ok () =>
                                let msg := asciiBytes "OK_SOLVED key=" ++ k ++ asciiBytes " mod=" ++ ms.modName ++
                                           asciiBytes " snap=" ++ ms.snapHash ++ [10]
                                .inr ((writeStdoutMachine msg).map fun () => .ok vars)
                              | .error _ => .inl (.error (asciiBytes "LEDGER_SAVE_FAILED"))
    | .ledgerShow nodeDir =>
      .inr <| eitherMachine <| .inr <| eitherMachine <| .inr <| eitherMachine <| .inl <|
        (loadNodeStateMachine (exPath nodeDir)).bind fun st =>
          let body := formatLedger st.ledger ++
                      asciiBytes "SESSION\t" ++ st.backend ++ [9] ++ st.sessionRef ++ [10]
          (writeStdoutMachine body).map fun () => (.ok vars : Out)
    | .wake nodeDir key promptFile mode role backend premises deps timeout? expectRc? expectSubs =>
      .inr <| eitherMachine <| .inr <| eitherMachine <| .inr <| eitherMachine <| .inr <| eitherMachine <| .inl <|
        let nd := exPath nodeDir
        let br : BranchSpec := {
          name       := asciiBytes "wake"
          role       := ex role
          kind       := asciiBytes "persist"
          dir        := nd
          mode       := ex mode
          backend    := ex backend
          promptFile := exPath promptFile
        }
        (raceBranchesMachine cwd orchBin nd cfg (ex key) (exList premises) (exPaths deps) timeout? [br]).bind fun out =>
          let (rc, line) := formatRaceOutcome out
          (writeStdoutMachine (line ++ [10])).map fun () =>
            match checkOutcomeExpectations rc line expectRc? (exList expectSubs) with
            | .ok ()   => (.ok vars : Out)
            | .error e => .error e
    | .race hostDir key branchFiles premises deps timeout? expectRc? expectSubs =>
      .inr <| eitherMachine <| .inr <| eitherMachine <| .inr <| eitherMachine <| .inr <| eitherMachine <| .inr <|
        let hd := exPath hostDir
        (loadBranchSpecsMachine cwd (exPaths branchFiles)).bind fun bRes =>
          PosixMachine.doneOr (A := Out) <|
            match bRes with
            | .error e => .inl (.error e)
            | .ok branches =>
              .inr <|
                (raceBranchesMachine cwd orchBin hd cfg (ex key) (exList premises) (exPaths deps) timeout? branches).bind fun out =>
                  let (rc, line) := formatRaceOutcome out
                  (writeStdoutMachine (line ++ [10])).map fun () =>
                    match checkOutcomeExpectations rc line expectRc? (exList expectSubs) with
                    | .ok ()   => (.ok vars : Out)
                    | .error e => .error e

def app :=
  (PosixMachine.ofFree (A := Bytes × Bytes × List Bytes) do
    let argsRes : Ret (List Bytes) ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv
    let rawArgs : List Bytes := match argsRes with | .ok xs => xs | _ => []
    let args ← match rawArgs with
      | flag :: dir :: rest =>
        if flag == asciiBytes "--cwd" then
          let _ ← FreeSys.call (PolyOp.setAttr (.chdir (.path dir))).toSys hFs
          pure rest
        else pure rawArgs
      | _ => pure rawArgs
    let cwdRes : Ret Bytes ← FreeSys.call (PolyOp.getAttr .cwd).toSys hFs
    let cwd : Bytes := match cwdRes with | .ok p => p | _ => asciiBytes "."
    let clkRes : Ret Nat ← FreeSys.call (PolyOp.getAttr (.clock false)).toSys hClock
    let pid : Bytes := match clkRes with | .ok n => natBytes n | _ => asciiBytes "0"
    return (cwd, pid, args)
  ).bind fun (cwd, pid, args) =>
    eitherMachine <|
      match args with
      | scriptArg :: _ =>
        let orchBin := resolveAbs cwd (asciiBytes ".lojita/lojita-orch")
        let scriptPath := resolveAbs cwd scriptArg
        .inr <|
          (loadEffectiveConfigMachine cwd cwd).bind fun cfg =>
            (readFileBytesMachine scriptPath).bind fun sRes =>
              eitherMachine <|
                match sRes with
                | .error _ =>
                  .inl <| (writeStderrMachine (asciiBytes "ERR: cannot read prog script: " ++ scriptArg ++ [10])).map
                    fun () => (2 : UInt32)
                | .ok raw =>
                  match parseScriptLines (splitByte 10 raw) with
                  | .error pe =>
                    .inl <| (writeStderrMachine (asciiBytes "PARSE_ERR: " ++ pe ++ [10])).map
                      fun () => (2 : UInt32)
                  | .ok stmts =>
                    let initVars : List (Bytes × Bytes) :=
                      [(asciiBytes "CWD", cwd), (asciiBytes "PID", pid)]
                    .inr <|
                      (PosixMachine.loop (stmts, initVars) fun (rem, vars) =>
                        PosixMachine.doneOr (A := (List ProgStmt × List (Bytes × Bytes)) ⊕ Except Bytes Unit) <|
                          match rem with
                          | [] => .inl (.inr (.ok ()))
                          | st :: rest =>
                            .inr <|
                              (evalOneStmtMachine cwd orchBin pid cfg vars st).map fun r =>
                                match r with
                                | .ok vars' => Sum.inl (rest, vars')
                                | .error e  => Sum.inr (.error e)
                      ).bind fun finalRes =>
                        eitherMachine <|
                          match finalRes with
                          | .ok () => .inl (PosixMachine.ofFree (A := UInt32) (pure 0))
                          | .error e =>
                            .inr ((writeStderrMachine (asciiBytes "PROG_ERR: " ++ e ++ [10])).map fun () => (1 : UInt32))
      | [] =>
        .inl <| (writeStderrMachine (asciiBytes "Usage: lojita-prog-runner <script.prog>\n")).map
          fun () => (2 : UInt32)

end LojitaOrch.ProgRunnerMain

import LojitaCtx.Io.Buf
import LojitaCtx.Oracle.PosixFunctor
import Ownership.PosixFunctor
import LojitaOrch.Spec
import LojitaOrch.PosixFunctor

namespace LojitaOrch.AgyMcpMain
open LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle
open Ownership.PosixFunctor LojitaOrch.Spec LojitaOrch.PosixFunctor

/-
# 纯 Lean 4 冻结 IO Antigravity (`agy`) Ownership Prog/Server/Kerneld MCP Server 静态 ELF（`LojitaOrch.AgyMcpMain`）

100% 脱离 shell/bash：零 Python、零 Bash、零 `IO.*`、零 `sorry`/`partial`/`fuel`。
由本工作区常驻 `lojita-kerneld build-exe` 静态编译并签发 `ExeSeal`。
以 `Ownership` + `LojitaCtx.Posix` + `lojita-kerneld` 完整覆盖一切 IO 与进程/服务编排：
- **通用 `Ownership` Prog/Server 编译即执行**：`ownership_run`（将任意 Lean 4 `Ownership`/`PosixMachine` 程序经 `lojita-kerneld` 验章编译为 `ExeSeal` 静态 ELF 并直接 `execve` 运行，完整覆盖文件/目录/子进程/并发竞速/局部惰性 Server/Socket/时钟/信号等全部 POSIX IO）；
- **已签章静态 ELF 执行**：`exe_run`（直接 `execve` 运行 `.lojita/` 或 `cas:<sha256>` 下经 `lojita-kerneld` 签发的静态 ELF，可选先过 `verifyExeSeal`）；
- **常驻编译器 `lojita-kerneld` 全指令 RPC**：`kerneld_ping`、`kerneld_verify`、`kerneld_verify_refute`、`kerneld_build_exe`（支持 `deps_preset` 与原子 rename 防 `ETXTBSY`）、`kerneld_verify_seal`；
- **声明式 `.prog` 与编排快路径**：`prog_run`、`prog_exec`、`orch_run`、`bench_run`、`fs_list_dir`、`fs_search`。
-/

/- ## 1. 极简总函数 JSON 解析器与序列化器（支持 UTF-8 与 `\uXXXX` 解码） -/

private def hexVal (b : UInt8) : Option Nat :=
  if b >= 48 && b <= 57 then some (b.toNat - 48)
  else if b >= 65 && b <= 70 then some (b.toNat - 55)
  else if b >= 97 && b <= 102 then some (b.toNat - 87)
  else none

private def hex4 (a b c d : UInt8) : Option Nat := do
  let x1 ← hexVal a
  let x2 ← hexVal b
  let x3 ← hexVal c
  let x4 ← hexVal d
  return x1 * 4096 + x2 * 256 + x3 * 16 + x4

private def encodeUtf8Codepoint (cp : Nat) : Bytes :=
  if cp < 0x80 then
    [UInt8.ofNat cp]
  else if cp < 0x800 then
    [UInt8.ofNat (0xC0 + cp / 64), UInt8.ofNat (0x80 + cp % 64)]
  else if cp < 0x10000 then
    [UInt8.ofNat (0xE0 + cp / 4096),
     UInt8.ofNat (0x80 + (cp / 64) % 64),
     UInt8.ofNat (0x80 + cp % 64)]
  else
    [UInt8.ofNat (0xF0 + cp / 262144),
     UInt8.ofNat (0x80 + (cp / 4096) % 64),
     UInt8.ofNat (0x80 + (cp / 64) % 64),
     UInt8.ofNat (0x80 + cp % 64)]

private def jsonEscape (bs : Bytes) : Bytes :=
  let rec go : Bytes → Bytes → Bytes
    | [], acc => acc.reverse
    | b :: rest, acc =>
      if b == 34 then go rest (34 :: 92 :: acc)
      else if b == 92 then go rest (92 :: 92 :: acc)
      else if b == 10 then go rest (110 :: 92 :: acc)
      else if b == 13 then go rest (114 :: 92 :: acc)
      else if b == 9  then go rest (116 :: 92 :: acc)
      else if b < 32 then
        let hi := b.toNat / 16
        let lo := b.toNat % 16
        let hexDigit (n : Nat) : UInt8 := if n < 10 then UInt8.ofNat (48 + n) else UInt8.ofNat (87 + n)
        go rest (hexDigit lo :: hexDigit hi :: 48 :: 48 :: 117 :: 92 :: acc)
      else go rest (b :: acc)
  go bs []

private def jsonStr (bs : Bytes) : Bytes :=
  [34] ++ jsonEscape bs ++ [34]

private def isJsonWs (b : UInt8) : Bool :=
  b == 32 || b == 9 || b == 10 || b == 13

private def skipWs : Bytes → Bytes
  | [] => []
  | b :: bs => if isJsonWs b then skipWs bs else b :: bs

private theorem skipWs_le : ∀ (bs : Bytes), (skipWs bs).length ≤ bs.length
  | [] => Nat.le_refl 0
  | b :: bs => by
    simp only [skipWs]
    split
    · have := skipWs_le bs; simp only [List.length_cons]; omega
    · exact Nat.le_refl _

private def decodeSimpleEsc (b : UInt8) : UInt8 :=
  if b == 110 then 10
  else if b == 114 then 13
  else if b == 116 then 9
  else if b == 98  then 8
  else if b == 102 then 12
  else b

private def takeUnicodeEsc (tail : Bytes) (cp : Nat) : Bytes × { r : Bytes // r.length ≤ tail.length } :=
  if cp >= 0xD800 && cp <= 0xDBFF then
    match tail with
    | 92 :: 117 :: a2 :: b2 :: c2 :: d2 :: tail2 =>
      match hex4 a2 b2 c2 d2 with
      | some cp2 =>
        if cp2 >= 0xDC00 && cp2 <= 0xDFFF then
          let full := 0x10000 + (cp - 0xD800) * 1024 + (cp2 - 0xDC00)
          (encodeUtf8Codepoint full, ⟨tail2, by simp; omega⟩)
        else (encodeUtf8Codepoint cp, ⟨_, Nat.le_refl _⟩)
      | none => (encodeUtf8Codepoint cp, ⟨_, Nat.le_refl _⟩)
    | _ => (encodeUtf8Codepoint cp, ⟨_, Nat.le_refl _⟩)
  else (encodeUtf8Codepoint cp, ⟨tail, Nat.le_refl _⟩)

private def parseJStringAux (rem : Bytes) (acc : Bytes) : Option (Bytes × { r : Bytes // r.length < rem.length }) :=
  match rem with
  | [] => none
  | 34 :: rest => some (acc.reverse, ⟨rest, by simp⟩)
  | 92 :: esc :: rest =>
    if esc == 117 then
      match rest with
      | a :: b :: c :: d :: tail =>
        match hex4 a b c d with
        | none => none
        | some cp =>
          let (utf, ⟨nextRem, hLe⟩) := takeUnicodeEsc tail cp
          (parseJStringAux nextRem (utf.reverse ++ acc)).map
            fun (s, ⟨r, h⟩) => (s, ⟨r, by simp; omega⟩)
      | _ => none
    else
      (parseJStringAux rest (decodeSimpleEsc esc :: acc)).map
        fun (s, ⟨r, h⟩) => (s, ⟨r, by simp; omega⟩)
  | b :: rest =>
    (parseJStringAux rest (b :: acc)).map fun (s, ⟨r, h⟩) => (s, ⟨r, by simp; omega⟩)
termination_by rem.length
decreasing_by
  all_goals (simp_wf; try omega)

private def isPrimChar (b : UInt8) : Bool :=
  (b >= 48 && b <= 57) || (b >= 65 && b <= 90) || (b >= 97 && b <= 122) ||
  b == 45 || b == 43 || b == 46

private def takePrim : Bytes → Bytes × Bytes
  | [] => ([], [])
  | b :: bs =>
    if isPrimChar b then
      let (p, r) := takePrim bs
      (b :: p, r)
    else ([], b :: bs)

private theorem takePrim_snd_le : ∀ (bs : Bytes), (takePrim bs).2.length ≤ bs.length
  | [] => Nat.le_refl 0
  | b :: bs => by
    simp only [takePrim]
    split
    · have := takePrim_snd_le bs; simp only [List.length_cons]; omega
    · exact Nat.le_refl _

private inductive JVal where
  | null
  | bool (b : Bool)
  | num  (raw : Bytes)
  | str  (s : Bytes)
  | arr  (xs : List JVal)
  | obj  (fs : List (Bytes × JVal))

mutual
  private def parseJValLen (bs : Bytes) : Option (JVal × { r : Bytes // r.length < bs.length }) :=
    let s := skipWs bs
    have hs : s.length ≤ bs.length := skipWs_le bs
    match s with
    | [] => none
    | 34 :: rest =>
      match parseJStringAux rest [] with
      | none => none
      | some (v, ⟨after, h1⟩) =>
        some (.str v, ⟨after, by simp only [List.length_cons] at hs; omega⟩)
    | 91 :: rest =>
      have hRestLt : rest.length < bs.length := by simp only [List.length_cons] at hs; omega
      (parseJArr rest []).map fun (v, ⟨after, hA⟩) => (v, ⟨after, by omega⟩)
    | 123 :: rest =>
      have hRestLt : rest.length < bs.length := by simp only [List.length_cons] at hs; omega
      (parseJObj rest []).map fun (v, ⟨after, hA⟩) => (v, ⟨after, by omega⟩)
    | b :: rest =>
      if isPrimChar b then
        match hP : takePrim rest with
        | (p, after) =>
          have h1 : after.length ≤ rest.length := by
            have := takePrim_snd_le rest; rw [hP] at this; exact this
          have hlt : after.length < bs.length := by simp only [List.length_cons] at hs; omega
          let tok := b :: p
          let val : JVal :=
            if tok == asciiBytes "null" then .null
            else if tok == asciiBytes "true" then .bool true
            else if tok == asciiBytes "false" then .bool false
            else .num tok
          some (val, ⟨after, hlt⟩)
      else none
  termination_by (bs.length, 0)
  decreasing_by
    all_goals (simp_wf; exact Prod.Lex.left _ _ (by omega))

  private def parseJArr (cur : Bytes) (acc : List JVal) :
      Option (JVal × { r : Bytes // r.length < cur.length }) :=
    let c := skipWs cur
    have hc : c.length ≤ cur.length := skipWs_le cur
    match c with
    | [] => none
    | 93 :: after =>
      some (.arr acc.reverse, ⟨after, by simp only [List.length_cons] at hc; omega⟩)
    | c' =>
      match parseJValLen c' with
      | none => none
      | some (v, ⟨after, hAfter⟩) =>
        let c2 := skipWs after
        have hc2 : c2.length ≤ after.length := skipWs_le after
        match c2 with
        | 93 :: after2 =>
          some (.arr (v :: acc).reverse, ⟨after2, by simp only [List.length_cons] at hc2; omega⟩)
        | 44 :: after2 =>
          have hA2 : after2.length < cur.length := by simp only [List.length_cons] at hc2; omega
          (parseJArr after2 (v :: acc)).map fun (res, ⟨r, hr⟩) => (res, ⟨r, by omega⟩)
        | _ => none
  termination_by (cur.length, 1)
  decreasing_by
    · simp_wf
      rcases Nat.lt_or_eq_of_le hc with hlt | heq
      · exact Prod.Lex.left _ _ hlt
      · rw [heq]; exact Prod.Lex.right _ Nat.zero_lt_one
    · simp_wf; exact Prod.Lex.left _ _ hA2

  private def parseJObj (cur : Bytes) (acc : List (Bytes × JVal)) :
      Option (JVal × { r : Bytes // r.length < cur.length }) :=
    let c := skipWs cur
    have hc : c.length ≤ cur.length := skipWs_le cur
    match c with
    | [] => none
    | 125 :: after =>
      some (.obj acc.reverse, ⟨after, by simp only [List.length_cons] at hc; omega⟩)
    | 34 :: kRest =>
      match parseJStringAux kRest [] with
      | none => none
      | some (key, ⟨afterK, hKlt⟩) =>
        let cCol := skipWs afterK
        have hcCol : cCol.length ≤ afterK.length := skipWs_le afterK
        match cCol with
        | 58 :: valStart =>
          have hVlt : valStart.length < cur.length := by
            simp only [List.length_cons] at hc hcCol; omega
          match parseJValLen valStart with
          | none => none
          | some (v, ⟨afterV, hAfterV⟩) =>
            let c2 := skipWs afterV
            have hc2 : c2.length ≤ afterV.length := skipWs_le afterV
            match c2 with
            | 125 :: after2 =>
              some (.obj ((key, v) :: acc).reverse, ⟨after2, by simp only [List.length_cons] at hc2; omega⟩)
            | 44 :: after2 =>
              have hA2 : after2.length < cur.length := by simp only [List.length_cons] at hc2; omega
              (parseJObj after2 ((key, v) :: acc)).map fun (res, ⟨r, hr⟩) => (res, ⟨r, by omega⟩)
            | _ => none
        | _ => none
    | _ => none
  termination_by (cur.length, 1)
  decreasing_by
    · simp_wf; exact Prod.Lex.left _ _ hVlt
    · simp_wf; exact Prod.Lex.left _ _ hA2
end

private def parseJson (bs : Bytes) : Option JVal :=
  (parseJValLen bs).map Prod.fst

private def jGet (j : JVal) (k : String) : Option JVal :=
  match j with
  | .obj fs =>
    let kb := asciiBytes k
    (fs.find? (fun p => p.1 == kb)).map Prod.snd
  | _ => none

private def jAsStr (j : JVal) : Option Bytes :=
  match j with | .str s => some s | _ => none

private def jAsNat (j : JVal) : Option Nat :=
  match j with
  | .num raw => parseNat raw
  | .str raw => parseNat raw
  | _ => none

private def jAsStrList (j : JVal) : List Bytes :=
  match j with
  | .arr xs => xs.filterMap jAsStr
  | _ => []

private def jIdRaw : JVal → Bytes
  | .num raw => raw
  | .str s   => jsonStr s
  | .bool b  => asciiBytes (if b then "true" else "false")
  | _        => asciiBytes "null"

/- ## 2. 冻结 IO 辅助原语（直接 `execve` 子进程采集、原子 ELF 落盘、依赖预设、目录/文本检索） -/

private def envGet (env : List (Bytes × Bytes)) (k : String) : Bytes :=
  let kb := asciiBytes k
  match env.find? (fun p => p.1 == kb) with
  | some (_, v) => v
  | none        => []

private def containsSubstr (needle : Bytes) : Bytes → Bool
  | [] => needle.isEmpty
  | xs@(_ :: tl) => if hasPrefix needle xs then true else containsSubstr needle tl

private def endsWith (suf xs : Bytes) : Bool :=
  hasPrefix suf.reverse xs.reverse

private def isDotOrDotDotBytes (bs : Bytes) : Bool :=
  bs == [46] || bs == [46, 46]

private def hasDotDot (p : Bytes) : Bool :=
  (splitByte 47 p).any (fun seg => seg == [46, 46])

private def isUnderDir (root path : Bytes) : Bool :=
  path == root || hasPrefix (root ++ [47]) path

private def ownershipPresetDeps (workspace : Bytes) : List Bytes :=
  [ "Ownership/Base.lean",
    "Ownership/Spec.lean",
    "Ownership/Prog.lean",
    "Ownership/ModelFunctor.lean",
    "Ownership/PosixLaws.lean",
    "Ownership/PosixFunctor.lean"
  ].map (fun s => joinPath workspace (asciiBytes s))

private def orchPresetDeps (workspace : Bytes) : List Bytes :=
  ownershipPresetDeps workspace ++
  [ "LojitaOrch/Spec.lean",
    "LojitaOrch/PosixFunctor.lean"
  ].map (fun s => joinPath workspace (asciiBytes s))

private def resolvePresetDeps (workspace preset : Bytes) (extraDeps : List Bytes) : List Bytes :=
  let base :=
    if preset == asciiBytes "orch" then orchPresetDeps workspace
    else if preset == asciiBytes "ownership" then ownershipPresetDeps workspace
    else []
  base ++ extraDeps.filter (fun d => !base.contains d)

private def inferEntryFromSrc (src : Bytes) : Bytes :=
  let nsPre := asciiBytes "namespace "
  let rec go : List Bytes → Bytes
    | [] => []
    | l :: ls =>
      let t := trim l
      if hasPrefix nsPre t then
        let rest := trim (t.drop nsPre.length)
        let modName := rest.takeWhile (fun b => b != 32 && b != 9 && b != 13)
        if modName.isEmpty then go ls else modName ++ asciiBytes ".app"
      else go ls
  go (splitByte 10 src)

private def stampFree : FreeSys CoreCaps Bytes := do
  let clkRes : Ret Nat ← FreeSys.call (PolyOp.getAttr (.clock false)).toSys hClock
  match clkRes with
  | .ok n => return natBytes n
  | _     => return asciiBytes "0"

private def runChildCaptureMachine (program : Bytes) (argv : List Bytes) (workDir : Bytes) :=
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
          return .error (asciiBytes "SPAWN_FAILED: " ++ program)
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

/-- 原子编译落盘静态 ELF（先写临时路径再 `rename`，避免覆写运行中 ELF 触发 `ETXTBSY`）。 -/
private def buildExeAtomicMachine (sockPath casDir : Bytes) (depPaths : List Bytes)
    (mainPath entry outBin : Bytes) :=
  (PosixMachine.ofFree stampFree).bind fun stamp =>
    let tmpBin := outBin ++ asciiBytes ".tmp." ++ stamp
    (buildExeAndSealMachine sockPath casDir depPaths mainPath entry tmpBin).bind fun r =>
      PosixMachine.ofFree (A := Except Bytes ExeSeal) do
        match r with
        | .error e =>
          let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none tmpBin false))).toSys hFs
          return .error e
        | .ok es =>
          let rnRes ← FreeSys.call
            (PolyOp.mutate (.graph (.rename none tmpBin none outBin false false))).toSys hFs
          match rnRes with
          | .ok () => return .ok es
          | _ =>
            let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none tmpBin false))).toSys hFs
            return .error (asciiBytes "ATOMIC_RENAME_FAILED: " ++ outBin)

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

private def readDirEntriesMachine (dirPath : Bytes) :=
  let dFlags : OpenFlags := { access := .readOnly, directory := true, cloexec := true }
  let openAct : FreeSys CoreCaps (Ret Fd) :=
    FreeSys.call (PolyOp.acquire (.openFile none dirPath dFlags 0)).toSys hFs
  (PosixMachine.ofFree openAct).bind fun oRes =>
    PosixMachine.doneOr (A := Except Bytes (List DirEntry)) <|
      match oRes with
      | .ok dfd =>
        .inr <|
          (PosixMachine.loop ([] : List DirEntry) fun acc =>
            PosixMachine.ofFree (A := List DirEntry ⊕ List DirEntry) do
              let r : Ret (List DirEntry) ← FreeSys.call (PolyOp.observe (.dirEntries dfd 128)).toSys hFs
              match r with
              | .ok [] => return .inr acc.reverse
              | .ok es => return .inl (es.reverse ++ acc)
              | _      => return .inr acc.reverse
          ).bind fun es =>
            PosixMachine.ofFree (A := Except Bytes (List DirEntry)) do
              let _ ← FreeSys.call (PolyOp.release (.fd dfd)).toSys hIo
              return .ok (es.filter (fun e => !isDotOrDotDotBytes e.name))
      | _ => .inl (.error (asciiBytes "OPEN_DIR_FAILED: " ++ dirPath))

private def searchFileLines (path query : Bytes) (raw : Bytes) (limit : Nat) : List Bytes :=
  let rec go (idx : Nat) (rem : List Bytes) (acc : List Bytes) (cnt : Nat) : List Bytes :=
    if cnt >= limit then acc.reverse
    else
      match rem with
      | [] => acc.reverse
      | l :: ls =>
        if containsSubstr query l then
          let hit := path ++ [58] ++ natBytes idx ++ [58] ++ (l.take 200)
          go (idx + 1) ls (hit :: acc) (cnt + 1)
        else
          go (idx + 1) ls acc cnt
  go 1 (splitByte 10 raw) [] 0

private def isTextExtMatch (extFilter name : Bytes) : Bool :=
  if extFilter.isEmpty then
    endsWith (asciiBytes ".lean") name ||
    endsWith (asciiBytes ".prog") name ||
    endsWith (asciiBytes ".md") name ||
    endsWith (asciiBytes ".json") name ||
    endsWith (asciiBytes ".conf") name ||
    endsWith (asciiBytes ".c") name ||
    endsWith (asciiBytes ".h") name
  else
    endsWith extFilter name

private def searchTreeMachine (rootDir query extFilter : Bytes) (maxHits : Nat) :=
  let capHits := if maxHits == 0 then 50 else min maxHits 120
  let State := List Bytes × List Bytes × Nat × Nat
  PosixMachine.loop ([rootDir], ([] : List Bytes), 0, 0) fun (stack, hits, hCnt, fCnt) =>
    PosixMachine.doneOr (A := State ⊕ Bytes) <|
      if hCnt >= capHits || fCnt >= 2000 then
        .inl (.inr (if hits.isEmpty then asciiBytes "(no matches)" else joinLines hits.reverse))
      else
        match stack with
        | [] =>
          .inl (.inr (if hits.isEmpty then asciiBytes "(no matches)" else joinLines hits.reverse))
        | cur :: rest =>
          .inr <|
            (readDirEntriesMachine cur).bind fun dRes =>
              eitherMachine <|
                match dRes with
                | .ok entries =>
                  let skipDir (n : Bytes) : Bool :=
                    n == asciiBytes ".git" || n == asciiBytes ".lake" || n == asciiBytes ".lojita" ||
                    n == asciiBytes "build"
                  let subDirs := entries.filterMap fun e =>
                    if e.kind == .directory && !skipDir e.name then some (joinPath cur e.name) else none
                  let matchFiles := entries.filterMap fun e =>
                    if e.kind != .directory && isTextExtMatch extFilter e.name then
                      some (joinPath cur e.name)
                    else none
                  .inl (PosixMachine.ofFree (A := State ⊕ Bytes)
                    (pure (.inl (matchFiles ++ subDirs ++ rest, hits, hCnt, fCnt))))
                | .error _ =>
                  .inr <|
                    (readFileBytesMachine cur).map fun rRes =>
                      match rRes with
                      | .ok raw =>
                        let found := searchFileLines cur query raw (capHits - hCnt)
                        .inl (rest, found.reverse ++ hits, hCnt + found.length, fCnt + 1)
                      | .error _ =>
                        .inl (rest, hits, hCnt, fCnt + 1)

/- ## 3. MCP JSON-RPC 2.0 协议定义与工具分发 -/

private def toolsListResultJson : Bytes := asciiBytes <|
  "{\"tools\":[" ++
  "{\"name\":\"ownership_run\",\"description\":\"UNIVERSAL Ownership Prog/Server runner (replaces bash/shell completely). Compiles any Lean 4 Ownership / PosixMachine CoreCaps module (inline code or main_file) via resident lojita-kerneld build-exe + verifyExeSeal, then executes the sealed static ELF directly via execve with zero bash/shell. Covers ALL POSIX IO (fs, stat, chmod, symlink, rename, spawnChild for git/external CLIs, Ownership workers/race/abort, local alwaysOn/lazySocket servers, sockets, clocks, signals).\",\"inputSchema\":{\"type\":\"object\",\"properties\":{\"code\":{\"type\":\"string\",\"description\":\"Inline Lean 4 module source (mutually exclusive with main_file)\"},\"main_file\":{\"type\":\"string\",\"description\":\"Path to existing .lean module (mutually exclusive with code)\"},\"entry\":{\"type\":\"string\",\"description\":\"Entry PosixMachine QName (optional: auto-inferred as <namespace>.app)\"},\"deps_preset\":{\"type\":\"string\",\"description\":\"Dependency preset: ownership (default), orch, or none\"},\"deps\":{\"type\":\"array\",\"items\":{\"type\":\"string\"},\"description\":\"Additional dependency .lean files in topological order\"},\"args\":{\"type\":\"array\",\"items\":{\"type\":\"string\"},\"description\":\"Command-line arguments passed to the compiled ELF\"},\"cwd\":{\"type\":\"string\",\"description\":\"Working directory for execution (default LOJITA_WORKSPACE)\"},\"keep_bin\":{\"type\":\"string\",\"description\":\"Optional path under .lojita/ to persist the sealed ELF for fast exe_run reuse\"}}}}," ++
  "{\"name\":\"exe_run\",\"description\":\"Execute any lojita-kerneld-sealed static ELF under .lojita/ (or cas:<64-hex-sha256> from TreeCAS) directly via execve (zero bash/shell). Optionally checks verifyExeSeal before running.\",\"inputSchema\":{\"type\":\"object\",\"properties\":{\"bin_path\":{\"type\":\"string\",\"description\":\"Path under .lojita/ (e.g. .lojita/own-showcase-bin) or cas:<sha256>\"},\"args\":{\"type\":\"array\",\"items\":{\"type\":\"string\"},\"description\":\"Arguments passed directly via execve\"},\"cwd\":{\"type\":\"string\",\"description\":\"Working directory (default LOJITA_WORKSPACE)\"},\"verify_blob\":{\"type\":\"string\",\"description\":\"Optional 64-hex ExeSeal binBlobHash to verify against lojita-kerneld before execution\"},\"verify_entry\":{\"type\":\"string\",\"description\":\"Optional entry QName paired with verify_blob\"}},\"required\":[\"bin_path\"]}}," ++
  "{\"name\":\"prog_run\",\"description\":\"Run a declarative .prog script directly via lojita-prog-runner static ELF (zero bash/shell).\",\"inputSchema\":{\"type\":\"object\",\"properties\":{\"script_path\":{\"type\":\"string\",\"description\":\"Path to .prog script (relative to cwd/workspace or absolute)\"},\"cwd\":{\"type\":\"string\",\"description\":\"Optional working directory (default LOJITA_WORKSPACE)\"}},\"required\":[\"script_path\"]}}," ++
  "{\"name\":\"prog_exec\",\"description\":\"Execute inline .prog script statements directly via lojita-prog-runner static ELF (zero bash/shell). Supports set, echo, mkdir, rm-tree, copy, copy-exec, write-file, assert-exists, assert-dir-empty, assert-no-proc, ping, node-init, verify, verify-refute, build-exe, verify-seal, run-exe, ledger-put-solved, ledger-show, wake, race.\",\"inputSchema\":{\"type\":\"object\",\"properties\":{\"script\":{\"type\":\"string\",\"description\":\"Full .prog script content\"},\"cwd\":{\"type\":\"string\",\"description\":\"Optional working directory (default LOJITA_WORKSPACE)\"}},\"required\":[\"script\"]}}," ++
  "{\"name\":\"kerneld_ping\",\"description\":\"Ping the resident lojita-kerneld compiler service over AF_UNIX.\",\"inputSchema\":{\"type\":\"object\",\"properties\":{\"sock\":{\"type\":\"string\",\"description\":\"Optional AF_UNIX socket path (default LOJITA_KERNEL_SOCK)\"}}}}," ++
  "{\"name\":\"kerneld_verify\",\"description\":\"Verify a Lean 4 module via resident lojita-kerneld (check-module) and return ModSeal or diagnostic.\",\"inputSchema\":{\"type\":\"object\",\"properties\":{\"file\":{\"type\":\"string\",\"description\":\"Target .lean file path\"},\"deps_preset\":{\"type\":\"string\",\"description\":\"Optional preset: none (default), ownership, or orch\"},\"deps\":{\"type\":\"array\",\"items\":{\"type\":\"string\"},\"description\":\"Dependency .lean file paths in topological order\"},\"cwd\":{\"type\":\"string\",\"description\":\"Optional base dir for relative paths (default LOJITA_WORKSPACE)\"}},\"required\":[\"file\"]}}," ++
  "{\"name\":\"kerneld_verify_refute\",\"description\":\"Verify a Lean 4 refutation theorem (-> False) via resident lojita-kerneld.\",\"inputSchema\":{\"type\":\"object\",\"properties\":{\"file\":{\"type\":\"string\"},\"witness\":{\"type\":\"string\",\"description\":\"Fully qualified witness declaration name\"},\"spec_type\":{\"type\":\"string\",\"description\":\"Optional expected spec type\"},\"deps_preset\":{\"type\":\"string\",\"description\":\"Optional preset: none (default), ownership, or orch\"},\"deps\":{\"type\":\"array\",\"items\":{\"type\":\"string\"}},\"cwd\":{\"type\":\"string\"}},\"required\":[\"file\",\"witness\"]}}," ++
  "{\"name\":\"kerneld_build_exe\",\"description\":\"Compile and seal a static Linux ELF executable via resident lojita-kerneld (build-exe + verify-seal + atomic rename from TreeCAS).\",\"inputSchema\":{\"type\":\"object\",\"properties\":{\"main_file\":{\"type\":\"string\",\"description\":\"Main .lean module path\"},\"entry\":{\"type\":\"string\",\"description\":\"Fully qualified PosixMachine entry (e.g. LojitaOrch.Main.app)\"},\"out_bin\":{\"type\":\"string\",\"description\":\"Output ELF path (e.g. .lojita/my-bin)\"},\"deps_preset\":{\"type\":\"string\",\"description\":\"Optional preset: none (default), ownership, or orch\"},\"deps\":{\"type\":\"array\",\"items\":{\"type\":\"string\"},\"description\":\"Dependency .lean files in topological order\"},\"cwd\":{\"type\":\"string\",\"description\":\"Optional base dir (default LOJITA_WORKSPACE)\"}},\"required\":[\"main_file\",\"entry\",\"out_bin\"]}}," ++
  "{\"name\":\"kerneld_verify_seal\",\"description\":\"Verify an ExeSeal (binBlobHash + entry) directly against resident lojita-kerneld.\",\"inputSchema\":{\"type\":\"object\",\"properties\":{\"bin_blob\":{\"type\":\"string\",\"description\":\"64-hex SHA-256 blob hash\"},\"entry\":{\"type\":\"string\",\"description\":\"Fully qualified entry QName\"},\"sock\":{\"type\":\"string\",\"description\":\"Optional AF_UNIX socket path\"}},\"required\":[\"bin_blob\",\"entry\"]}}," ++
  "{\"name\":\"orch_run\",\"description\":\"Invoke lojita-orch static ELF directly via execve (zero bash/shell).\",\"inputSchema\":{\"type\":\"object\",\"properties\":{\"args\":{\"type\":\"array\",\"items\":{\"type\":\"string\"},\"description\":\"Arguments passed directly to lojita-orch\"},\"cwd\":{\"type\":\"string\",\"description\":\"Optional working directory (default LOJITA_WORKSPACE)\"}},\"required\":[\"args\"]}}," ++
  "{\"name\":\"bench_run\",\"description\":\"Invoke lojita-bench-runner static ELF directly via execve (zero bash/shell).\",\"inputSchema\":{\"type\":\"object\",\"properties\":{\"manifest\":{\"type\":\"string\",\"description\":\"Path to benchmark manifest TSV\"},\"backend\":{\"type\":\"string\",\"description\":\"Optional backend name (default codex)\"},\"cwd\":{\"type\":\"string\"}},\"required\":[\"manifest\"]}}," ++
  "{\"name\":\"fs_list_dir\",\"description\":\"List entries in a directory using pure frozen-IO syscalls (zero ls/bash).\",\"inputSchema\":{\"type\":\"object\",\"properties\":{\"path\":{\"type\":\"string\",\"description\":\"Directory path (default LOJITA_WORKSPACE)\"}}}}," ++
  "{\"name\":\"fs_search\",\"description\":\"Search text files recursively by substring using pure frozen-IO syscalls (zero rg/grep/bash).\",\"inputSchema\":{\"type\":\"object\",\"properties\":{\"query\":{\"type\":\"string\"},\"dir\":{\"type\":\"string\",\"description\":\"Directory to search (default LOJITA_WORKSPACE)\"},\"ext\":{\"type\":\"string\",\"description\":\"Optional filename suffix filter (e.g. .lean or .prog)\"},\"max_hits\":{\"type\":\"integer\",\"description\":\"Max hits (default 50)\"}},\"required\":[\"query\"]}}" ++
  "]}"

private def mkToolReply (idRaw : Bytes) (isErr : Bool) (text : Bytes) : Bytes :=
  asciiBytes "{\"jsonrpc\":\"2.0\",\"id\":" ++ idRaw ++
  asciiBytes ",\"result\":{\"content\":[{\"type\":\"text\",\"text\":" ++ jsonStr text ++
  asciiBytes "}],\"isError\":" ++ asciiBytes (if isErr then "true" else "false") ++
  asciiBytes "}}\n"

private def mkResultReply (idRaw : Bytes) (resultJson : Bytes) : Bytes :=
  asciiBytes "{\"jsonrpc\":\"2.0\",\"id\":" ++ idRaw ++
  asciiBytes ",\"result\":" ++ resultJson ++ asciiBytes "}\n"

private def mkErrorReply (idRaw : Bytes) (code : Int) (msg : Bytes) : Bytes :=
  asciiBytes "{\"jsonrpc\":\"2.0\",\"id\":" ++ idRaw ++
  asciiBytes ",\"error\":{\"code\":" ++ asciiBytes (toString code) ++
  asciiBytes ",\"message\":" ++ jsonStr msg ++ asciiBytes "}}\n"

private def formatChildReply (idRaw : Bytes) (r : Except Bytes (Nat × Bytes)) : Bytes :=
  match r with
  | .error e => mkToolReply idRaw true e
  | .ok (rc, out) =>
    let header := asciiBytes "EXIT=" ++ natBytes rc ++ [10]
    mkToolReply idRaw (rc != 0) (header ++ out)

private def resolveWorkDir (workspace : Bytes) (args : JVal) : Bytes :=
  let c := (jGet args "cwd" >>= jAsStr).getD []
  if c.isEmpty then workspace else resolveAbs workspace c

private def buildAndRunOwnershipMachine (workspace kernelSock casDir : Bytes) (idRaw : Bytes)
    (depAbs : List Bytes) (mainPath entry keepBin workDir : Bytes) (argv : List Bytes)
    (cleanupSrc : Bool) :=
  (PosixMachine.ofFree stampFree).bind fun stamp =>
    let tmpBin := joinPath workspace (asciiBytes ".lojita/.tmp_own_" ++ stamp ++ asciiBytes ".bin")
    let targetBin := if keepBin.isEmpty then tmpBin else resolveAbs workspace keepBin
    (buildExeAtomicMachine kernelSock casDir depAbs mainPath entry targetBin).bind fun bRes =>
      eitherMachine <|
        match bRes with
        | .error e =>
          .inl <|
            PosixMachine.ofFree (A := Bytes) do
              if cleanupSrc then
                let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none mainPath false))).toSys hFs
              return mkToolReply idRaw true (asciiBytes "OWNERSHIP_BUILD_FAILED: " ++ e)
        | .ok es =>
          .inr <|
            (runChildCaptureMachine targetBin argv workDir).bind fun rRes =>
              PosixMachine.ofFree (A := Bytes) do
                if cleanupSrc then
                  let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none mainPath false))).toSys hFs
                if keepBin.isEmpty then
                  let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none targetBin false))).toSys hFs
                match rRes with
                | .error e => return mkToolReply idRaw true (asciiBytes "OWNERSHIP_EXEC_FAILED: " ++ e)
                | .ok (rc, out) =>
                  let hdr :=
                    asciiBytes "SEAL=" ++ es.binBlobHash ++
                    asciiBytes " ENTRY=" ++ es.entry ++
                    (if keepBin.isEmpty then [] else asciiBytes " BIN=" ++ targetBin) ++
                    [10] ++ asciiBytes "EXIT=" ++ natBytes rc ++ [10]
                  return mkToolReply idRaw (rc != 0) (hdr ++ out)

private def handleOwnershipRunMachine (workspace kernelSock casDir : Bytes) (idRaw : Bytes) (args : JVal) :=
  let codeRaw := (jGet args "code" >>= jAsStr).getD []
  let fileRaw := (jGet args "main_file" >>= jAsStr).getD []
  let entryRaw := (jGet args "entry" >>= jAsStr).getD []
  let presetRaw := (jGet args "deps_preset" >>= jAsStr).getD (asciiBytes "ownership")
  let depRaws := (jGet args "deps").map jAsStrList |>.getD []
  let argv := (jGet args "args").map jAsStrList |>.getD []
  let keepBin := (jGet args "keep_bin" >>= jAsStr).getD []
  let wd := resolveWorkDir workspace args
  let depAbs := resolvePresetDeps workspace presetRaw (depRaws.map (resolveAbs wd))
  PosixMachine.doneOr (A := Bytes) <|
    if codeRaw.isEmpty && fileRaw.isEmpty then
      .inl (mkToolReply idRaw true (asciiBytes "MISSING_ARG: provide either `code` or `main_file`"))
    else if !codeRaw.isEmpty then
      let effEntry := if entryRaw.isEmpty then inferEntryFromSrc codeRaw else entryRaw
      if effEntry.isEmpty then
        .inl (mkToolReply idRaw true (asciiBytes "MISSING_ENTRY: specify `entry` or declare `namespace <Mod>` with `def app`"))
      else
        .inr <|
          eitherMachine <| .inl <|
            (PosixMachine.ofFree stampFree).bind fun stamp =>
              let tmpSrc := joinPath workspace (asciiBytes ".lojita/.tmp_own_" ++ stamp ++ asciiBytes ".lean")
              (writeFileBytesMachine tmpSrc codeRaw 0o644).bind fun wRes =>
                PosixMachine.doneOr (A := Bytes) <|
                  match wRes with
                  | .error _ => .inl (mkToolReply idRaw true (asciiBytes "WRITE_TMP_LEAN_FAILED"))
                  | .ok ()   => .inr (buildAndRunOwnershipMachine workspace kernelSock casDir idRaw depAbs tmpSrc effEntry keepBin wd argv true)
    else
      let mainAbs := resolveAbs wd fileRaw
      .inr <|
        eitherMachine <| .inr <|
          (PosixMachine.doneOr (A := Except Bytes Bytes) <|
            if !entryRaw.isEmpty then .inl (.ok entryRaw)
            else
              .inr <|
                (readFileBytesMachine mainAbs).map fun r =>
                  match r with
                  | .ok raw =>
                    let inf := inferEntryFromSrc raw
                    if inf.isEmpty then .error (asciiBytes "MISSING_ENTRY: specify `entry` or declare `namespace <Mod>`")
                    else .ok inf
                  | .error _ => .error (asciiBytes "READ_MAIN_FILE_FAILED: " ++ mainAbs)
          ).bind fun eRes =>
            PosixMachine.doneOr (A := Bytes) <|
              match eRes with
              | .error e => .inl (mkToolReply idRaw true e)
              | .ok effEntry =>
                .inr (buildAndRunOwnershipMachine workspace kernelSock casDir idRaw depAbs mainAbs effEntry keepBin wd argv false)

private def handleExeRunMachine (workspace kernelSock casDir : Bytes) (idRaw : Bytes) (args : JVal) :=
  let binRaw := (jGet args "bin_path" >>= jAsStr).getD []
  let argv := (jGet args "args").map jAsStrList |>.getD []
  let wd := resolveWorkDir workspace args
  let vBlob := (jGet args "verify_blob" >>= jAsStr).getD []
  let vEntry := (jGet args "verify_entry" >>= jAsStr).getD []
  let lojitaDir := joinPath workspace (asciiBytes ".lojita")
  let casPre := asciiBytes "cas:"
  PosixMachine.doneOr (A := Bytes) <|
    if binRaw.isEmpty then
      .inl (mkToolReply idRaw true (asciiBytes "MISSING_ARG: bin_path"))
    else
      .inr <|
        (PosixMachine.doneOr (A := Except Bytes Unit) <|
          if vBlob.isEmpty || vEntry.isEmpty then .inl (.ok ())
          else
            .inr <|
              (verifySealOracleMachine kernelSock vBlob vEntry).map fun r =>
                match r with
                | .ok true  => .ok ()
                | .ok false => .error (asciiBytes "EXE_SEAL_INVALID")
                | .error e  => .error (asciiBytes "EXE_SEAL_CHECK_FAILED: " ++ e)
        ).bind fun sealRes =>
          PosixMachine.doneOr (A := Bytes) <|
            match sealRes with
            | .error e => .inl (mkToolReply idRaw true e)
            | .ok () =>
              if hasPrefix casPre binRaw then
                let hash := binRaw.drop 4
                let blobPath := joinPath (joinPath casDir (asciiBytes "blob")) hash
                .inr <|
                  eitherMachine <| .inl <|
                    (PosixMachine.ofFree stampFree).bind fun stamp =>
                      let tmpExe := joinPath lojitaDir (asciiBytes ".tmp_cas_run_" ++ stamp)
                      (copyFileStreamMachine blobPath tmpExe 0o755).bind fun cRes =>
                        PosixMachine.doneOr (A := Bytes) <|
                          match cRes with
                          | .error _ => .inl (mkToolReply idRaw true (asciiBytes "CAS_BLOB_STAGE_FAILED: " ++ hash))
                          | .ok () =>
                            .inr <|
                              (runChildCaptureMachine tmpExe argv wd).bind fun rRes =>
                                PosixMachine.ofFree (A := Bytes) do
                                  let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none tmpExe false))).toSys hFs
                                  return formatChildReply idRaw rRes
              else
                let binAbs := resolveAbs workspace binRaw
                if hasDotDot binAbs || !isUnderDir lojitaDir binAbs then
                  .inl (mkToolReply idRaw true (asciiBytes "EXE_RUN_DENIED: bin_path must be a sealed ELF under .lojita/ or cas:<sha256> (no raw shell binaries): " ++ binRaw))
                else
                  .inr <|
                    eitherMachine <| .inr <|
                      (runChildCaptureMachine binAbs argv wd).map (formatChildReply idRaw)

private def callToolMachine (workspace kernelSock casDir : Bytes) (idRaw toolName : Bytes) (args : JVal) :=
  eitherMachine <|
    if toolName == asciiBytes "ownership_run" then
      .inl <| eitherMachine <| .inl <| eitherMachine <| .inl <|
        handleOwnershipRunMachine workspace kernelSock casDir idRaw args
    else if toolName == asciiBytes "exe_run" then
      .inl <| eitherMachine <| .inl <| eitherMachine <| .inr <|
        handleExeRunMachine workspace kernelSock casDir idRaw args
    else if toolName == asciiBytes "prog_run" then
      .inl <| eitherMachine <| .inr <| eitherMachine <| .inl <| eitherMachine <| .inl <|
        let sp := (jGet args "script_path" >>= jAsStr).getD []
        let wd := resolveWorkDir workspace args
        PosixMachine.doneOr (A := Bytes) <|
          if sp.isEmpty then .inl (mkToolReply idRaw true (asciiBytes "MISSING_ARG: script_path"))
          else
            let runnerBin := joinPath workspace (asciiBytes ".lojita/lojita-prog-runner")
            .inr ((runChildCaptureMachine runnerBin [sp] wd).map (formatChildReply idRaw))
    else if toolName == asciiBytes "prog_exec" then
      .inl <| eitherMachine <| .inr <| eitherMachine <| .inl <| eitherMachine <| .inr <|
        let body := (jGet args "script" >>= jAsStr).getD []
        let wd := resolveWorkDir workspace args
        PosixMachine.doneOr (A := Bytes) <|
          if body.isEmpty then .inl (mkToolReply idRaw true (asciiBytes "MISSING_ARG: script"))
          else
            .inr <|
              (PosixMachine.ofFree stampFree).bind fun stamp =>
                let tmpPath := joinPath workspace (asciiBytes ".lojita/.tmp_agy_prog_" ++ stamp ++ asciiBytes ".prog")
                (writeFileBytesMachine tmpPath body 0o644).bind fun wRes =>
                  PosixMachine.doneOr (A := Bytes) <|
                    match wRes with
                    | .error _ => .inl (mkToolReply idRaw true (asciiBytes "WRITE_TMP_PROG_FAILED: " ++ tmpPath))
                    | .ok () =>
                      let runnerBin := joinPath workspace (asciiBytes ".lojita/lojita-prog-runner")
                      .inr <|
                        (runChildCaptureMachine runnerBin [tmpPath] wd).bind fun cRes =>
                          PosixMachine.ofFree (A := Bytes) do
                            let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none tmpPath false))).toSys hFs
                            return formatChildReply idRaw cRes
    else if toolName == asciiBytes "kerneld_ping" then
      .inl <| eitherMachine <| .inr <| eitherMachine <| .inr <| eitherMachine <| .inl <|
        let sArg := (jGet args "sock" >>= jAsStr).getD []
        let effSock := if sArg.isEmpty then kernelSock else sArg
        (pingOracleMachine effSock).map fun r =>
          match r with
          | .ok ms   => mkToolReply idRaw false (asciiBytes "OK mod=" ++ ms.modName ++ asciiBytes " snap=" ++ ms.snapHash)
          | .error e => mkToolReply idRaw true (asciiBytes "PING_FAILED: " ++ e)
    else if toolName == asciiBytes "kerneld_verify" then
      .inl <| eitherMachine <| .inr <| eitherMachine <| .inr <| eitherMachine <| .inr <| eitherMachine <| .inl <|
        let fRaw := (jGet args "file" >>= jAsStr).getD []
        let preset := (jGet args "deps_preset" >>= jAsStr).getD (asciiBytes "none")
        let depRaws := (jGet args "deps").map jAsStrList |>.getD []
        let wd := resolveWorkDir workspace args
        PosixMachine.doneOr (A := Bytes) <|
          if fRaw.isEmpty then .inl (mkToolReply idRaw true (asciiBytes "MISSING_ARG: file"))
          else
            let fAbs := resolveAbs wd fRaw
            let depAbs := resolvePresetDeps workspace preset (depRaws.map (resolveAbs wd))
            .inr <|
              (verifyModuleMachine kernelSock depAbs fAbs).map fun r =>
                match r with
                | .ok ms   => mkToolReply idRaw false (asciiBytes "OK mod=" ++ ms.modName ++ asciiBytes " snap=" ++ ms.snapHash)
                | .error e => mkToolReply idRaw true (asciiBytes "REJECTED: " ++ e)
    else if toolName == asciiBytes "kerneld_verify_refute" then
      .inl <| eitherMachine <| .inr <| eitherMachine <| .inr <| eitherMachine <| .inr <| eitherMachine <| .inr <|
        let fRaw := (jGet args "file" >>= jAsStr).getD []
        let wit := (jGet args "witness" >>= jAsStr).getD []
        let specT := (jGet args "spec_type" >>= jAsStr).getD []
        let preset := (jGet args "deps_preset" >>= jAsStr).getD (asciiBytes "none")
        let depRaws := (jGet args "deps").map jAsStrList |>.getD []
        let wd := resolveWorkDir workspace args
        PosixMachine.doneOr (A := Bytes) <|
          if fRaw.isEmpty || wit.isEmpty then
            .inl (mkToolReply idRaw true (asciiBytes "MISSING_ARG: file and witness required"))
          else
            let fAbs := resolveAbs wd fRaw
            let depAbs := resolvePresetDeps workspace preset (depRaws.map (resolveAbs wd))
            .inr <|
              (verifyRefuteMachine kernelSock depAbs fAbs wit specT).map fun r =>
                match r with
                | .ok ms   => mkToolReply idRaw false (asciiBytes "OK_REFUTE mod=" ++ ms.modName ++ asciiBytes " snap=" ++ ms.snapHash)
                | .error e => mkToolReply idRaw true (asciiBytes "REJECTED: " ++ e)
    else if toolName == asciiBytes "kerneld_build_exe" then
      .inr <| eitherMachine <| .inl <| eitherMachine <| .inl <| eitherMachine <| .inl <|
        let mRaw := (jGet args "main_file" >>= jAsStr).getD []
        let entry := (jGet args "entry" >>= jAsStr).getD []
        let outRaw := (jGet args "out_bin" >>= jAsStr).getD []
        let preset := (jGet args "deps_preset" >>= jAsStr).getD (asciiBytes "none")
        let depRaws := (jGet args "deps").map jAsStrList |>.getD []
        let wd := resolveWorkDir workspace args
        PosixMachine.doneOr (A := Bytes) <|
          if mRaw.isEmpty || entry.isEmpty || outRaw.isEmpty then
            .inl (mkToolReply idRaw true (asciiBytes "MISSING_ARG: main_file, entry, out_bin required"))
          else
            let mAbs := resolveAbs wd mRaw
            let outAbs := resolveAbs wd outRaw
            let depAbs := resolvePresetDeps workspace preset (depRaws.map (resolveAbs wd))
            .inr <|
              (buildExeAtomicMachine kernelSock casDir depAbs mAbs entry outAbs).map fun r =>
                match r with
                | .ok es =>
                  mkToolReply idRaw false
                    (asciiBytes "OK_EXE entry=" ++ es.entry ++ asciiBytes " binBlob=" ++ es.binBlobHash ++
                     asciiBytes " out=" ++ outAbs)
                | .error e =>
                  mkToolReply idRaw true (asciiBytes "BUILD_EXE_FAILED: " ++ e)
    else if toolName == asciiBytes "kerneld_verify_seal" then
      .inr <| eitherMachine <| .inl <| eitherMachine <| .inl <| eitherMachine <| .inr <|
        let blob := (jGet args "bin_blob" >>= jAsStr).getD []
        let entry := (jGet args "entry" >>= jAsStr).getD []
        let sArg := (jGet args "sock" >>= jAsStr).getD []
        let effSock := if sArg.isEmpty then kernelSock else sArg
        PosixMachine.doneOr (A := Bytes) <|
          if blob.isEmpty || entry.isEmpty then
            .inl (mkToolReply idRaw true (asciiBytes "MISSING_ARG: bin_blob and entry required"))
          else
            .inr <|
              (verifySealOracleMachine effSock blob entry).map fun r =>
                match r with
                | .ok true  => mkToolReply idRaw false (asciiBytes "VALID=true")
                | .ok false => mkToolReply idRaw true (asciiBytes "VALID=false")
                | .error e  => mkToolReply idRaw true (asciiBytes "VERIFY_SEAL_FAILED: " ++ e)
    else if toolName == asciiBytes "orch_run" then
      .inr <| eitherMachine <| .inl <| eitherMachine <| .inr <|
        let argList := (jGet args "args").map jAsStrList |>.getD []
        let wd := resolveWorkDir workspace args
        let orchBin := joinPath workspace (asciiBytes ".lojita/lojita-orch")
        (runChildCaptureMachine orchBin argList wd).map (formatChildReply idRaw)
    else if toolName == asciiBytes "bench_run" then
      .inr <| eitherMachine <| .inr <| eitherMachine <| .inl <|
        let man := (jGet args "manifest" >>= jAsStr).getD []
        let bk := (jGet args "backend" >>= jAsStr).getD []
        let wd := resolveWorkDir workspace args
        PosixMachine.doneOr (A := Bytes) <|
          if man.isEmpty then .inl (mkToolReply idRaw true (asciiBytes "MISSING_ARG: manifest"))
          else
            let benchBin := joinPath workspace (asciiBytes ".lojita/lojita-bench-runner")
            let argv := if bk.isEmpty then [man] else [man, bk]
            .inr ((runChildCaptureMachine benchBin argv wd).map (formatChildReply idRaw))
    else if toolName == asciiBytes "fs_list_dir" then
      .inr <| eitherMachine <| .inr <| eitherMachine <| .inr <| eitherMachine <| .inl <|
        let pRaw := (jGet args "path" >>= jAsStr).getD []
        let target := if pRaw.isEmpty then workspace else resolveAbs workspace pRaw
        (readDirEntriesMachine target).map fun r =>
          match r with
          | .error e => mkToolReply idRaw true e
          | .ok es =>
            let lines := es.map fun e =>
              if e.kind == .directory then e.name ++ [47] else e.name
            mkToolReply idRaw false (joinLines lines)
    else if toolName == asciiBytes "fs_search" then
      .inr <| eitherMachine <| .inr <| eitherMachine <| .inr <| eitherMachine <| .inr <| eitherMachine <| .inl <|
        let q := (jGet args "query" >>= jAsStr).getD []
        let dRaw := (jGet args "dir" >>= jAsStr).getD []
        let ext := (jGet args "ext" >>= jAsStr).getD []
        let maxH := (jGet args "max_hits" >>= jAsNat).getD 50
        let target := if dRaw.isEmpty then workspace else resolveAbs workspace dRaw
        PosixMachine.doneOr (A := Bytes) <|
          if q.isEmpty then .inl (mkToolReply idRaw true (asciiBytes "MISSING_ARG: query"))
          else
            .inr <|
              (searchTreeMachine target q ext maxH).map fun out =>
                mkToolReply idRaw false out
    else
      .inr <| eitherMachine <| .inr <| eitherMachine <| .inr <| eitherMachine <| .inr <| eitherMachine <| .inr <|
        PosixMachine.ofFree (A := Bytes) (pure (mkToolReply idRaw true (asciiBytes "UNKNOWN_TOOL: " ++ toolName)))

private def handleRpcLineMachine (workspace kernelSock casDir line : Bytes) :=
  let t := trim line
  PosixMachine.doneOr (A := Bytes) <|
    if t.isEmpty then .inl []
    else
      match parseJson t with
      | none => .inl (mkErrorReply (asciiBytes "null") (-32700) (asciiBytes "Parse error"))
      | some j =>
        match jGet j "id" with
        | none => .inl []
        | some idVal =>
          let idRaw := jIdRaw idVal
          let method := (jGet j "method" >>= jAsStr).getD []
          if method == asciiBytes "initialize" then
            let clientVer :=
              match jGet j "params" >>= (fun p => jGet p "protocolVersion") >>= jAsStr with
              | some v => if v.isEmpty then asciiBytes "2024-11-05" else v
              | none   => asciiBytes "2024-11-05"
            let res :=
              asciiBytes "{\"protocolVersion\":" ++ jsonStr clientVer ++
              asciiBytes ",\"capabilities\":{\"tools\":{}},\"serverInfo\":{\"name\":\"lojita-server\",\"version\":\"0.2.0\"}}"
            .inl (mkResultReply idRaw res)
          else if method == asciiBytes "ping" then
            .inl (mkResultReply idRaw (asciiBytes "{}"))
          else if method == asciiBytes "tools/list" then
            .inl (mkResultReply idRaw toolsListResultJson)
          else if method == asciiBytes "resources/list" then
            .inl (mkResultReply idRaw (asciiBytes "{\"resources\":[]}"))
          else if method == asciiBytes "resources/templates/list" then
            .inl (mkResultReply idRaw (asciiBytes "{\"resourceTemplates\":[]}"))
          else if method == asciiBytes "prompts/list" then
            .inl (mkResultReply idRaw (asciiBytes "{\"prompts\":[]}"))
          else if method == asciiBytes "tools/call" then
            let params := (jGet j "params").getD .null
            let toolName := (jGet params "name" >>= jAsStr).getD []
            let toolArgs := (jGet params "arguments").getD (.obj [])
            .inr (callToolMachine workspace kernelSock casDir idRaw toolName toolArgs)
          else
            .inl (mkErrorReply idRaw (-32601) (asciiBytes "Method not found: " ++ method))

private def drainLinesMachine (workspace kernelSock casDir : Bytes) (buf : Bytes) :=
  PosixMachine.loop buf fun cur =>
    PosixMachine.doneOr (A := Bytes ⊕ Bytes) <|
      match splitFirst 10 cur with
      | none => .inl (.inr cur)
      | some (line, rest) =>
        .inr <|
          (handleRpcLineMachine workspace kernelSock casDir line).bind fun reply =>
            PosixMachine.doneOr (A := Bytes ⊕ Bytes) <|
              if reply.isEmpty then .inl (.inl rest)
              else .inr ((writeStdoutMachine reply).map fun () => .inl rest)

def app :=
  (PosixMachine.ofFree (A := Bytes × Bytes × Bytes) do
    let cwdRes : Ret Bytes ← FreeSys.call (PolyOp.getAttr .cwd).toSys hFs
    let cwd : Bytes := match cwdRes with | .ok p => p | _ => asciiBytes "."
    let envRes : Ret (List (Bytes × Bytes)) ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
    let env : List (Bytes × Bytes) := match envRes with | .ok xs => xs | _ => []
    let ws := let w := envGet env "LOJITA_WORKSPACE"; if w.isEmpty then cwd else w
    let sock := let s := envGet env "LOJITA_KERNEL_SOCK"; if s.isEmpty then joinPath ws (asciiBytes ".lojita/kerneld.sock") else s
    let cas := let c := envGet env "LOJITA_CAS_DIR"; if c.isEmpty then joinPath ws (asciiBytes ".lojita/cas") else c
    return (ws, sock, cas)
  ).bind fun (ws, sock, cas) =>
    PosixMachine.loop ([] : Bytes) fun buf =>
      let readAct : FreeSys CoreCaps (Ret ByteArray) :=
        FreeSys.call (PolyOp.observe (.stream 0 65536 none)).toSys hIo
      (PosixMachine.ofFree readAct).bind fun rRes =>
        PosixMachine.doneOr (A := Bytes ⊕ UInt32) <|
          match rRes with
          | .err .EINTR => .inl (.inl buf)
          | .ok chunk =>
            if chunk.size == 0 then .inl (.inr (0 : UInt32))
            else
              let nextBuf := buf ++ chunk.data.toList
              .inr ((drainLinesMachine ws sock cas nextBuf).map fun rem => .inl rem)
          | _ => .inl (.inr (0 : UInt32))

end LojitaOrch.AgyMcpMain

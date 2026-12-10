import LojitaCtx.Io.Buf
import LojitaCtx.Oracle.PosixFunctor
import Ownership.PosixFunctor
import LojitaOrch.Spec
import LojitaOrch.PosixFunctor

namespace LojitaOrch.PsiMcpMain
open LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle
open Ownership.PosixFunctor LojitaOrch.Spec LojitaOrch.PosixFunctor

/-
# 纯 Lean 4 冻结 IO Ψ 工具面 MCP Server 静态 ELF（`LojitaOrch.PsiMcpMain`）

100% 脱离 shell/bash：零 Python、零 Bash、零 `IO.*`、零 `sorry`/`partial`/`fuel`。
为关掉 `shell_tool` 的 `codex-cli` 提供严格受 `Ownership` 所有权与 `lojita-kerneld` 约束的纯 Ψ（`SharedCtx`）工具面：
- `psi_read_file`：只读读取 `$LOJITA_NODE_DIR` 或 `$LOJITA_WORKSPACE`（含 `.lake/packages`）内文件；
- `psi_list_dir`：只读列出允许路径下的目录条目；
- `psi_search`：纯冻结 IO 子串搜索 `.lean` 文件（零 `rg`/bash）；
- `psi_write_src`：硬门禁——**仅允许写入 `$LOJITA_NODE_DIR/src/` 内部**，物理封堵越界写与篡改冻结文件；
- `psi_verify`：直连 `LOJITA_KERNEL_SOCK` 调用 `lojita-kerneld check-module` 验章；
- `psi_verify_refute`：直连 `LOJITA_KERNEL_SOCK` 跑强类型反驳门禁（`→ False`）；
- `psi_ledger_show`：读取本节点单调印章账本。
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
      if b == 34 then go rest (34 :: 92 :: acc)        -- \"
      else if b == 92 then go rest (92 :: 92 :: acc)   -- \\
      else if b == 10 then go rest (110 :: 92 :: acc)  -- \n
      else if b == 13 then go rest (114 :: 92 :: acc)  -- \r
      else if b == 9  then go rest (116 :: 92 :: acc)  -- \t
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
  if b == 110 then 10      -- \n
  else if b == 114 then 13 -- \r
  else if b == 116 then 9  -- \t
  else if b == 98  then 8  -- \b
  else if b == 102 then 12 -- \f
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

/- 带词典序结构大小归约 `(len, 0/1)` 的纯总函数 JSON 解析器（零 `partial`、零 `fuel`）。 -/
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

/- ## 2. 路径安全边界与纯冻结 IO 工具实现 -/

private def envGet (env : List (Bytes × Bytes)) (k : String) : Bytes :=
  let kb := asciiBytes k
  match env.find? (fun p => p.1 == kb) with
  | some (_, v) => v
  | none        => []

private def hasDotDot (p : Bytes) : Bool :=
  (splitByte 47 p).any (fun seg => seg == [46, 46])

private def isUnderDir (root path : Bytes) : Bool :=
  path == root || hasPrefix (root ++ [47]) path

private def isAllowedReadPath (nodeDir workspace p : Bytes) : Bool :=
  !hasDotDot p && (isUnderDir nodeDir p || isUnderDir workspace p)

private def stripSrcPrefix (rel : Bytes) : Bytes :=
  if hasPrefix (asciiBytes "src/") rel then rel.drop 4
  else if hasPrefix (asciiBytes "./src/") rel then rel.drop 6
  else if hasPrefix (asciiBytes "./") rel then rel.drop 2
  else rel

private def pathPrefixes (p : Bytes) : List Bytes :=
  let isAbs := p.head? == some 47
  let segs := (splitByte 47 p).filter (fun s => !s.isEmpty)
  let rec go (rem : List Bytes) (cur : Bytes) (acc : List Bytes) : List Bytes :=
    match rem with
    | [] => acc.reverse
    | s :: ss =>
      let next := if cur.isEmpty then (if isAbs then [47] ++ s else s) else cur ++ [47] ++ s
      go ss next (next :: acc)
  go segs [] []

private def parentDir (p : Bytes) : Bytes :=
  let segs := splitByte 47 p
  match segs.reverse with
  | [] => []
  | _ :: [] => []
  | _ :: revParent =>
    let joined := revParent.reverse.foldl (fun acc s => if acc.isEmpty then s else acc ++ [47] ++ s) []
    if p.head? == some 47 && joined.head? != some 47 then [47] ++ joined else joined

private def mkdirParentsFree (p : Bytes) : FreeSys CoreCaps (Except Bytes Unit) := do
  let rec go : List Bytes → FreeSys CoreCaps (Except Bytes Unit)
    | [] => return .ok ()
    | d :: ds => do
      match ← mkdirIfMissingFree d with
      | .ok () => go ds
      | .error _ => return .error (asciiBytes "MKDIR_FAILED: " ++ d)
  go (pathPrefixes p)

private def containsSubstr (needle : Bytes) : Bytes → Bool
  | [] => needle.isEmpty
  | xs@(_ :: tl) => if hasPrefix needle xs then true else containsSubstr needle tl

private def endsWith (suf xs : Bytes) : Bool :=
  hasPrefix suf.reverse xs.reverse

private def isDotOrDotDotBytes (bs : Bytes) : Bool :=
  bs == [46] || bs == [46, 46]

private def formatNumberedLines (raw : Bytes) (startLine endLine : Nat) : Bytes :=
  let lines := splitByte 10 raw
  let total := lines.length
  let s0 := if startLine == 0 then 1 else startLine
  let e0 := if endLine == 0 then min total (s0 + 3999) else min total endLine
  let rec go (idx : Nat) (rem : List Bytes) (acc : List Bytes) : List Bytes :=
    match rem with
    | [] => acc.reverse
    | l :: ls =>
      if idx > e0 then acc.reverse
      else if idx < s0 then go (idx + 1) ls acc
      else go (idx + 1) ls ((natBytes idx ++ asciiBytes ": " ++ l) :: acc)
  let body := joinLines (go 1 lines [])
  asciiBytes "lines " ++ natBytes s0 ++ asciiBytes "-" ++ natBytes e0 ++
  asciiBytes " of " ++ natBytes total ++ [10] ++ body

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

private def searchFileLines (path query : Bytes) (raw : Bytes) (limit : Nat) : List Bytes :=
  let rec go (idx : Nat) (rem : List Bytes) (acc : List Bytes) (cnt : Nat) : List Bytes :=
    if cnt >= limit then acc.reverse
    else
      match rem with
      | [] => acc.reverse
      | l :: ls =>
        if containsSubstr query l then
          let hit := path ++ [58] ++ natBytes idx ++ [58] ++ (l.take 1000)
          go (idx + 1) ls (hit :: acc) (cnt + 1)
        else
          go (idx + 1) ls acc cnt
  go 1 (splitByte 10 raw) [] 0

/-- 纯冻结 IO 目录树文本搜索（支持任意扩展名过滤，零 `rg`/bash、零 `fuel` 溢出风险）。 -/
private def searchTreeMachine (rootDir query extFilter : Bytes) (maxHits : Nat) :=
  let capHits := if maxHits == 0 then 100 else min maxHits 500
  let State := List Bytes × List Bytes × Nat × Nat -- (stack, hits, hitCount, filesVisited)
  PosixMachine.loop ([rootDir], ([] : List Bytes), 0, 0) fun (stack, hits, hCnt, fCnt) =>
    PosixMachine.doneOr (A := State ⊕ Bytes) <|
      if hCnt >= capHits || fCnt >= 10000 then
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

private def applyDepsPreset (workspace preset : Bytes) (resolvedExtra : List Bytes) : List Bytes :=
  let base :=
    if preset == asciiBytes "orch" then orchPresetDeps workspace
    else if preset == asciiBytes "ownership" then ownershipPresetDeps workspace
    else []
  base ++ resolvedExtra.filter (fun d => !base.contains d)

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

private def resolveReadCandidate (nodeDir workspace p : Bytes) : Bytes :=
  if p.isEmpty then nodeDir
  else if p.head? == some 47 then p
  else joinPath nodeDir p

private def resolveDepCandidateFree (nodeDir workspace p : Bytes) : FreeSys CoreCaps Bytes := do
  if p.head? == some 47 then return p
  let cand1 := joinPath nodeDir p
  let flags : OpenFlags := { access := .readOnly, cloexec := true }
  let r : Ret Fd ← FreeSys.call (PolyOp.acquire (.openFile none cand1 flags 0)).toSys hFs
  match r with
  | .ok fd =>
    let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
    return cand1
  | _ => return joinPath workspace p

private def resolveDepsFree (nodeDir workspace : Bytes) : List Bytes → FreeSys CoreCaps (List Bytes)
  | [] => return []
  | p :: ps => do
    let r ← resolveDepCandidateFree nodeDir workspace p
    let rs ← resolveDepsFree nodeDir workspace ps
    return r :: rs

private def isSafeRelPath (p : Bytes) : Bool :=
  !p.isEmpty && p.head? != some 47 && !hasDotDot p

private def clockMsFree : FreeSys CoreCaps Nat := do
  let r : Ret Nat ← FreeSys.call (PolyOp.getAttr (.clock false)).toSys hClock
  match r with
  | .ok ns => return ns / 1000000
  | _      => return 0

private def formatRaceOut (out : RaceOutcome) : Bytes :=
  match out with
  | .wonSolved bName mSeal ses =>
    asciiBytes "WON_SOLVED branch=" ++ bName ++
    asciiBytes " mod=" ++ mSeal.modName ++
    asciiBytes " snap=" ++ mSeal.snapHash ++
    asciiBytes " session=" ++ ses
  | .wonRefuted bName rSeal ses =>
    asciiBytes "WON_REFUTED branch=" ++ bName ++
    asciiBytes " mod=" ++ rSeal.modName ++
    asciiBytes " snap=" ++ rSeal.snapHash ++
    asciiBytes " session=" ++ ses
  | .blocked rKey rSeal =>
    asciiBytes "BLOCKED refuted_key=" ++ rKey ++
    asciiBytes " mod=" ++ rSeal.modName ++
    asciiBytes " snap=" ++ rSeal.snapHash
  | .timeout detail =>
    asciiBytes "TIMEOUT: " ++ detail
  | .failed detail =>
    asciiBytes "FAILED: " ++ detail

/-- 纯冻结 IO 受限执行本节点内已签发静态 ELF（零 bash、独立进程组、超时 `-SIGKILL` 强杀回收、无 16KB 截断）。 -/
private def runNodeExeMachine (nodeDir workDir exeAbs : Bytes) (args : List Bytes) (stdinBytes : Bytes)
    (timeoutMs : Nat) :=
  let capMs := if timeoutMs == 0 then 60000 else min timeoutMs 600000
  (PosixMachine.ofFree stampFree).bind fun stamp =>
    let inPath  := joinPath nodeDir (asciiBytes ".node/run_in_" ++ stamp ++ asciiBytes ".tmp")
    let outPath := joinPath nodeDir (asciiBytes ".node/run_out_" ++ stamp ++ asciiBytes ".tmp")
    let errPath := joinPath nodeDir (asciiBytes ".node/run_err_" ++ stamp ++ asciiBytes ".tmp")
    (PosixMachine.ofFree (ensureNodeDirsFree nodeDir)).bind fun _ =>
      (writeFileBytesMachine inPath stdinBytes 0o644).bind fun wRes =>
        PosixMachine.doneOr (A := Except Bytes Bytes) <|
          match wRes with
          | .error _ => .inl (.error (asciiBytes "WRITE_STDIN_TMP_FAILED"))
          | .ok () =>
            .inr <|
              (PosixMachine.ofFree (A := Except Bytes (Fd × Nat)) do
                let rFlags : OpenFlags := { access := .readOnly, cloexec := true }
                let wFlags : OpenFlags := { access := .writeOnly, create := true, trunc := true, cloexec := true }
                let iRes : Ret Fd ← FreeSys.call (PolyOp.acquire (.openFile none inPath rFlags 0)).toSys hFs
                let oRes : Ret Fd ← FreeSys.call (PolyOp.acquire (.openFile none outPath wFlags 0o644)).toSys hFs
                let eRes : Ret Fd ← FreeSys.call (PolyOp.acquire (.openFile none errPath wFlags 0o644)).toSys hFs
                match iRes, oRes, eRes with
                | .ok ifd, .ok ofd, .ok efd =>
                  let t0 ← clockMsFree
                  let spec : SpawnSpec := {
                    program         := exeAbs
                    argv            := exeAbs :: args
                    envOverride     := none
                    cwd             := some workDir
                    fdMap           := [(ifd, 0), (ofd, 1), (efd, 2)]
                    newProcessGroup := true
                  }
                  let chRes : Ret Fd ← FreeSys.call (PolyOp.acquire (.spawnChild spec)).toSys hProc
                  let _ ← FreeSys.call (PolyOp.release (.fd ifd)).toSys hIo
                  let _ ← FreeSys.call (PolyOp.release (.fd ofd)).toSys hIo
                  let _ ← FreeSys.call (PolyOp.release (.fd efd)).toSys hIo
                  match chRes with
                  | .ok cfd => return .ok (cfd, t0)
                  | _ => return .error (asciiBytes "SPAWN_EXE_FAILED: " ++ exeAbs)
                | ri, ro, re =>
                  match ri with | .ok fd => let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo; pure () | _ => pure ()
                  match ro with | .ok fd => let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo; pure () | _ => pure ()
                  match re with | .ok fd => let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo; pure () | _ => pure ()
                  return .error (asciiBytes "OPEN_RUN_IO_FAILED")
              ).bind fun spRes =>
                PosixMachine.doneOr (A := Except Bytes Bytes) <|
                  match spRes with
                  | .error e => .inl (.error e)
                  | .ok (cfd, t0) =>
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
                          let t1 ← clockMsFree
                          let dt := if t1 >= t0 then t1 - t0 else 0
                          let code :=
                            match rRes with
                            | .ok (some cr) =>
                              match cr.status with
                              | .exited c   => c
                              | .signaled s => 128 + s
                            | _ => 1
                          return (finished, code, dt)
                        ).bind fun (finished, code, dt) =>
                          (readFileBytesMachine outPath).bind fun oRead =>
                            (readFileBytesMachine errPath).bind fun eRead =>
                              PosixMachine.ofFree (A := Except Bytes Bytes) do
                                let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none inPath false))).toSys hFs
                                let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none outPath false))).toSys hFs
                                let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none errPath false))).toSys hFs
                                let outBs := (match oRead with | .ok b => b | _ => []).take 4194304
                                let errBs := (match eRead with | .ok b => b | _ => []).take 4194304
                                let hdr :=
                                  if finished then
                                    asciiBytes "EXIT=" ++ natBytes code ++ asciiBytes " ELAPSED_MS=" ++ natBytes dt ++ [10]
                                  else
                                    asciiBytes "TIMEOUT_KILLED after " ++ natBytes dt ++ asciiBytes "ms\n"
                                let body := hdr ++ asciiBytes "STDOUT:\n" ++ outBs ++
                                  (if errBs.isEmpty then [] else asciiBytes "\nSTDERR:\n" ++ errBs)
                                return .ok body

private def prepareRaceBranchesMachine (nodeDir workspace : Bytes) (items : List (Nat × JVal)) :=
  let StepOut := (List (Nat × JVal) × List BranchSpec) ⊕ Except Bytes (List BranchSpec)
  PosixMachine.loop (items, ([] : List BranchSpec)) fun (rem, acc) =>
    PosixMachine.doneOr (A := StepOut) <|
      match rem with
      | [] => .inl (.inr (.ok acc.reverse))
      | (idx, bj) :: rest =>
        let bName := let n := (jGet bj "name" >>= jAsStr).getD []; if n.isEmpty then asciiBytes "b_" ++ natBytes idx else n
        let bRole := let r := (jGet bj "role" >>= jAsStr).getD []; if r.isEmpty then asciiBytes "solve" else r
        let bKind := let k := (jGet bj "kind" >>= jAsStr).getD []; if k.isEmpty then asciiBytes "empty" else k
        let bMode := let m := (jGet bj "mode" >>= jAsStr).getD []; if m.isEmpty then asciiBytes "fresh" else m
        let bNodeRel := (jGet bj "node_rel" >>= jAsStr).getD []
        let bPrompt := (jGet bj "prompt" >>= jAsStr).getD []
        let bWit := (jGet bj "witness" >>= jAsStr).getD []
        let bSpecT := (jGet bj "spec_type" >>= jAsStr).getD []
        let bDepRaws := (jGet bj "deps").map jAsStrList |>.getD []
        if bPrompt.isEmpty then
          .inl (.inr (.error (asciiBytes "BRANCH_MISSING_PROMPT: " ++ bName)))
        else if bKind == asciiBytes "persist" && !isSafeRelPath bNodeRel then
          .inl (.inr (.error (asciiBytes "OWNERSHIP_GATE_DENIED: persist branch requires safe relative node_rel: " ++ bNodeRel)))
        else
          let pFile := joinPath nodeDir (asciiBytes ".node/race_prompt_" ++ natBytes idx ++ asciiBytes ".txt")
          let bDir := if bKind == asciiBytes "persist" then joinPath nodeDir bNodeRel else []
          .inr <|
            (PosixMachine.ofFree (ensureNodeDirsFree nodeDir)).bind fun _ =>
              (PosixMachine.ofFree (if bDir.isEmpty then pure (.ok ()) else ensureNodeDirsFree bDir)).bind fun _ =>
                (PosixMachine.ofFree (resolveDepsFree nodeDir workspace bDepRaws)).bind fun bDeps =>
                  (writeFileBytesMachine pFile bPrompt 0o644).map fun wRes =>
                    match wRes with
                    | .error _ => Sum.inr (.error (asciiBytes "WRITE_RACE_PROMPT_FAILED: " ++ bName))
                    | .ok () =>
                      let spec : BranchSpec := {
                        name       := bName
                        role       := bRole
                        kind       := bKind
                        dir        := bDir
                        mode       := bMode
                        promptFile := pFile
                        witness    := bWit
                        specType   := bSpecT
                        deps       := bDeps
                      }
                      Sum.inl (rest, spec :: acc)

private def indexJList (idx : Nat) : List JVal → List (Nat × JVal)
  | [] => []
  | x :: xs => (idx, x) :: indexJList (idx + 1) xs

/- ## 3. MCP JSON-RPC 2.0 协议定义与工具分发（通用 Ownership/7 类 PolyOp + 全 4 指令 kerneld + 节点编排，共 14 工具） -/

private def toolsListResultJson : Bytes := asciiBytes <|
  "{\"tools\":[" ++
  "{\"name\":\"psi_ownership_run\",\"description\":\"UNIVERSAL Ownership / 7-class PolyOp (acquire|release|observe|mutate|getAttr|setAttr|await) runner. Compiles ANY Lean 4 Ownership / PosixMachine CoreCaps module (inline code or main_file) via resident lojita-kerneld build-exe + verifyExeSeal, and executes the sealed static ELF directly via execve inside LOJITA_NODE_DIR (zero bash, full stdout/stderr, configurable timeout). Covers all 7 POSIX PolyOp classes (fs, stat, chmod, symlink, rename, spawnChild for external CLIs, sockets, ppoll, clock, entropy, Ownership workers/race/abort, local alwaysOn/lazy servers, and in-program kerneld RPCs).\",\"inputSchema\":{\"type\":\"object\",\"properties\":{\"code\":{\"type\":\"string\",\"description\":\"Inline Lean 4 module source (mutually exclusive with main_file)\"},\"main_file\":{\"type\":\"string\",\"description\":\"Path to existing .lean module inside node or workspace (mutually exclusive with code)\"},\"entry\":{\"type\":\"string\",\"description\":\"Entry PosixMachine QName (optional: auto-inferred as <namespace>.app)\"},\"deps_preset\":{\"type\":\"string\",\"description\":\"Dependency preset: ownership (default), orch, or none\"},\"deps\":{\"type\":\"array\",\"items\":{\"type\":\"string\"},\"description\":\"Additional dependency .lean files in topological order\"},\"args\":{\"type\":\"array\",\"items\":{\"type\":\"string\"},\"description\":\"Optional CLI arguments passed to the compiled ELF\"},\"stdin\":{\"type\":\"string\",\"description\":\"Optional stdin text\"},\"cwd_rel\":{\"type\":\"string\",\"description\":\"Optional relative working subdir inside LOJITA_NODE_DIR (default LOJITA_NODE_DIR)\"},\"keep_bin_rel\":{\"type\":\"string\",\"description\":\"Optional relative path under LOJITA_NODE_DIR (e.g. bin/mytool) to persist the sealed ELF for fast psi_run_exe reuse\"},\"timeout_ms\":{\"type\":\"integer\",\"description\":\"Execution timeout in ms (default 60000, max 600000)\"}}}}," ++
  "{\"name\":\"psi_run_exe\",\"description\":\"Directly execute a sealed static ELF located under LOJITA_NODE_DIR or cas:<64-hex-sha256> from TreeCAS (zero bash, optional verifyExeSeal check, full stdout/stderr capture, timeout up to 600000ms).\",\"inputSchema\":{\"type\":\"object\",\"properties\":{\"exe_rel\":{\"type\":\"string\",\"description\":\"Relative path to ELF inside LOJITA_NODE_DIR (e.g. bin/mytool) or cas:<64-hex-sha256>\"},\"args\":{\"type\":\"array\",\"items\":{\"type\":\"string\"},\"description\":\"Optional CLI arguments\"},\"stdin\":{\"type\":\"string\",\"description\":\"Optional stdin text\"},\"cwd_rel\":{\"type\":\"string\",\"description\":\"Optional relative working subdir inside LOJITA_NODE_DIR\"},\"verify_blob\":{\"type\":\"string\",\"description\":\"Optional 64-hex ExeSeal binBlobHash to verify against lojita-kerneld before execution\"},\"verify_entry\":{\"type\":\"string\",\"description\":\"Optional entry QName paired with verify_blob\"},\"timeout_ms\":{\"type\":\"integer\",\"description\":\"Timeout in ms (default 60000, max 600000)\"}},\"required\":[\"exe_rel\"]}}," ++
  "{\"name\":\"psi_read_file\",\"description\":\"Read a file inside LOJITA_NODE_DIR or read-only LOJITA_WORKSPACE (including .lake/packages).\",\"inputSchema\":{\"type\":\"object\",\"properties\":{\"path\":{\"type\":\"string\",\"description\":\"Relative to LOJITA_NODE_DIR or LOJITA_WORKSPACE, or absolute path inside node/workspace\"},\"start_line\":{\"type\":\"integer\",\"description\":\"1-based start line (default 1)\"},\"end_line\":{\"type\":\"integer\",\"description\":\"1-based end line (default up to start+3999, no 400-line clamp)\"}},\"required\":[\"path\"]}}," ++
  "{\"name\":\"psi_list_dir\",\"description\":\"List entries in a directory inside LOJITA_NODE_DIR or LOJITA_WORKSPACE.\",\"inputSchema\":{\"type\":\"object\",\"properties\":{\"path\":{\"type\":\"string\",\"description\":\"Directory path (default LOJITA_NODE_DIR)\"}}}}," ++
  "{\"name\":\"psi_search\",\"description\":\"Search text files recursively by substring inside LOJITA_NODE_DIR or a subdirectory of LOJITA_WORKSPACE (e.g. LojitaCtx, Ownership, LojitaKernel, or .lake/packages/mathlib/Mathlib/...).\",\"inputSchema\":{\"type\":\"object\",\"properties\":{\"query\":{\"type\":\"string\"},\"dir\":{\"type\":\"string\",\"description\":\"Directory to search (default LOJITA_NODE_DIR)\"},\"ext\":{\"type\":\"string\",\"description\":\"Optional filename suffix filter (e.g. .lean, .md, .prog; default searches .lean/.prog/.md/.json/.conf/.c/.h)\"},\"max_hits\":{\"type\":\"integer\",\"description\":\"Max hits (default 100, max 500)\"}},\"required\":[\"query\"]}}," ++
  "{\"name\":\"psi_write_src\",\"description\":\"Write a Lean source file STRICTLY inside LOJITA_NODE_DIR/src/ (exclusive .res ownership gate).\",\"inputSchema\":{\"type\":\"object\",\"properties\":{\"rel_path\":{\"type\":\"string\",\"description\":\"Relative path under src/, e.g. Solution.lean or src/Solution.lean\"},\"content\":{\"type\":\"string\",\"description\":\"Full UTF-8 file contents\"}},\"required\":[\"rel_path\",\"content\"]}}," ++
  "{\"name\":\"psi_verify\",\"description\":\"Verify a Lean 4 module via resident lojita-kerneld checkModule (AF_UNIX) -> ModSeal.\",\"inputSchema\":{\"type\":\"object\",\"properties\":{\"file\":{\"type\":\"string\",\"description\":\"Target .lean file path (e.g. src/Solution.lean)\"},\"deps_preset\":{\"type\":\"string\",\"description\":\"Optional preset: none (default), ownership, or orch\"},\"deps\":{\"type\":\"array\",\"items\":{\"type\":\"string\"},\"description\":\"Dependency .lean file paths in topological order\"}},\"required\":[\"file\"]}}," ++
  "{\"name\":\"psi_verify_refute\",\"description\":\"Verify a Lean 4 refutation theorem (→ False) via resident lojita-kerneld.\",\"inputSchema\":{\"type\":\"object\",\"properties\":{\"file\":{\"type\":\"string\"},\"witness\":{\"type\":\"string\"},\"spec_type\":{\"type\":\"string\"},\"deps_preset\":{\"type\":\"string\",\"description\":\"Optional preset: none (default), ownership, or orch\"},\"deps\":{\"type\":\"array\",\"items\":{\"type\":\"string\"}}},\"required\":[\"file\",\"witness\"]}}," ++
  "{\"name\":\"psi_build_exe\",\"description\":\"Compile and seal a static Linux ELF (PosixMachine CoreCaps S UInt32) via resident lojita-kerneld buildExe + verifyExeSeal, outputting atomically STRICTLY inside LOJITA_NODE_DIR (e.g. bin/app).\",\"inputSchema\":{\"type\":\"object\",\"properties\":{\"file\":{\"type\":\"string\",\"description\":\"Main .lean file path (e.g. src/Main.lean)\"},\"entry\":{\"type\":\"string\",\"description\":\"Fully qualified PosixMachine entry name (e.g. MyMod.app)\"},\"out_rel\":{\"type\":\"string\",\"description\":\"Relative output path inside LOJITA_NODE_DIR (e.g. bin/mytool)\"},\"deps_preset\":{\"type\":\"string\",\"description\":\"Optional preset: none (default), ownership, or orch\"},\"deps\":{\"type\":\"array\",\"items\":{\"type\":\"string\"},\"description\":\"Dependency .lean files in topological order\"}},\"required\":[\"file\",\"entry\",\"out_rel\"]}}," ++
  "{\"name\":\"psi_verify_seal\",\"description\":\"Verify an ExeSeal (bin_blob + entry) directly against resident lojita-kerneld verifyExeSeal.\",\"inputSchema\":{\"type\":\"object\",\"properties\":{\"bin_blob\":{\"type\":\"string\",\"description\":\"64-hex SHA-256 blob hash\"},\"entry\":{\"type\":\"string\",\"description\":\"Fully qualified entry QName\"}},\"required\":[\"bin_blob\",\"entry\"]}}," ++
  "{\"name\":\"psi_eval_fast\",\"description\":\"Run TCB-isolated fast closed-term evaluation via resident lojita-kerneld evalFast (returns engine + evaluated value).\",\"inputSchema\":{\"type\":\"object\",\"properties\":{\"file\":{\"type\":\"string\",\"description\":\"Target .lean file path\"},\"decl_name\":{\"type\":\"string\",\"description\":\"Fully qualified closed declaration name to evaluate\"},\"deps_preset\":{\"type\":\"string\",\"description\":\"Optional preset: none (default), ownership, or orch\"},\"deps\":{\"type\":\"array\",\"items\":{\"type\":\"string\"},\"description\":\"Dependency .lean file paths in topological order\"}},\"required\":[\"file\",\"decl_name\"]}}," ++
  "{\"name\":\"psi_ledger_show\",\"description\":\"Inspect the monotonic verified ModSeal ledger of the current node.\",\"inputSchema\":{\"type\":\"object\",\"properties\":{}}}," ++
  "{\"name\":\"psi_wake\",\"description\":\"Wake or create a persistent fractal child node STRICTLY under LOJITA_NODE_DIR/<node_rel> (supports mode='fresh' or mode='resume', enforced by parent's refutation ledger gate).\",\"inputSchema\":{\"type\":\"object\",\"properties\":{\"node_rel\":{\"type\":\"string\",\"description\":\"Relative child node directory (e.g. nodes/parser)\"},\"task_key\":{\"type\":\"string\",\"description\":\"Ledger key for this subtask\"},\"prompt\":{\"type\":\"string\",\"description\":\"Task prompt for the child node\"},\"mode\":{\"type\":\"string\",\"description\":\"'fresh' or 'resume' (default 'fresh')\"},\"role\":{\"type\":\"string\",\"description\":\"'solve' or 'refute' (default 'solve')\"},\"deps\":{\"type\":\"array\",\"items\":{\"type\":\"string\"}},\"premises\":{\"type\":\"array\",\"items\":{\"type\":\"string\"}},\"witness\":{\"type\":\"string\"},\"spec_type\":{\"type\":\"string\"},\"timeout_ms\":{\"type\":\"integer\"}},\"required\":[\"node_rel\",\"task_key\",\"prompt\"]}}," ++
  "{\"name\":\"psi_race\",\"description\":\"Launch 2-4 concurrent child branches (e.g. forward solve vs backward refute) under LOJITA_NODE_DIR; first verified winner seals into ledger and atomically SIGKILLs losing process groups + cleans temp dirs. Short-circuits immediately (BLOCKED) if task_key or any premise is already refuted.\",\"inputSchema\":{\"type\":\"object\",\"properties\":{\"task_key\":{\"type\":\"string\"},\"branches\":{\"type\":\"array\",\"items\":{\"type\":\"object\",\"properties\":{\"name\":{\"type\":\"string\"},\"role\":{\"type\":\"string\"},\"kind\":{\"type\":\"string\"},\"node_rel\":{\"type\":\"string\"},\"mode\":{\"type\":\"string\"},\"prompt\":{\"type\":\"string\"},\"witness\":{\"type\":\"string\"},\"spec_type\":{\"type\":\"string\"},\"deps\":{\"type\":\"array\",\"items\":{\"type\":\"string\"}}},\"required\":[\"name\",\"prompt\"]}},\"deps\":{\"type\":\"array\",\"items\":{\"type\":\"string\"}},\"premises\":{\"type\":\"array\",\"items\":{\"type\":\"string\"}},\"timeout_ms\":{\"type\":\"integer\"}},\"required\":[\"task_key\",\"branches\"]}}" ++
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

private def buildAndRunOwnershipMachine (nodeDir kernelSock casDir : Bytes) (idRaw : Bytes)
    (depAbs : List Bytes) (mainPath entry keepBinRel workDir : Bytes)
    (cliArgs : List Bytes) (stdinBs : Bytes) (tmMs : Nat) (cleanupSrc : Bool) :=
  (PosixMachine.ofFree stampFree).bind fun stamp =>
    let tmpBin := joinPath nodeDir (asciiBytes ".node/.tmp_own_" ++ stamp ++ asciiBytes ".bin")
    let targetBin := if keepBinRel.isEmpty then tmpBin else joinPath nodeDir keepBinRel
    (PosixMachine.ofFree (mkdirParentsFree (parentDir targetBin))).bind fun mkRes =>
      PosixMachine.doneOr (A := Bytes) <|
        match mkRes with
        | .error e => .inl (mkToolReply idRaw true e)
        | .ok () =>
          .inr <|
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
                    (runNodeExeMachine nodeDir workDir targetBin cliArgs stdinBs tmMs).bind fun rRes =>
                      PosixMachine.ofFree (A := Bytes) do
                        if cleanupSrc then
                          let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none mainPath false))).toSys hFs
                        if keepBinRel.isEmpty then
                          let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none targetBin false))).toSys hFs
                        match rRes with
                        | .error e => return mkToolReply idRaw true (asciiBytes "OWNERSHIP_EXEC_FAILED: " ++ e)
                        | .ok body =>
                          let hdr :=
                            asciiBytes "SEAL=" ++ es.binBlobHash ++
                            asciiBytes " ENTRY=" ++ es.entry ++
                            (if keepBinRel.isEmpty then [] else asciiBytes " BIN=" ++ keepBinRel) ++ [10]
                          return mkToolReply idRaw false (hdr ++ body)

private def handleOwnershipRunMachine (nodeDir workspace kernelSock casDir : Bytes)
    (idRaw : Bytes) (args : JVal) :=
  let codeRaw := (jGet args "code" >>= jAsStr).getD []
  let fileRaw := (jGet args "main_file" >>= jAsStr).getD []
  let entryRaw := (jGet args "entry" >>= jAsStr).getD []
  let presetRaw := (jGet args "deps_preset" >>= jAsStr).getD (asciiBytes "ownership")
  let depRaws := (jGet args "deps").map jAsStrList |>.getD []
  let cliArgs := (jGet args "args").map jAsStrList |>.getD []
  let stdinBs := (jGet args "stdin" >>= jAsStr).getD []
  let cwdRel := (jGet args "cwd_rel" >>= jAsStr).getD []
  let keepBinRel := (jGet args "keep_bin_rel" >>= jAsStr).getD []
  let tmMs := (jGet args "timeout_ms" >>= jAsNat).getD 60000
  PosixMachine.doneOr (A := Bytes) <|
    if codeRaw.isEmpty && fileRaw.isEmpty then
      .inl (mkToolReply idRaw true (asciiBytes "MISSING_ARG: provide either `code` or `main_file`"))
    else if !cwdRel.isEmpty && !isSafeRelPath cwdRel then
      .inl (mkToolReply idRaw true (asciiBytes "OWNERSHIP_GATE_DENIED: cwd_rel must be relative under node dir: " ++ cwdRel))
    else if !keepBinRel.isEmpty && !isSafeRelPath keepBinRel then
      .inl (mkToolReply idRaw true (asciiBytes "OWNERSHIP_GATE_DENIED: keep_bin_rel must be relative under node dir: " ++ keepBinRel))
    else
      let workDir := if cwdRel.isEmpty then nodeDir else joinPath nodeDir cwdRel
      .inr <|
        (PosixMachine.ofFree (ensureNodeDirsFree nodeDir)).bind fun _ =>
          (PosixMachine.ofFree (resolveDepsFree nodeDir workspace depRaws)).bind fun resolvedExtra =>
            let depAbs := applyDepsPreset workspace presetRaw resolvedExtra
            eitherMachine <|
              if !codeRaw.isEmpty then
                .inl <|
                  let effEntry := if entryRaw.isEmpty then inferEntryFromSrc codeRaw else entryRaw
                  PosixMachine.doneOr (A := Bytes) <|
                    if effEntry.isEmpty then
                      .inl (mkToolReply idRaw true (asciiBytes "MISSING_ENTRY: specify `entry` or declare `namespace <Mod>` with `def app`"))
                    else
                      .inr <|
                        (PosixMachine.ofFree stampFree).bind fun stamp =>
                          let tmpSrc := joinPath nodeDir (asciiBytes ".node/.tmp_own_" ++ stamp ++ asciiBytes ".lean")
                          (writeFileBytesMachine tmpSrc codeRaw 0o644).bind fun wRes =>
                            PosixMachine.doneOr (A := Bytes) <|
                              match wRes with
                              | .error _ => .inl (mkToolReply idRaw true (asciiBytes "WRITE_TMP_LEAN_FAILED"))
                              | .ok () =>
                                .inr (buildAndRunOwnershipMachine nodeDir kernelSock casDir idRaw
                                  depAbs tmpSrc effEntry keepBinRel workDir cliArgs stdinBs tmMs true)
              else
                .inr <|
                  (PosixMachine.ofFree (resolveDepCandidateFree nodeDir workspace fileRaw)).bind fun mainAbs =>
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
                          .inr (buildAndRunOwnershipMachine nodeDir kernelSock casDir idRaw
                            depAbs mainAbs effEntry keepBinRel workDir cliArgs stdinBs tmMs false)

private def handleRunExeMachine (nodeDir kernelSock casDir : Bytes) (idRaw : Bytes) (args : JVal) :=
  let exeRel := (jGet args "exe_rel" >>= jAsStr).getD []
  let cliArgs := (jGet args "args").map jAsStrList |>.getD []
  let stdinBs := (jGet args "stdin" >>= jAsStr).getD []
  let cwdRel := (jGet args "cwd_rel" >>= jAsStr).getD []
  let vBlob := (jGet args "verify_blob" >>= jAsStr).getD []
  let vEntry := (jGet args "verify_entry" >>= jAsStr).getD []
  let tmMs := (jGet args "timeout_ms" >>= jAsNat).getD 60000
  let casPre := asciiBytes "cas:"
  PosixMachine.doneOr (A := Bytes) <|
    if exeRel.isEmpty then
      .inl (mkToolReply idRaw true (asciiBytes "MISSING_ARG: exe_rel"))
    else if !cwdRel.isEmpty && !isSafeRelPath cwdRel then
      .inl (mkToolReply idRaw true (asciiBytes "OWNERSHIP_GATE_DENIED: cwd_rel must be relative under node dir: " ++ cwdRel))
    else
      let workDir := if cwdRel.isEmpty then nodeDir else joinPath nodeDir cwdRel
      .inr <|
        (PosixMachine.doneOr (A := Except Bytes Unit) <|
          if vBlob.isEmpty || vEntry.isEmpty then .inl (.ok ())
          else
            .inr <|
              (verifySealMachine kernelSock vBlob vEntry).map fun r =>
                match r with
                | .ok true  => .ok ()
                | .ok false => .error (asciiBytes "EXE_SEAL_INVALID")
                | .error e  => .error (asciiBytes "EXE_SEAL_CHECK_FAILED: " ++ e)
        ).bind fun sealRes =>
          PosixMachine.doneOr (A := Bytes) <|
            match sealRes with
            | .error e => .inl (mkToolReply idRaw true e)
            | .ok () =>
              if hasPrefix casPre exeRel then
                let hash := exeRel.drop 4
                let blobPath := joinPath (joinPath casDir (asciiBytes "blob")) hash
                .inr <|
                  eitherMachine <| .inl <|
                    (PosixMachine.ofFree (ensureNodeDirsFree nodeDir)).bind fun _ =>
                      (PosixMachine.ofFree stampFree).bind fun stamp =>
                        let tmpExe := joinPath nodeDir (asciiBytes ".node/.tmp_cas_" ++ stamp)
                        (copyFileStreamMachine blobPath tmpExe 0o755).bind fun cRes =>
                          PosixMachine.doneOr (A := Bytes) <|
                            match cRes with
                            | .error _ => .inl (mkToolReply idRaw true (asciiBytes "CAS_BLOB_STAGE_FAILED: " ++ hash))
                            | .ok () =>
                              .inr <|
                                (runNodeExeMachine nodeDir workDir tmpExe cliArgs stdinBs tmMs).bind fun rRes =>
                                  PosixMachine.ofFree (A := Bytes) do
                                    let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none tmpExe false))).toSys hFs
                                    match rRes with
                                    | .ok out  => return mkToolReply idRaw false out
                                    | .error e => return mkToolReply idRaw true e
              else if !isSafeRelPath exeRel then
                .inl (mkToolReply idRaw true (asciiBytes "OWNERSHIP_GATE_DENIED: exe_rel must be relative under node dir or cas:<sha256>: " ++ exeRel))
              else
                let exeAbs := joinPath nodeDir exeRel
                .inr <|
                  eitherMachine <| .inr <|
                    (runNodeExeMachine nodeDir workDir exeAbs cliArgs stdinBs tmMs).map fun r =>
                      match r with
                      | .ok out  => mkToolReply idRaw false out
                      | .error e => mkToolReply idRaw true e

private def callToolMachine (nodeDir workspace kernelSock casDir orchBin : Bytes)
    (idRaw toolName : Bytes) (args : JVal) :=
  eitherMachine <|
    -- Group A (Left): ownership_run, run_exe, read_file, list_dir, search, write_src
    if toolName == asciiBytes "psi_ownership_run" then
      .inl <| eitherMachine <| .inl <| eitherMachine <| .inl <|
        handleOwnershipRunMachine nodeDir workspace kernelSock casDir idRaw args
    else if toolName == asciiBytes "psi_run_exe" then
      .inl <| eitherMachine <| .inl <| eitherMachine <| .inr <|
        handleRunExeMachine nodeDir kernelSock casDir idRaw args
    else if toolName == asciiBytes "psi_read_file" then
      .inl <| eitherMachine <| .inr <| eitherMachine <| .inl <| eitherMachine <| .inl <|
        let pRaw := (jGet args "path" >>= jAsStr).getD []
        let sLine := (jGet args "start_line" >>= jAsNat).getD 1
        let eLine := (jGet args "end_line" >>= jAsNat).getD 0
        let cand1 := resolveReadCandidate nodeDir workspace pRaw
        let cand2 := if pRaw.head? == some 47 then pRaw else joinPath workspace pRaw
        PosixMachine.doneOr (A := Bytes) <|
          if pRaw.isEmpty then .inl (mkToolReply idRaw true (asciiBytes "MISSING_ARG: path"))
          else if !isAllowedReadPath nodeDir workspace cand1 && !isAllowedReadPath nodeDir workspace cand2 then
            .inl (mkToolReply idRaw true (asciiBytes "ACCESS_DENIED_OUTSIDE_WORKSPACE: " ++ pRaw))
          else
            .inr <|
              (readFileBytesMachine cand1).bind fun r1 =>
                PosixMachine.doneOr (A := Bytes) <|
                  match r1 with
                  | .ok raw => .inl (mkToolReply idRaw false (formatNumberedLines raw sLine eLine))
                  | .error _ =>
                    if cand2 == cand1 then .inl (mkToolReply idRaw true (asciiBytes "READ_FAILED: " ++ cand1))
                    else
                      .inr <|
                        (readFileBytesMachine cand2).map fun r2 =>
                          match r2 with
                          | .ok raw => mkToolReply idRaw false (formatNumberedLines raw sLine eLine)
                          | .error _ => mkToolReply idRaw true (asciiBytes "READ_FAILED: " ++ pRaw)
    else if toolName == asciiBytes "psi_list_dir" then
      .inl <| eitherMachine <| .inr <| eitherMachine <| .inl <| eitherMachine <| .inr <|
        let pRaw := (jGet args "path" >>= jAsStr).getD []
        let cand1 := resolveReadCandidate nodeDir workspace pRaw
        let cand2 := if pRaw.isEmpty then nodeDir else if pRaw.head? == some 47 then pRaw else joinPath workspace pRaw
        PosixMachine.doneOr (A := Bytes) <|
          if !isAllowedReadPath nodeDir workspace cand1 && !isAllowedReadPath nodeDir workspace cand2 then
            .inl (mkToolReply idRaw true (asciiBytes "ACCESS_DENIED_OUTSIDE_WORKSPACE: " ++ pRaw))
          else
            .inr <|
              (readDirEntriesMachine cand1).bind fun r1 =>
                PosixMachine.doneOr (A := Bytes) <|
                  match r1 with
                  | .ok es =>
                    let lines := es.map fun e => if e.kind == .directory then e.name ++ [47] else e.name
                    .inl (mkToolReply idRaw false (joinLines lines))
                  | .error e1 =>
                    if cand2 == cand1 then .inl (mkToolReply idRaw true e1)
                    else
                      .inr <|
                        (readDirEntriesMachine cand2).map fun r2 =>
                          match r2 with
                          | .error e2 => mkToolReply idRaw true e2
                          | .ok es =>
                            let lines := es.map fun e => if e.kind == .directory then e.name ++ [47] else e.name
                            mkToolReply idRaw false (joinLines lines)
    else if toolName == asciiBytes "psi_search" then
      .inl <| eitherMachine <| .inr <| eitherMachine <| .inr <| eitherMachine <| .inl <|
        let q := (jGet args "query" >>= jAsStr).getD []
        let dRaw := (jGet args "dir" >>= jAsStr).getD []
        let ext := (jGet args "ext" >>= jAsStr).getD []
        let maxH := (jGet args "max_hits" >>= jAsNat).getD 100
        let cand1 := resolveReadCandidate nodeDir workspace dRaw
        let cand2 := if dRaw.isEmpty then nodeDir else if dRaw.head? == some 47 then dRaw else joinPath workspace dRaw
        PosixMachine.doneOr (A := Bytes) <|
          if q.isEmpty then .inl (mkToolReply idRaw true (asciiBytes "MISSING_ARG: query"))
          else if !isAllowedReadPath nodeDir workspace cand1 && !isAllowedReadPath nodeDir workspace cand2 then
            .inl (mkToolReply idRaw true (asciiBytes "ACCESS_DENIED_OUTSIDE_WORKSPACE: " ++ dRaw))
          else
            .inr <|
              (PosixMachine.ofFree (A := Bytes) do
                let dFlags : OpenFlags := { access := .readOnly, directory := true, cloexec := true }
                let r : Ret Fd ← FreeSys.call (PolyOp.acquire (.openFile none cand1 dFlags 0)).toSys hFs
                match r with
                | .ok fd =>
                  let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
                  return cand1
                | _ => return cand2
              ).bind fun target =>
                (searchTreeMachine target q ext maxH).map fun out =>
                  mkToolReply idRaw false out
    else if toolName == asciiBytes "psi_write_src" then
      .inl <| eitherMachine <| .inr <| eitherMachine <| .inr <| eitherMachine <| .inr <|
        let relRaw := (jGet args "rel_path" >>= jAsStr).getD []
        let content := (jGet args "content" >>= jAsStr).getD []
        let rel := stripSrcPrefix relRaw
        PosixMachine.doneOr (A := Bytes) <|
          if rel.isEmpty || rel.head? == some 47 || hasDotDot rel then
            .inl (mkToolReply idRaw true (asciiBytes "OWNERSHIP_GATE_DENIED: rel_path must be strictly under src/ (no leading / or ..): " ++ relRaw))
          else
            let fullPath := joinPath (joinPath nodeDir (asciiBytes "src")) rel
            .inr <|
              (PosixMachine.ofFree (mkdirParentsFree (parentDir fullPath))).bind fun mRes =>
                PosixMachine.doneOr (A := Bytes) <|
                  match mRes with
                  | .error e => .inl (mkToolReply idRaw true e)
                  | .ok () =>
                    .inr <|
                      (writeFileBytesMachine fullPath content 0o644).map fun wRes =>
                        match wRes with
                        | .ok () =>
                          mkToolReply idRaw false (asciiBytes "WROTE " ++ fullPath ++ asciiBytes " (" ++ natBytes content.length ++ asciiBytes " bytes)")
                        | .error _ =>
                          mkToolReply idRaw true (asciiBytes "WRITE_FAILED: " ++ fullPath)
    -- Group B (Right): verify, verify_refute, build_exe, verify_seal, eval_fast, ledger_show, wake, race, unknown
    else if toolName == asciiBytes "psi_verify" then
      .inr <| eitherMachine <| .inl <| eitherMachine <| .inl <| eitherMachine <| .inl <|
        let fRaw := (jGet args "file" >>= jAsStr).getD []
        let preset := (jGet args "deps_preset" >>= jAsStr).getD (asciiBytes "none")
        let depRaws := (jGet args "deps").map jAsStrList |>.getD []
        PosixMachine.doneOr (A := Bytes) <|
          if fRaw.isEmpty then .inl (mkToolReply idRaw true (asciiBytes "MISSING_ARG: file"))
          else
            .inr <|
              (PosixMachine.ofFree (resolveDepCandidateFree nodeDir workspace fRaw)).bind fun fAbs =>
                (PosixMachine.ofFree (resolveDepsFree nodeDir workspace depRaws)).bind fun extraDeps =>
                  let depAbs := applyDepsPreset workspace preset extraDeps
                  (verifyModuleMachine kernelSock depAbs fAbs).map fun r =>
                    match r with
                    | .ok ms =>
                      mkToolReply idRaw false
                        (asciiBytes "OK mod=" ++ ms.modName ++ asciiBytes " snap=" ++ ms.snapHash)
                    | .error e =>
                      mkToolReply idRaw false (asciiBytes "REJECTED: " ++ e)
    else if toolName == asciiBytes "psi_verify_refute" then
      .inr <| eitherMachine <| .inl <| eitherMachine <| .inl <| eitherMachine <| .inr <|
        let fRaw := (jGet args "file" >>= jAsStr).getD []
        let wit := (jGet args "witness" >>= jAsStr).getD []
        let specT := (jGet args "spec_type" >>= jAsStr).getD []
        let preset := (jGet args "deps_preset" >>= jAsStr).getD (asciiBytes "none")
        let depRaws := (jGet args "deps").map jAsStrList |>.getD []
        PosixMachine.doneOr (A := Bytes) <|
          if fRaw.isEmpty || wit.isEmpty then
            .inl (mkToolReply idRaw true (asciiBytes "MISSING_ARG: file and witness required"))
          else
            .inr <|
              (PosixMachine.ofFree (resolveDepCandidateFree nodeDir workspace fRaw)).bind fun fAbs =>
                (PosixMachine.ofFree (resolveDepsFree nodeDir workspace depRaws)).bind fun extraDeps =>
                  let depAbs := applyDepsPreset workspace preset extraDeps
                  (verifyRefuteMachine kernelSock depAbs fAbs wit specT).map fun r =>
                    match r with
                    | .ok ms =>
                      mkToolReply idRaw false
                        (asciiBytes "OK_REFUTE mod=" ++ ms.modName ++ asciiBytes " snap=" ++ ms.snapHash)
                    | .error e =>
                      mkToolReply idRaw false (asciiBytes "REJECTED: " ++ e)
    else if toolName == asciiBytes "psi_build_exe" then
      .inr <| eitherMachine <| .inl <| eitherMachine <| .inr <| eitherMachine <| .inl <|
        let fRaw := (jGet args "file" >>= jAsStr).getD []
        let entry := (jGet args "entry" >>= jAsStr).getD []
        let outRel := (jGet args "out_rel" >>= jAsStr).getD []
        let preset := (jGet args "deps_preset" >>= jAsStr).getD (asciiBytes "none")
        let depRaws := (jGet args "deps").map jAsStrList |>.getD []
        PosixMachine.doneOr (A := Bytes) <|
          if fRaw.isEmpty || entry.isEmpty then
            .inl (mkToolReply idRaw true (asciiBytes "MISSING_ARG: file and entry required"))
          else if !isSafeRelPath outRel then
            .inl (mkToolReply idRaw true (asciiBytes "OWNERSHIP_GATE_DENIED: out_rel must be relative under node dir: " ++ outRel))
          else
            let outAbs := joinPath nodeDir outRel
            .inr <|
              (PosixMachine.ofFree (mkdirParentsFree (parentDir outAbs))).bind fun mRes =>
                PosixMachine.doneOr (A := Bytes) <|
                  match mRes with
                  | .error e => .inl (mkToolReply idRaw true e)
                  | .ok () =>
                    .inr <|
                      (PosixMachine.ofFree (resolveDepCandidateFree nodeDir workspace fRaw)).bind fun fAbs =>
                        (PosixMachine.ofFree (resolveDepsFree nodeDir workspace depRaws)).bind fun extraDeps =>
                          let depAbs := applyDepsPreset workspace preset extraDeps
                          (buildExeAtomicMachine kernelSock casDir depAbs fAbs entry outAbs).map fun r =>
                            match r with
                            | .ok es =>
                              mkToolReply idRaw false
                                (asciiBytes "OK_EXE entry=" ++ es.entry ++
                                 asciiBytes " binBlob=" ++ es.binBlobHash ++
                                 asciiBytes " out=" ++ outRel)
                            | .error e =>
                              mkToolReply idRaw false (asciiBytes "BUILD_EXE_REJECTED: " ++ e)
    else if toolName == asciiBytes "psi_verify_seal" then
      .inr <| eitherMachine <| .inl <| eitherMachine <| .inr <| eitherMachine <| .inr <|
        let blob := (jGet args "bin_blob" >>= jAsStr).getD []
        let entry := (jGet args "entry" >>= jAsStr).getD []
        PosixMachine.doneOr (A := Bytes) <|
          if blob.isEmpty || entry.isEmpty then
            .inl (mkToolReply idRaw true (asciiBytes "MISSING_ARG: bin_blob and entry required"))
          else
            .inr <|
              (verifySealMachine kernelSock blob entry).map fun r =>
                match r with
                | .ok true  => mkToolReply idRaw false (asciiBytes "VALID=true")
                | .ok false => mkToolReply idRaw false (asciiBytes "VALID=false")
                | .error e  => mkToolReply idRaw true (asciiBytes "VERIFY_SEAL_FAILED: " ++ e)
    else if toolName == asciiBytes "psi_eval_fast" then
      .inr <| eitherMachine <| .inr <| eitherMachine <| .inl <| eitherMachine <| .inl <|
        let fRaw := (jGet args "file" >>= jAsStr).getD []
        let decl := (jGet args "decl_name" >>= jAsStr).getD []
        let preset := (jGet args "deps_preset" >>= jAsStr).getD (asciiBytes "none")
        let depRaws := (jGet args "deps").map jAsStrList |>.getD []
        PosixMachine.doneOr (A := Bytes) <|
          if fRaw.isEmpty || decl.isEmpty then
            .inl (mkToolReply idRaw true (asciiBytes "MISSING_ARG: file and decl_name required"))
          else
            .inr <|
              (PosixMachine.ofFree (resolveDepCandidateFree nodeDir workspace fRaw)).bind fun fAbs =>
                (PosixMachine.ofFree (resolveDepsFree nodeDir workspace depRaws)).bind fun extraDeps =>
                  let depAbs := applyDepsPreset workspace preset extraDeps
                  (evalFastMachine kernelSock depAbs fAbs decl).map fun r =>
                    match r with
                    | .ok fe =>
                      mkToolReply idRaw false
                        (asciiBytes "OK_EVAL engine=" ++ fe.engine ++ asciiBytes " value=" ++ fe.value)
                    | .error e =>
                      mkToolReply idRaw false (asciiBytes "EVAL_FAST_REJECTED: " ++ e)
    else if toolName == asciiBytes "psi_ledger_show" then
      .inr <| eitherMachine <| .inr <| eitherMachine <| .inl <| eitherMachine <| .inr <|
        (loadNodeStateMachine nodeDir).map fun st =>
          let body := formatLedger st.ledger ++
                      asciiBytes "SESSION\t" ++ st.backend ++ [9] ++ st.sessionRef ++ [10]
          mkToolReply idRaw false body
    else if toolName == asciiBytes "psi_wake" then
      .inr <| eitherMachine <| .inr <| eitherMachine <| .inr <| eitherMachine <| .inl <|
        let nodeRel := (jGet args "node_rel" >>= jAsStr).getD []
        let taskKey := (jGet args "task_key" >>= jAsStr).getD []
        let promptBs := (jGet args "prompt" >>= jAsStr).getD []
        let modeBs := let m := (jGet args "mode" >>= jAsStr).getD []; if m.isEmpty then asciiBytes "fresh" else m
        let roleBs := let r := (jGet args "role" >>= jAsStr).getD []; if r.isEmpty then asciiBytes "solve" else r
        let depRaws := (jGet args "deps").map jAsStrList |>.getD []
        let premises := (jGet args "premises").map jAsStrList |>.getD []
        let witBs := (jGet args "witness" >>= jAsStr).getD []
        let specT := (jGet args "spec_type" >>= jAsStr).getD []
        let tmOpt := jGet args "timeout_ms" >>= jAsNat
        PosixMachine.doneOr (A := Bytes) <|
          if !isSafeRelPath nodeRel then
            .inl (mkToolReply idRaw true (asciiBytes "OWNERSHIP_GATE_DENIED: node_rel must be safe relative child dir: " ++ nodeRel))
          else if taskKey.isEmpty || promptBs.isEmpty then
            .inl (mkToolReply idRaw true (asciiBytes "MISSING_ARG: task_key and prompt required"))
          else
            let childAbs := joinPath nodeDir nodeRel
            let pFile := joinPath childAbs (asciiBytes ".node/wake_prompt.txt")
            .inr <|
              (PosixMachine.ofFree (mkdirParentsFree childAbs)).bind fun _ =>
                (PosixMachine.ofFree (ensureNodeDirsFree childAbs)).bind fun _ =>
                  (writeFileBytesMachine pFile promptBs 0o644).bind fun wRes =>
                  PosixMachine.doneOr (A := Bytes) <|
                    match wRes with
                    | .error _ => .inl (mkToolReply idRaw true (asciiBytes "WRITE_WAKE_PROMPT_FAILED"))
                    | .ok () =>
                      .inr <|
                        (loadEffectiveConfigMachine workspace nodeDir).bind fun cfg0 =>
                          let cfg := { cfg0 with kernelSock := kernelSock, casDir := casDir }
                          (PosixMachine.ofFree (resolveDepsFree nodeDir workspace depRaws)).bind fun depAbs =>
                            let br : BranchSpec := {
                              name       := nodeRel
                              role       := roleBs
                              kind       := asciiBytes "persist"
                              dir        := childAbs
                              mode       := modeBs
                              promptFile := pFile
                              witness    := witBs
                              specType   := specT
                            }
                            (raceBranchesMachine workspace orchBin nodeDir cfg taskKey premises depAbs tmOpt [br]).map fun out =>
                              mkToolReply idRaw false (formatRaceOut out)
    else if toolName == asciiBytes "psi_race" then
      .inr <| eitherMachine <| .inr <| eitherMachine <| .inr <| eitherMachine <| .inr <| eitherMachine <| .inl <|
        let taskKey := (jGet args "task_key" >>= jAsStr).getD []
        let brList := match jGet args "branches" with | some (.arr xs) => xs | _ => []
        let depRaws := (jGet args "deps").map jAsStrList |>.getD []
        let premises := (jGet args "premises").map jAsStrList |>.getD []
        let tmOpt := jGet args "timeout_ms" >>= jAsNat
        PosixMachine.doneOr (A := Bytes) <|
          if taskKey.isEmpty || brList.isEmpty then
            .inl (mkToolReply idRaw true (asciiBytes "MISSING_ARG: task_key and non-empty branches required"))
          else
            .inr <|
              (prepareRaceBranchesMachine nodeDir workspace (indexJList 0 brList)).bind fun bRes =>
                PosixMachine.doneOr (A := Bytes) <|
                  match bRes with
                  | .error e => .inl (mkToolReply idRaw true e)
                  | .ok branches =>
                    .inr <|
                      (loadEffectiveConfigMachine workspace nodeDir).bind fun cfg0 =>
                        let cfg := { cfg0 with kernelSock := kernelSock, casDir := casDir }
                        (PosixMachine.ofFree (resolveDepsFree nodeDir workspace depRaws)).bind fun depAbs =>
                          (raceBranchesMachine workspace orchBin nodeDir cfg taskKey premises depAbs tmOpt branches).map fun out =>
                            mkToolReply idRaw false (formatRaceOut out)
    else
      .inr <| eitherMachine <| .inr <| eitherMachine <| .inr <| eitherMachine <| .inr <| eitherMachine <| .inr <|
        PosixMachine.ofFree (A := Bytes) (pure (mkToolReply idRaw true (asciiBytes "UNKNOWN_TOOL: " ++ toolName)))

private def handleRpcLineMachine (nodeDir workspace kernelSock casDir orchBin line : Bytes) :=
  let t := trim line
  PosixMachine.doneOr (A := Bytes) <|
    if t.isEmpty then .inl []
    else
      match parseJson t with
      | none => .inl (mkErrorReply (asciiBytes "null") (-32700) (asciiBytes "Parse error"))
      | some j =>
        match jGet j "id" with
        | none => .inl [] -- JSON-RPC notification: no reply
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
              asciiBytes ",\"capabilities\":{\"tools\":{}},\"serverInfo\":{\"name\":\"lojita-psi\",\"version\":\"0.3.0\"}}"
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
            .inr (callToolMachine nodeDir workspace kernelSock casDir orchBin idRaw toolName toolArgs)
          else
            .inl (mkErrorReply idRaw (-32601) (asciiBytes "Method not found: " ++ method))

private def drainLinesMachine (nodeDir workspace kernelSock casDir orchBin : Bytes) (buf : Bytes) :=
  PosixMachine.loop buf fun cur =>
    PosixMachine.doneOr (A := Bytes ⊕ Bytes) <|
      match splitFirst 10 cur with
      | none => .inl (.inr cur)
      | some (line, rest) =>
        .inr <|
          (handleRpcLineMachine nodeDir workspace kernelSock casDir orchBin line).bind fun reply =>
            PosixMachine.doneOr (A := Bytes ⊕ Bytes) <|
              if reply.isEmpty then .inl (.inl rest)
              else .inr ((writeStdoutMachine reply).map fun () => .inl rest)

def app :=
  (PosixMachine.ofFree (A := Bytes × Bytes × Bytes × Bytes × Bytes) do
    let cwdRes : Ret Bytes ← FreeSys.call (PolyOp.getAttr .cwd).toSys hFs
    let cwd : Bytes := match cwdRes with | .ok p => p | _ => asciiBytes "."
    let envRes : Ret (List (Bytes × Bytes)) ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
    let env : List (Bytes × Bytes) := match envRes with | .ok xs => xs | _ => []
    let nodeDir := let d := envGet env "LOJITA_NODE_DIR"; if d.isEmpty then cwd else d
    let ws := let w := envGet env "LOJITA_WORKSPACE"; if w.isEmpty then cwd else w
    let sock := let s := envGet env "LOJITA_KERNEL_SOCK"; if s.isEmpty then joinPath ws (asciiBytes ".lojita/kerneld.sock") else s
    let cas := let c := envGet env "LOJITA_CAS_DIR"; if c.isEmpty then joinPath ws (asciiBytes ".lojita/cas") else c
    let orch := let o := envGet env "LOJITA_ORCH_BIN"; if o.isEmpty then joinPath ws (asciiBytes ".lojita/lojita-orch") else o
    return (nodeDir, ws, sock, cas, orch)
  ).bind fun (nodeDir, ws, sock, cas, orch) =>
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
              .inr ((drainLinesMachine nodeDir ws sock cas orch nextBuf).map fun rem => .inl rem)
          | _ => .inl (.inr (0 : UInt32))

end LojitaOrch.PsiMcpMain

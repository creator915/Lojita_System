import LojitaCtx.Io.Buf
import LojitaCtx.Oracle.PosixFunctor
import Ownership.PosixFunctor
import LojitaOrch.Spec
import LojitaOrch.PosixFunctor

namespace LojitaOrch.AgyHookMain
open LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle
open Ownership.PosixFunctor LojitaOrch.Spec LojitaOrch.PosixFunctor

/-
# 纯 Lean 4 冻结 IO Antigravity (`agy`) PreToolUse 门禁静态 ELF（`LojitaOrch.AgyHookMain`）

100% 脱离 shell/bash：零 Python、零 Bash、零 `IO.*`、零 `sorry`/`partial`/`fuel`。
由本工作区常驻 `lojita-kerneld build-exe` 静态编译并签发 `ExeSeal`。
作为 `agy` 的 `PreToolUse` (`matcher: "run_command"`) 生命周期钩子：
- 严禁任何 bash/shell 脚本与命令行（`bash`/`sh`/`python`/`lake`/`lean`/`cc`/管道/重定向/子 shell 等）；
- 仅放行不含任何 shell 元字符的直接 Lojita 静态 ELF 调用（`lojita-prog-runner`、`lojita-orch`、`lojita-bench-runner`、`lojita-kernel-cli`）；
- 其余一律返回 `{"decision":"deny",...}`，引导 Agent 使用 `lojita_server` MCP 工具或 `.prog` 脚本。
-/

/- ## 1. 极简总函数 JSON 解析器与序列化器（零 `partial`、零 `fuel`） -/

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

/- ## 2. 严格命令白名单判定（零 bash/shell、零 lake/lean 直接调用） -/

private def isShellMeta (b : UInt8) : Bool :=
  b == 59  || -- ';'
  b == 124 || -- '|'
  b == 38  || -- '&'
  b == 62  || -- '>'
  b == 60  || -- '<'
  b == 96  || -- '`'
  b == 36  || -- '$'
  b == 40  || -- '('
  b == 41  || -- ')'
  b == 10  || -- '\n'
  b == 13  || -- '\r'
  b == 42  || -- '*'
  b == 63  || -- '?'
  b == 123 || -- '{'
  b == 125 || -- '}'
  b == 126    -- '~'

private def tokenizeCmd (line : Bytes) : List Bytes :=
  let rec go (rem cur : Bytes) (inDQ inSQ hasTok : Bool) (acc : List Bytes) : List Bytes :=
    match rem with
    | [] => (if hasTok then cur.reverse :: acc else acc).reverse
    | 34 :: rest =>
      if !inSQ then go rest cur (!inDQ) inSQ true acc
      else go rest (34 :: cur) inDQ inSQ true acc
    | 39 :: rest =>
      if !inDQ then go rest cur inDQ (!inSQ) true acc
      else go rest (39 :: cur) inDQ inSQ true acc
    | b :: rest =>
      if !inDQ && !inSQ && (b == 32 || b == 9) then
        if hasTok then go rest [] false false false (cur.reverse :: acc)
        else go rest [] false false false acc
      else
        go rest (b :: cur) inDQ inSQ true acc
  go line [] false false false []

private def baseName (p : Bytes) : Bytes :=
  match (splitByte 47 p).reverse with
  | last :: _ => last
  | []        => p

private def endsWith (suf xs : Bytes) : Bool :=
  hasPrefix suf.reverse xs.reverse

private def hasDotDot (p : Bytes) : Bool :=
  (splitByte 47 p).any (fun seg => seg == [46, 46])

private def isInLojitaDir (p : Bytes) : Bool :=
  !hasDotDot p &&
  (hasPrefix (asciiBytes ".lojita/") p ||
   hasPrefix (asciiBytes "./.lojita/") p ||
   (splitByte 47 p).contains (asciiBytes ".lojita"))

private def hasNonExeExt (bn : Bytes) : Bool :=
  endsWith (asciiBytes ".sh") bn ||
  endsWith (asciiBytes ".py") bn ||
  endsWith (asciiBytes ".prog") bn ||
  endsWith (asciiBytes ".conf") bn ||
  endsWith (asciiBytes ".log") bn ||
  endsWith (asciiBytes ".txt") bn ||
  endsWith (asciiBytes ".lean") bn ||
  endsWith (asciiBytes ".json") bn

private def isAllowedLojitaBin (prog bn : Bytes) : Bool :=
  !hasNonExeExt bn && (
    bn == asciiBytes "lojita-prog-runner" ||
    bn == asciiBytes "lojita-orch" ||
    bn == asciiBytes "lojita-bench-runner" ||
    bn == asciiBytes "lojita-kernel-cli" ||
    isInLojitaDir prog
  )

private def denyReason (detail : Bytes) : Bytes :=
  asciiBytes "Blocked by agy Lojita policy (no bash/shell; Ownership Prog/Server + lojita-kerneld only): " ++ detail ++
  asciiBytes ". All IO must go through Ownership + lojita-kerneld: use MCP `lojita_server` tools (`ownership_run`, `exe_run`, `prog_run`, `prog_exec`, `kerneld_verify`, `kerneld_build_exe`, `kerneld_verify_seal`, `orch_run`, `fs_list_dir`, `fs_search`) or invoke a .lojita/ sealed ELF directly without shell operators."

private def evaluateCommand (cmdRaw : Bytes) : Option Bytes :=
  let t := trim cmdRaw
  if t.isEmpty then
    some (denyReason (asciiBytes "empty command"))
  else if t.any isShellMeta then
    some (denyReason (asciiBytes "shell metacharacters/chaining/pipes/subshells are forbidden"))
  else
    match tokenizeCmd t with
    | [] => some (denyReason (asciiBytes "empty command"))
    | prog :: args =>
      let bn := baseName prog
      if !isAllowedLojitaBin prog bn then
        some (denyReason (asciiBytes "disallowed executable `" ++ prog ++ asciiBytes "`"))
      else if args.any (fun a => endsWith (asciiBytes ".sh") a) then
        some (denyReason (asciiBytes ".sh scripts are forbidden; use Ownership Lean 4 or .prog scripts"))
      else
        none

private def mkAllowJson : Bytes :=
  asciiBytes "{\"decision\":\"allow\"}\n"

private def mkDenyJson (reason : Bytes) : Bytes :=
  asciiBytes "{\"decision\":\"deny\",\"reason\":" ++ jsonStr reason ++ asciiBytes "}\n"

private def decidePayload (raw : Bytes) : Bytes :=
  match parseJson raw with
  | none =>
    mkDenyJson (denyReason (asciiBytes "failed to parse PreToolUse JSON payload"))
  | some j =>
    match jGet j "toolCall" with
    | none => mkAllowJson
    | some tc =>
      let tName := (jGet tc "name" >>= jAsStr).getD []
      if !tName.isEmpty && tName != asciiBytes "run_command" then
        mkAllowJson
      else
        let args := (jGet tc "args").getD .null
        let cmdOpt :=
          match jGet args "CommandLine" >>= jAsStr with
          | some s => some s
          | none   =>
            match jGet args "commandLine" >>= jAsStr with
            | some s => some s
            | none   => jGet args "command" >>= jAsStr
        match cmdOpt with
        | none =>
          mkDenyJson (denyReason (asciiBytes "missing CommandLine in run_command args"))
        | some cmd =>
          match evaluateCommand cmd with
          | none        => mkAllowJson
          | some reason => mkDenyJson reason

def app :=
  (readAll hIo { fd := 0 }).bind fun (rRes, _) =>
    let out :=
      match rRes with
      | .ok raw => decidePayload raw
      | _       => mkDenyJson (denyReason (asciiBytes "stdin read failed"))
    (writeStdoutMachine out).map fun () => (0 : UInt32)

end LojitaOrch.AgyHookMain

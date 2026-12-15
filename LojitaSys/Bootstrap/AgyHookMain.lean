import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Oracle.PosixFunctor
import LojitaSys.Chassis.JsonRpc

namespace LojitaSys.Bootstrap.AgyHookMain
open LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle LojitaSys.Chassis.JsonRpc

private def hIo : .fdIoCap   ∈ CoreCaps := .head _
private def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)

private def utf8 (s : String) : Bytes :=
  s.toUTF8.data.toList

private def splitByte (sep : UInt8) (bs : Bytes) : List Bytes :=
  let rec go (rem cur : Bytes) (acc : List Bytes) : List Bytes :=
    match rem with
    | [] => (cur.reverse :: acc).reverse
    | b :: rest =>
      if b == sep then go rest [] (cur.reverse :: acc)
      else go rest (b :: cur) acc
  go bs [] []

private def endsWith (suf xs : Bytes) : Bool :=
  hasPrefixBytes suf.reverse xs.reverse

private def containsSubstr (needle : Bytes) : Bytes → Bool
  | [] => needle.isEmpty
  | xs@(_ :: tl) => if hasPrefixBytes needle xs then true else containsSubstr needle tl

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

private def hasDotDot (p : Bytes) : Bool :=
  (splitByte 47 p).any (fun seg => seg == [46, 46])

private def isInLojitaDir (p : Bytes) : Bool :=
  !hasDotDot p &&
  (hasPrefixBytes (utf8 ".lojita/") p ||
   hasPrefixBytes (utf8 "./.lojita/") p ||
   (splitByte 47 p).contains (utf8 ".lojita"))

private def hasNonExeExt (bn : Bytes) : Bool :=
  endsWith (utf8 ".sh") bn ||
  endsWith (utf8 ".py") bn ||
  endsWith (utf8 ".prog") bn ||
  endsWith (utf8 ".conf") bn ||
  endsWith (utf8 ".log") bn ||
  endsWith (utf8 ".txt") bn ||
  endsWith (utf8 ".lean") bn ||
  endsWith (utf8 ".json") bn

private def isAllowedLojitaBin (prog bn : Bytes) : Bool :=
  !hasNonExeExt bn && (
    bn == utf8 "lojita-prog-runner" ||
    bn == utf8 "lojita-assembler" ||
    bn == utf8 "lojita-sys-orch" ||
    bn == utf8 "lojita-sys-bench" ||
    bn == utf8 "lojita-orch" ||
    bn == utf8 "lojita-bench-runner" ||
    bn == utf8 "lojita-kernel-cli" ||
    bn == utf8 "build-assembler" ||
    isInLojitaDir prog
  )

private def isLojitaWorkspacePath (p : Bytes) : Bool :=
  containsSubstr (utf8 "lojita-slim-exp") p ||
  containsSubstr (utf8 "CodeTransport-730010e3") p ||
  containsSubstr (utf8 "lojita") p

private def jStr (j : JVal) : Option Bytes :=
  match j with | .str s => some (utf8 s) | _ => none

private def isLojitaSession (j : JVal) : Bool :=
  let cwdHit := match jGet j "cwd" >>= jStr with
    | some c => isLojitaWorkspacePath c
    | none   => false
  let wsHit := match jGet j "workspacePaths" with
    | some (.arr xs) => xs.any fun item =>
        match jStr item with
        | some p => isLojitaWorkspacePath p
        | none   => false
    | _ => false
  let hasAnyPath := (jGet j "cwd").isSome || (jGet j "workspacePaths").isSome
  -- If hook payload specifies paths outside Lojita workspaces, stay out of the way;
  -- if paths match Lojita (or no paths were supplied), enforce the zero-shell gate.
  if hasAnyPath then (cwdHit || wsHit) else true

private def denyReason (detail : Bytes) : Bytes :=
  utf8 "Blocked by LojitaSys zero-shell policy (Ownership + lojita-kerneld only): " ++ detail ++
  utf8 ". Use MCP `lojita_sys` tools (`agy_list_dir`, `agy_search_text`, `agy_git`, `agy_verify_mod`, `agy_verify_refute`, `agy_eval_closed`, `agy_build_exe`, `agy_assemble`, `lojita_workbench_run`, `agy_ownership_run`, `agy_exe_run`, `agy_prog_run`, `agy_prog_exec`, `lojita_node_*`) or invoke a sealed `.lojita/` static ELF directly without shell operators."

private def evaluateCommand (cmdRaw : Bytes) : Option Bytes :=
  let t := trimBytes cmdRaw
  if t.isEmpty then
    some (denyReason (utf8 "empty command"))
  else if t.any isShellMeta then
    some (denyReason (utf8 "shell metacharacters/chaining/pipes/subshells are forbidden"))
  else
    match tokenizeCmd t with
    | [] => some (denyReason (utf8 "empty command"))
    | prog :: args =>
      let bn := baseName prog
      if !isAllowedLojitaBin prog bn then
        some (denyReason (utf8 "disallowed executable `" ++ prog ++ utf8 "`"))
      else if args.any (fun a => endsWith (utf8 ".sh") a) then
        some (denyReason (utf8 ".sh scripts are forbidden; use Lean 4 Ownership or .prog scripts"))
      else
        none

private def mkAllowJson : Bytes :=
  utf8 "{\"decision\":\"allow\"}\n"

private def mkDenyJson (reason : Bytes) : Bytes :=
  utf8 "{\"decision\":\"deny\",\"reason\":" ++ jsonStr reason ++ utf8 "}\n"

private def decidePayloadBA (raw : ByteArray) : ByteArray :=
  match parseJsonBA raw with
  | none =>
    (mkDenyJson (denyReason (utf8 "failed to parse PreToolUse JSON payload"))).toByteArray
  | some j =>
    let res : Bytes :=
      if !isLojitaSession j then
        mkAllowJson
      else
        match jGet j "toolCall" with
        | none => mkAllowJson
        | some tc =>
          let tName := (jGet tc "name" >>= jStr).getD []
          if !tName.isEmpty && tName != utf8 "run_command" then
            mkAllowJson
          else
            let args := (jGet tc "args").getD .null
            let cmdOpt :=
              match jGet args "CommandLine" >>= jStr with
              | some s => some s
              | none   =>
                match jGet args "commandLine" >>= jStr with
                | some s => some s
                | none   => jGet args "command" >>= jStr
            match cmdOpt with
            | none =>
              mkDenyJson (denyReason (utf8 "missing CommandLine in run_command args"))
            | some cmd =>
              match evaluateCommand cmd with
              | none        => mkAllowJson
              | some reason => mkDenyJson reason
    res.toByteArray

def app :=
  (readAllFdMachineBA hIo 0).bind fun raw? =>
    let out : ByteArray :=
      match raw? with
      | some raw => decidePayloadBA raw
      | none     => (mkDenyJson (denyReason (utf8 "stdin read failed"))).toByteArray
    (writeByteArrayMachine hIo 1 out).map fun _ => (0 : UInt32)

end LojitaSys.Bootstrap.AgyHookMain

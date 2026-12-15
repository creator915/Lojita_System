import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import LojitaCtx.Oracle.Spec
import LojitaCtx.Oracle.PosixFunctor
import LojitaSys.Component.Spec
import LojitaSys.Chassis.JsonRpc
import LojitaSys.Chassis.McpLoop
import LojitaSys.Chassis.OrchEngine
import LojitaSys.Catalog.WorldRunnerTools

namespace LojitaSys.Admin.Lean4dMetaMcpMain
open LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Io.FsLib LojitaCtx.Oracle
open LojitaSys.Component.Spec LojitaSys.Chassis.JsonRpc LojitaSys.Chassis.McpLoop
open LojitaSys.Chassis.OrchEngine LojitaSys.Catalog.WorldRunnerTools

/-
# Temporary Outer Meta-Layer MCP Server for `lojita-lean4d` (`LojitaSys.Admin.Lean4dMetaMcpMain`)

Strictly OUTSIDE `lojita-lean4d` (zero coupling inside `LojitaDaemonNext/*`).
Exposes ONLY irreducible meta-layer POSIX + `LojitaCtx.Oracle` + `WorldRunner` primitives
(zero invented bespoke domain wrapper tools):
1. `posix_read_file`    — direct POSIX `FsLib.readFileAll` (optional line range)
2. `posix_write_file`   — direct POSIX `FsLib.writeFileTrunc` (+ `mkdir` parents)
3. `posix_list_dir`     — direct POSIX `FsLib.readDir`
4. `lojita_lean4d_call` — direct `LojitaCtx.Oracle.PosixFunctor.runOverUnixOracle` (4 `Lean4dOp`s)
5. `lojita_world_run`   — direct `WorldRunnerTools.worldRunTool` (`PosixMachine CoreCaps` → `WorldRunner`)
6. `lojita_exe_run`     — direct `WorldRunnerTools.exeRunTool` (`execve` sealed static ELF)
-/

private def hIoA  : .fdIoCap ∈ CoreCaps := .head _
private def hFsA  : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
private def hNetA : .netCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.head _)))

private def b (s : String) : Bytes := utf8Bytes s
private def toStr (bs : Bytes) : String := String.fromUTF8Lossy bs.toByteArray

private def resolvePath (base : Bytes) (raw : String) : Bytes :=
  let rb := b raw
  if rb.isEmpty then base
  else if rb.head? == some 47 then rb
  else joinPath base rb

private def mkdirParentsFree (path : String) : FreeSys CoreCaps Unit := do
  let isAbs := path.startsWith "/"
  let segs := (path.splitOn "/").filter fun s => !s.isEmpty
  match segs with
  | [] | [_] => pure ()
  | _ =>
    let parentSegs := segs.take (segs.length - 1)
    let mut cur := if isAbs then "" else "."
    for seg in parentSegs do
      cur := if cur == "." then seg else cur ++ "/" ++ seg
      let _ ← FreeSys.call (PolyOp.mutate (.graph (.mkdir none (b cur) 0o755))).toSys hFsA
      pure ()

private def loopMach {S A B : Type} (init : A)
    (body : A → PosixMachine CoreCaps S (A ⊕ B)) : PosixMachine CoreCaps (A × S) B where
  init := (init, (body init).init)
  step := fun (a, s) => ((body a).step s).bind fun
    | .inl s'        => .pure (.inl (a, s'))
    | .inr (.inl a') => .pure (.inl (a', (body a').init))
    | .inr (.inr b)  => .pure (.inr b)

/- ## 1. Direct POSIX File Primitives (`posix_read_file`, `posix_write_file`, `posix_list_dir`) -/

structure PosixReadArgs where
  path      : String
  startLine : Nat := 1
  endLine   : Nat := 0
  deriving Repr, DecidableEq, Inhabited

private def decodePosixRead (j : JVal) : Except String PosixReadArgs := do
  return {
    path      := ← getStr j "path"
    startLine := ← getNatD j "startLine" 1
    endLine   := ← getNatD j "endLine" 0
  }

private def posixReadExec (ctx : NodeRuntimeCtx) (args : PosixReadArgs) :=
  let absPath := resolvePath ctx.nodeDir args.path
  (readFileAll hIoA hFsA absPath).map fun
    | .err e => ToolOutcome.err (b s!"POSIX_READ_ERR({args.path}): {reprStr e}")
    | .wouldBlock _ => ToolOutcome.err (b s!"POSIX_READ_WOULDBLOCK({args.path})")
    | .ok bs =>
      let txt := toStr bs
      let lines := txt.splitOn "\n"
      let sIdx := if args.startLine <= 1 then 0 else args.startLine - 1
      let eIdx := if args.endLine == 0 then min lines.length (sIdx + 400) else min lines.length args.endLine
      let sliced : List String := (lines.drop sIdx).take (eIdx - sIdx)
      let numbered := sliced.zipIdx.map fun (p : String × Nat) => s!"{sIdx + p.2 + 1}: {p.1}"
      let header := s!"FILE: {toStr absPath} (lines {sIdx + 1}-{eIdx} of {lines.length}, {bs.length} bytes)\n"
      ToolOutcome.ok (b (header ++ String.intercalate "\n" numbered))

private def posixReadTool :=
  NativeToolDef.mk "posix_read_file" .metaPerception
    { opClasses := [.acquire, .observe, .getAttr, .release] }
    posixReadExec

structure PosixWriteArgs where
  path    : String
  content : String
  deriving Repr, DecidableEq, Inhabited

private def decodePosixWrite (j : JVal) : Except String PosixWriteArgs := do
  return {
    path    := ← getStr j "path"
    content := ← getStr j "content"
  }

private def posixWriteExec (ctx : NodeRuntimeCtx) (args : PosixWriteArgs) :=
  let absPath := resolvePath ctx.nodeDir args.path
  let body := b args.content
  (PosixMachine.ofFree (A := Unit) (mkdirParentsFree (toStr absPath))).bind fun () =>
  (writeFileTrunc hIoA hFsA absPath body 0o644).map fun
    | .ok () => ToolOutcome.ok (b s!"WROTE {toStr absPath} ({body.length} bytes)")
    | .err e => ToolOutcome.err (b s!"POSIX_WRITE_ERR({args.path}): {reprStr e}")
    | .wouldBlock _ => ToolOutcome.err (b s!"POSIX_WRITE_WOULDBLOCK({args.path})")

private def posixWriteTool :=
  NativeToolDef.mk "posix_write_file" .metaSrcEdit
    { opClasses := [.acquire, .mutate, .getAttr, .release], mutatesOutsideSrc := true }
    posixWriteExec

structure PosixListArgs where
  path : String := "."
  deriving Repr, DecidableEq, Inhabited

private def decodePosixList (j : JVal) : Except String PosixListArgs := do
  return { path := ← getStrD j "path" "." }

private def posixListExec (ctx : NodeRuntimeCtx) (args : PosixListArgs) :=
  let absPath := resolvePath ctx.nodeDir args.path
  (readDir hIoA hFsA absPath).map fun
    | .err e => ToolOutcome.err (b s!"POSIX_READDIR_ERR({args.path}): {reprStr e}")
    | .wouldBlock _ => ToolOutcome.err (b s!"POSIX_READDIR_WOULDBLOCK({args.path})")
    | .ok es =>
      let names := (es.map fun (e : DirEntry) => toStr e.name).filter fun n => n != "." && n != ".."
      ToolOutcome.ok (b (s!"DIR: {toStr absPath} ({names.length} entries)\n" ++ String.intercalate "\n" names))

private def posixListTool :=
  NativeToolDef.mk "posix_list_dir" .metaPerception
    { opClasses := [.acquire, .observe, .getAttr, .release] }
    posixListExec

/- ## 2. Direct `LojitaCtx.Oracle` (`lojita_lean4d_call` — Exact 4 `Lean4dOp`s) -/

structure Lean4dCallArgs where
  op          : String
  file        : String := ""
  code        : String := ""
  deps        : List String := []
  decl        : String := ""
  binBlobHash : String := ""
  sock        : String := ""
  deriving Repr, DecidableEq, Inhabited

private def decodeLean4dCall (j : JVal) : Except String Lean4dCallArgs := do
  return {
    op          := ← getStr j "op"
    file        := ← getStrD j "file" ""
    code        := ← getStrD j "code" ""
    deps        := ← getListD j "deps" asStr []
    decl        := ← getStrD j "decl" ""
    binBlobHash := ← getStrD j "binBlobHash" ""
    sock        := ← getStrD j "sock" ""
  }

private def readModListMach (baseDir : Bytes) (paths : List String) :=
  loopMach (paths, ([] : List ModRef)) fun (rem, acc) =>
    PosixMachine.doneOr (A := (List String × List ModRef) ⊕ Except Bytes (List ModRef)) <|
      match rem with
      | [] => .inl (.inr (.ok acc.reverse))
      | p :: ps =>
        let absP := resolvePath baseDir p
        .inr <|
          (readFileAll hIoA hFsA absP).map fun
            | .ok bs => .inl (ps, ModRef.inline bs :: acc)
            | _      => .inr (.error (b s!"READ_DEP_FAILED: {p}"))

private def resolveMainModMach (baseDir : Bytes) (file code : String) :=
  PosixMachine.doneOr (A := Except Bytes ModRef) <|
    if !code.isEmpty then .inl (.ok (.inline (b code)))
    else if !file.isEmpty then
      let absP := resolvePath baseDir file
      .inr <|
        (readFileAll hIoA hFsA absP).map fun
          | .ok bs => .ok (.inline bs)
          | _      => .error (b s!"READ_MAIN_FAILED: {file}")
    else .inl (.error (b "MISSING_MAIN: provide `file` or `code`"))

private abbrev OracleCallS (k : KernelRetKind) : Type :=
  Unit ⊕ UnixOracleConn ×
    (Except Bytes (KernelReply k) ⊕ IpcCallState k ⊕ (UnixOracleConn × KernelReply k) × Unit)

private def runCheckModOp (effSock : Bytes) (depMods : List ModRef) (mainMod : ModRef) :
    PosixMachine CoreCaps (OracleCallS .modSeal) ToolOutcome :=
  (runOverUnixOracle hIoA hNetA effSock (.checkModule depMods mainMod)).map fun
    | .ok (.ok ms)   => ToolOutcome.ok (b "OK mod=" ++ ms.modName ++ b " snap=" ++ ms.snapHash)
    | .ok (.error e) => ToolOutcome.err e
    | .error e       => ToolOutcome.err (b "TRANSPORT_ERR: " ++ e)

private def runEvalFastOp (effSock : Bytes) (depMods : List ModRef) (mainMod : ModRef) (decl : Bytes) :
    PosixMachine CoreCaps (OracleCallS .fastEval) ToolOutcome :=
  (runOverUnixOracle hIoA hNetA effSock (.evalFast depMods mainMod decl)).map fun
    | .ok (.ok er)   => ToolOutcome.ok (b "OK engine=" ++ er.engine ++ b " value=" ++ er.value)
    | .ok (.error e) => ToolOutcome.err e
    | .error e       => ToolOutcome.err (b "TRANSPORT_ERR: " ++ e)

private def runBuildExeOp (effSock : Bytes) (allMods : List ModRef) (decl : Bytes) :
    PosixMachine CoreCaps (OracleCallS .exeSeal) ToolOutcome :=
  (runOverUnixOracle hIoA hNetA effSock (.buildExe allMods decl)).map fun
    | .ok (.ok es)   => ToolOutcome.ok (b "OK entry=" ++ es.entry ++ b " binBlob=" ++ es.binBlobHash)
    | .ok (.error e) => ToolOutcome.err e
    | .error e       => ToolOutcome.err (b "TRANSPORT_ERR: " ++ e)

private def dispatchMainOp (effSock : Bytes) (op : String) (depMods : List ModRef)
    (mainMod : ModRef) (decl : Bytes) :=
  let branch12 :=
    if op == "checkModule" then Sum.inl (runCheckModOp effSock depMods mainMod)
    else Sum.inr (runEvalFastOp effSock depMods mainMod decl)
  let branch34 :=
    if op == "buildExe" then Sum.inl (runBuildExeOp effSock (depMods ++ [mainMod]) decl)
    else Sum.inr (PosixMachine.ofFree (Δ := CoreCaps) (.pure (ToolOutcome.err (b s!"UNKNOWN_OP: {op} (expected checkModule|evalFast|buildExe|verifyExeSeal)"))))
  eitherMachine (if op == "checkModule" || op == "evalFast" then .inl (eitherMachine branch12) else .inr (eitherMachine branch34))

private def runVerifySealOp (effSock : Bytes) (binBlobHash decl : String) :
    PosixMachine CoreCaps (OracleCallS .sealValid) ToolOutcome :=
  (runOverUnixOracle hIoA hNetA effSock (.verifyExeSeal ⟨b binBlobHash, b decl⟩)).map fun
    | .ok (.ok true)  => ToolOutcome.ok (b s!"OK valid=true entry={decl} binBlob={binBlobHash}")
    | .ok (.ok false) => ToolOutcome.err (b s!"INVALID_SEAL entry={decl} binBlob={binBlobHash}")
    | .ok (.error e)  => ToolOutcome.err e
    | .error e        => ToolOutcome.err (b "TRANSPORT_ERR: " ++ e)

private def lean4dCallExec (ctx : NodeRuntimeCtx) (args : Lean4dCallArgs) :=
  let effSock : Bytes :=
    if !args.sock.isEmpty then resolvePath ctx.nodeDir args.sock
    else ctx.kernelSock
  eitherMachine <|
    if args.op == "verifyExeSeal" then
      .inl (runVerifySealOp effSock args.binBlobHash args.decl)
    else
      .inr <|
        (readModListMach ctx.nodeDir args.deps).bind fun depRes =>
          PosixMachine.doneOr (A := ToolOutcome) <|
            match depRes with
            | .error e => .inl (ToolOutcome.err e)
            | .ok depMods =>
              .inr <|
                (resolveMainModMach ctx.nodeDir args.file args.code).bind fun mainRes =>
                  PosixMachine.doneOr (A := ToolOutcome) <|
                    match mainRes with
                    | .error e => .inl (ToolOutcome.err e)
                    | .ok mainMod =>
                      .inr (dispatchMainOp effSock args.op depMods mainMod (b args.decl))

private def lean4dCallTool :=
  NativeToolDef.mk "lojita_lean4d_call" .metaReferee
    { opClasses := [.acquire, .observe, .mutate, .getAttr, .await, .release] }
    lean4dCallExec

/- ## 3. Decoders for Directly Reused `WorldRunnerTools` -/

private def decodeWorldRun (j : JVal) : Except String WorldRunArgs := do
  return {
    code      := ← getStrD j "code" ""
    mainFile  := ← getStrD j "mainFile" ""
    entry     := ← getStrD j "entry" ""
    autoDeps  := ← getBoolD j "autoDeps" true
    deps      := ← getListD j "deps" asStr []
    args      := ← getListD j "args" asStr []
    cwd       := ← getStrD j "cwd" ""
    keepRel   := ← getStrD j "keepRel" ""
    buildOnly := ← getBoolD j "buildOnly" false
    timeoutMs := ← getNatD j "timeoutMs" 120000
  }

private def decodeExeRun (j : JVal) : Except String ExeRunArgs := do
  return {
    binPath     := ← getStr j "binPath"
    args        := ← getListD j "args" asStr []
    cwd         := ← getStrD j "cwd" ""
    verifyBlob  := ← getStrD j "verifyBlob" ""
    verifyEntry := ← getStrD j "verifyEntry" ""
    timeoutMs   := ← getNatD j "timeoutMs" 120000
  }

/- ## 4. MCP Tools Schema & Server Entrypoint -/

private def toolsSchemaJson : String :=
  "{\"tools\":[" ++
  "{\"name\":\"posix_read_file\",\"description\":\"Direct POSIX readFileAll with optional 1-based line slice.\",\"inputSchema\":{\"type\":\"object\",\"properties\":{\"path\":{\"type\":\"string\",\"description\":\"File path (relative to cwd or absolute).\"},\"startLine\":{\"type\":\"integer\",\"default\":1},\"endLine\":{\"type\":\"integer\",\"default\":0}},\"required\":[\"path\"]}}," ++
  "{\"name\":\"posix_write_file\",\"description\":\"Direct POSIX atomic/truncating writeFileTrunc (creates parent dirs).\",\"inputSchema\":{\"type\":\"object\",\"properties\":{\"path\":{\"type\":\"string\",\"description\":\"File path (relative to cwd or absolute).\"},\"content\":{\"type\":\"string\",\"description\":\"Full UTF-8 file contents.\"}},\"required\":[\"path\",\"content\"]}}," ++
  "{\"name\":\"posix_list_dir\",\"description\":\"Direct POSIX readDir listing entries in a directory.\",\"inputSchema\":{\"type\":\"object\",\"properties\":{\"path\":{\"type\":\"string\",\"default\":\".\"}}}}," ++
  "{\"name\":\"lojita_lean4d_call\",\"description\":\"Direct LojitaCtx.Oracle RPC to lojita-lean4d (checkModule | evalFast | buildExe | verifyExeSeal).\",\"inputSchema\":{\"type\":\"object\",\"properties\":{\"op\":{\"type\":\"string\",\"enum\":[\"checkModule\",\"evalFast\",\"buildExe\",\"verifyExeSeal\"]},\"file\":{\"type\":\"string\",\"description\":\"Path to main .lean file (mutually exclusive with code).\"},\"code\":{\"type\":\"string\",\"description\":\"Inline Lean 4 module source.\"},\"deps\":{\"type\":\"array\",\"items\":{\"type\":\"string\"},\"description\":\"Dependency .lean files in topological order.\"},\"decl\":{\"type\":\"string\",\"description\":\"Qualified declaration QName for evalFast / buildExe / verifyExeSeal.\"},\"binBlobHash\":{\"type\":\"string\",\"description\":\"64-hex blob hash for verifyExeSeal.\"},\"sock\":{\"type\":\"string\",\"description\":\"Optional unix socket path (defaults to LOJITA_KERNEL_SOCK).\"}},\"required\":[\"op\"]}}," ++
  "{\"name\":\"lojita_world_run\",\"description\":\"Compile & execute any pure Lean 4 PosixMachine CoreCaps meta-layer program via lojita-lean4d + WorldRunner.\",\"inputSchema\":{\"type\":\"object\",\"properties\":{\"code\":{\"type\":\"string\"},\"mainFile\":{\"type\":\"string\"},\"entry\":{\"type\":\"string\"},\"autoDeps\":{\"type\":\"boolean\",\"default\":true},\"deps\":{\"type\":\"array\",\"items\":{\"type\":\"string\"}},\"args\":{\"type\":\"array\",\"items\":{\"type\":\"string\"}},\"cwd\":{\"type\":\"string\"},\"keepRel\":{\"type\":\"string\"},\"buildOnly\":{\"type\":\"boolean\",\"default\":false},\"timeoutMs\":{\"type\":\"integer\",\"default\":120000}}}}," ++
  "{\"name\":\"lojita_exe_run\",\"description\":\"Directly execve a sealed static ELF under .node/, .lojita/ (e.g. .lojita/lojita-lean4d-ctl, .lojita/lojita-cache-ctl), or cas:<sha256>.\",\"inputSchema\":{\"type\":\"object\",\"properties\":{\"binPath\":{\"type\":\"string\"},\"args\":{\"type\":\"array\",\"items\":{\"type\":\"string\"}},\"cwd\":{\"type\":\"string\"},\"verifyBlob\":{\"type\":\"string\"},\"verifyEntry\":{\"type\":\"string\"},\"timeoutMs\":{\"type\":\"integer\",\"default\":120000}},\"required\":[\"binPath\"]}}" ++
  "]}"

def app :=
  let disp :=
    dispatchPair
      (dispatchTriple
        (dispatchNative posixReadTool decodePosixRead)
        (dispatchNative posixWriteTool decodePosixWrite)
        (dispatchNative posixListTool decodePosixList))
      (dispatchTriple
        (dispatchNative lean4dCallTool decodeLean4dCall)
        (dispatchNative worldRunTool decodeWorldRun)
        (dispatchNative exeRunTool decodeExeRun))
  runAssembledMcpServer "lojita-lean4d-meta" (b toolsSchemaJson) disp

end LojitaSys.Admin.Lean4dMetaMcpMain

import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Oracle.Spec
import LojitaCtx.Oracle.PosixFunctor
import LojitaSys.Chassis.JsonRpc
import LojitaSys.Chassis.McpLoop
import LojitaSys.Chassis.OrchEngine

namespace LojitaSys.Chassis.CodexAppClient
open LojitaCtx.Posix LojitaCtx.Oracle
open LojitaSys.Chassis.JsonRpc LojitaSys.Chassis.McpLoop LojitaSys.Chassis.OrchEngine

private def hIoA    : .fdIoCap   ∈ CoreCaps := .head _
private def hFsA    : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
private def hNetA   : .netCap    ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.head _)))
private def hClockA : .clockCap  ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
private def hEnvA   : .envCap    ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
private def hProcA  : .procCap   ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

private def loopMachA {Δ : List Cap} {S A B : Type}
    (init : A) (body : A → PosixMachine Δ S (A ⊕ B)) :
    PosixMachine Δ (A × S) B where
  init := (init, (body init).init)
  step := fun (a, s) => ((body a).step s).bind fun
    | .inl s'        => .pure (.inl (a, s'))
    | .inr (.inl a') => .pure (.inl (a', (body a').init))
    | .inr (.inr b)  => .pure (.inr b)

private def clockNsFreeA : FreeSys CoreCaps Nat := do
  let r : Ret Nat ← FreeSys.call (PolyOp.getAttr (.clock false)).toSys hClockA
  match r with
  | .ok ns => return ns
  | _      => return 1

private def sleepPollParentFree (monitorParentFd? : Option Fd) (ms : Nat) : FreeSys CoreCaps Bool := do
  let reqs : List PollReq :=
    match monitorParentFd? with
    | some pfd => [{ fd := pfd, events := 1 }]
    | none     => []
  let r : Ret (List Nat) ← FreeSys.call (PolyOp.await (.poll reqs (some ms) false)).toSys hIoA
  match monitorParentFd?, r with
  | some _, .ok (m :: _) => return (m != 0)
  | _, _                 => return false

private def hexByteLow (n : Nat) : UInt8 :=
  let d := n % 16
  if d < 10 then UInt8.ofNat (48 + d) else UInt8.ofNat (87 + d)

private def fnv1a64HexA (bs : Bytes) : Bytes :=
  let basis : UInt64 := 14695981039346656037
  let prime : UInt64 := 1099511628211
  let h := bs.foldl (fun acc b => (acc ^^^ b.toUInt64) * prime) basis
  let rec hex16 : Nat → UInt64 → Bytes → Bytes
    | 0, _, acc => acc
    | k + 1, v, acc =>
      let nib := (v &&& 15).toNat
      hex16 k (v >>> 4) (hexByteLow nib :: acc)
  hex16 16 h []

/- ## 1. Workspace Singleton Paths & Model Catalog Sanitization -/

def resolveCodexHome (env : List (Bytes × Bytes)) : Bytes :=
  let ch := envGet env "CODEX_HOME"
  if !ch.isEmpty then ch
  else
    let hm := envGet env "HOME"
    if !hm.isEmpty then joinPath hm (utf8Bytes ".codex")
    else utf8Bytes "/root/.codex"

def resolveCodexBin (env : List (Bytes × Bytes)) : Bytes :=
  let cb := trimBytes (envGet env "LOJITA_CODEX_BIN")
  if cb.isEmpty then utf8Bytes "codex" else cb

/-- Shared `codex app-server` Unix domain socket path (strictly 1 instance per workspace,
    with `LOJITA_CODEX_APP_SOCK` override and `sun_path <= 100` hash fallback). -/
def resolveCodexAppSock (workspace : Bytes) (env : List (Bytes × Bytes)) : Bytes :=
  let ov := trimBytes (envGet env "LOJITA_CODEX_APP_SOCK")
  if !ov.isEmpty then ov
  else
    let cand := joinPath workspace (utf8Bytes ".lojita/codex-app.sock")
    if cand.length ≤ 100 then cand
    else utf8Bytes "/tmp/lj_cdx_" ++ fnv1a64HexA workspace ++ utf8Bytes ".sock"

def resolveSessionRegistryDir (workspace : Bytes) : Bytes :=
  joinPath workspace (utf8Bytes ".lojita/codex-sessions")

private def containsAsciiSub (hay : String) (needle : String) : Bool :=
  (hay.splitOn needle).length >= 2

private def trimRightAsciiStr (s : String) : String :=
  let ba := s.toUTF8
  let (_, r) := trimBoundsBA ba 0 ba.size
  baToString (ba.extract 0 r)

private def endsWithCommaStr (line : String) : Bool :=
  let t := trimRightAsciiStr line
  let ba := t.toUTF8
  if h : ba.size > 0 then ba[ba.size - 1] == 44 else false

private def withOptCommaStr (replacement line : String) : String :=
  if endsWithCommaStr line then replacement ++ "," else replacement

/-- Contiguous `ByteArray`/`String` model catalog sanitizer (zero `List UInt8` nodes). -/
def cleanModelCatalogBA (raw : ByteArray) : ByteArray :=
  let lines := (baToString raw).splitOn "\n"
  let rec go (rem : List String) (inExpTools : Bool) (acc : List String) : List String :=
    match rem with
    | [] => acc.reverse
    | l :: ls =>
      if inExpTools then
        if containsAsciiSub l "]" then go ls false acc
        else go ls true acc
      else if containsAsciiSub l "\"experimental_supported_tools\": [" then
        let hasClose := containsAsciiSub l "]"
        go ls (!hasClose) ("      \"experimental_supported_tools\": []," :: acc)
      else if containsAsciiSub l "\"multi_agent_version\":" then
        go ls false (withOptCommaStr "      \"multi_agent_version\": null" l :: acc)
      else if containsAsciiSub l "\"multi_agent_reasoning_effort\":" then
        go ls false (withOptCommaStr "      \"multi_agent_reasoning_effort\": null" l :: acc)
      else if containsAsciiSub l "\"default_reasoning_level\": \"ultra\"" then
        go ls false (withOptCommaStr "      \"default_reasoning_level\": \"max\"" l :: acc)
      else if containsAsciiSub l "\"default\": \"# Collaboration Mode:" then
        go ls false (withOptCommaStr "          \"default\": null" l :: acc)
      else if containsAsciiSub l "\"root\": \"You are `/root`," then
        go ls false (withOptCommaStr "            \"root\": null" l :: acc)
      else if containsAsciiSub l "\"subagent\": \"You are an agent" then
        go ls false (withOptCommaStr "            \"subagent\": null" l :: acc)
      else if containsAsciiSub l "\"apply_patch_tool_type\":" then
        go ls false (withOptCommaStr "      \"apply_patch_tool_type\": null" l :: acc)
      else if containsAsciiSub l "\"supports_search_tool\": true" then
        go ls false (withOptCommaStr "      \"supports_search_tool\": false" l :: acc)
      else if containsAsciiSub l "\"limit\": 10000" then
        go ls false (withOptCommaStr "        \"limit\": 200000" l :: acc)
      else
        go ls false (l :: acc)
  (String.intercalate "\n" (go lines false [])).toUTF8

private def disableSystemSkillsArg (codexHome : Bytes) : Bytes :=
  let mk (name : String) : Bytes :=
    utf8Bytes "{path=\"" ++ joinPath codexHome (utf8Bytes ("skills/.system/" ++ name ++ "/SKILL.md")) ++
    utf8Bytes "\",enabled=false}"
  utf8Bytes "skills.config=[" ++
    mk "imagegen" ++ utf8Bytes "," ++
    mk "openai-docs" ++ utf8Bytes "," ++
    mk "skill-creator" ++ utf8Bytes "," ++
    mk "skill-installer" ++ utf8Bytes "]"

private def buildAppServerArgv (codexBin sockPath codexHome cleanCatPath : Bytes) : List Bytes :=
  let listenUri := utf8Bytes "unix://" ++ sockPath
  let kv (k v : Bytes) : List Bytes := [utf8Bytes "-c", k ++ utf8Bytes "=\"" ++ v ++ [34]]
  let kvRaw (k v : String) : List Bytes := [utf8Bytes "-c", utf8Bytes (k ++ "=" ++ v)]
  let catArgs := if cleanCatPath.isEmpty then [] else kv (utf8Bytes "model_catalog_json") cleanCatPath
  [ codexBin, utf8Bytes "app-server",
    utf8Bytes "--listen", listenUri,
    utf8Bytes "--disable", utf8Bytes "shell_tool",
    utf8Bytes "--disable", utf8Bytes "unified_exec",
    utf8Bytes "--disable", utf8Bytes "multi_agent",
    utf8Bytes "--disable", utf8Bytes "multi_agent_v2",
    utf8Bytes "--disable", utf8Bytes "apps",
    utf8Bytes "--disable", utf8Bytes "plugins",
    utf8Bytes "--disable", utf8Bytes "view_image",
    utf8Bytes "--disable", utf8Bytes "sleep_tool",
    utf8Bytes "--disable", utf8Bytes "skill_search",
    utf8Bytes "--disable", utf8Bytes "browser_use",
    utf8Bytes "--disable", utf8Bytes "computer_use",
    utf8Bytes "--disable", utf8Bytes "image_generation",
    utf8Bytes "--disable", utf8Bytes "goals",
    utf8Bytes "--disable", utf8Bytes "tool_suggest",
    utf8Bytes "--disable", utf8Bytes "hooks",
    utf8Bytes "--enable",  utf8Bytes "skip_host_skill_discovery" ] ++
  kvRaw "mcp_servers" "{}" ++
  kv (utf8Bytes "approval_policy") (utf8Bytes "never") ++
  kvRaw "include_permissions_instructions" "false" ++
  kvRaw "include_environment_context_time" "false" ++
  kvRaw "project_doc_max_bytes" "0" ++
  [utf8Bytes "-c", disableSystemSkillsArg codexHome] ++
  catArgs ++
  kvRaw "tool_output_token_limit" "200000"

/- ## 2. Singleton `codex app-server` Lazy Activation & `AF_UNIX` Connection -/

private def tryConnectUnixFree (sockPath : Bytes) : FreeSys CoreCaps (Option Fd) := do
  let sRes : Ret Fd ← FreeSys.call (PolyOp.acquire (.socket .unix .stream false true)).toSys hNetA
  match sRes with
  | .ok fd =>
    let cRes : Ret Unit ← FreeSys.call (PolyOp.setAttr (.sockConnect fd (.addr (.unix sockPath)))).toSys hNetA
    match cRes with
    | .ok () => return some fd
    | _ =>
      let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIoA
      return none
  | _ => return none

private def spawnDetachedAppServerFree (workspace codexBin sockPath codexHome effCatPath : Bytes) :
    FreeSys CoreCaps (Except Bytes Unit) := do
  let lojitaDir := joinPath workspace (utf8Bytes ".lojita")
  let _ ← mkdirIfMissingFree lojitaDir
  let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none sockPath false))).toSys hFsA
  let logPath := joinPath lojitaDir (utf8Bytes "codex-app-server.log")
  let rFlags : OpenFlags := { access := .readOnly, cloexec := true }
  let wFlags : OpenFlags := { access := .writeOnly, create := true, trunc := true, cloexec := true }
  let nRes : Ret Fd ← FreeSys.call (PolyOp.acquire (.openFile none (utf8Bytes "/dev/null") rFlags 0)).toSys hFsA
  let lRes : Ret Fd ← FreeSys.call (PolyOp.acquire (.openFile none logPath wFlags 0o644)).toSys hFsA
  match nRes, lRes with
  | .ok nfd, .ok lfd =>
    let argv := buildAppServerArgv codexBin sockPath codexHome effCatPath
    let spec : SpawnSpec := {
      program         := codexBin
      argv            := argv
      envOverride     := none
      cwd             := some workspace
      fdMap           := [(nfd, 0), (lfd, 1), (lfd, 2)]
      -- Independent process group so branch preemption never kills the shared singleton!
      newProcessGroup := true
    }
    let chRes : Ret Fd ← FreeSys.call (PolyOp.acquire (.spawnChild spec)).toSys hProcA
    let _ ← FreeSys.call (PolyOp.release (.fd nfd)).toSys hIoA
    let _ ← FreeSys.call (PolyOp.release (.fd lfd)).toSys hIoA
    match chRes with
    | .ok pfd =>
      -- Close pidfd handle without signaling the detached singleton daemon.
      let _ ← FreeSys.call (PolyOp.release (.fd pfd)).toSys hIoA
      return .ok ()
    | _ =>
      return .error (utf8Bytes "SPAWN_CODEX_APP_SERVER_FAILED")
  | rn, rl =>
    match rn with | .ok fd => let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIoA; pure () | _ => pure ()
    match rl with | .ok fd => let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIoA; pure () | _ => pure ()
    return .error (utf8Bytes "OPEN_CODEX_APP_SERVER_LOG_FAILED")

private def prepareCleanCatalogMachine (codexHome cleanCatPath : Bytes) :=
  let rawCatPath := joinPath codexHome (utf8Bytes "models_cache.json")
  (PosixMachine.ofFree (A := Bool) do
    let acc : Ret Unit ← FreeSys.call (PolyOp.getAttr (.access none cleanCatPath 4 false)).toSys hFsA
    return match acc with | .ok () => true | _ => false
  ).bind fun alreadyReady =>
    PosixMachine.doneOr (A := Bytes) <|
      if alreadyReady then .inl cleanCatPath
      else
        .inr <|
          (readFileBytesMachineBA rawCatPath).bind fun rRes =>
            PosixMachine.doneOr (A := Bytes) <|
              match rRes with
              | .error _ => .inl []
              | .ok rawBA =>
                .inr <|
                  (writeFileAtomicMachineBA cleanCatPath (cleanModelCatalogBA rawBA)).map fun
                    | .ok ()   => cleanCatPath
                    | .error _ => []

private def pollConnectUntilReadyMachine (sockPath : Bytes) (monitorParentFd? : Option Fd)
    (maxAttempts : Nat) (stepMs : Nat) :=
  loopMachA (0 : Nat) fun attempt =>
    PosixMachine.ofFree (A := Nat ⊕ Except Bytes Fd) do
      match ← tryConnectUnixFree sockPath with
      | some fd => return .inr (.ok fd)
      | none =>
        if attempt >= maxAttempts then
          return .inr (.error (utf8Bytes "CODEX_APP_SERVER_CONNECT_TIMEOUT"))
        else
          let parentDied ← sleepPollParentFree monitorParentFd? stepMs
          if parentDied then
            return .inr (.error (utf8Bytes "PARENT_DISCONNECTED"))
          else
            return .inl (attempt + 1)

/-- Connect to the single shared `codex app-server` instance at `sockPath`, lazily booting
    at most one daemon under an atomic `mkdir` lock (`<sockPath>.lock`) when not yet running. -/
def connectSingletonAppServerMachine (workspace codexHome codexBin sockPath cleanCatPath : Bytes)
    (monitorParentFd? : Option Fd) :=
  let lojitaDir := joinPath workspace (utf8Bytes ".lojita")
  let regDir := resolveSessionRegistryDir workspace
  let lockDir := sockPath ++ utf8Bytes ".lock"
  (PosixMachine.ofFree (A := Option Fd × Bool) do
    let _ ← mkdirIfMissingFree lojitaDir
    let _ ← mkdirIfMissingFree regDir
    match ← tryConnectUnixFree sockPath with
    | some fd => return (some fd, false)
    | none =>
      let lk : Ret Unit ← FreeSys.call (PolyOp.mutate (.graph (.mkdir none lockDir 0o700))).toSys hFsA
      match lk with
      | .ok () => return (none, true)
      | _      => return (none, false)
  ).bind fun (fastFd?, wonLock) =>
    PosixMachine.doneOr (A := Except Bytes Fd) <|
      match fastFd? with
      | some fd => .inl (.ok fd)
      | none =>
        .inr <|
          eitherMachine <|
            if wonLock then
              .inl <|
                (prepareCleanCatalogMachine codexHome cleanCatPath).bind fun effCat =>
                  (PosixMachine.ofFree (A := Except Bytes (Option Fd)) do
                    match ← tryConnectUnixFree sockPath with
                    | some fd =>
                      let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none lockDir true))).toSys hFsA
                      return .ok (some fd)
                    | none =>
                      match ← spawnDetachedAppServerFree workspace codexBin sockPath codexHome effCat with
                      | .ok () => return .ok none
                      | .error e =>
                        let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none lockDir true))).toSys hFsA
                        return .error e
                  ).bind fun bootRes =>
                    PosixMachine.doneOr (A := Except Bytes Fd) <|
                      match bootRes with
                      | .error e => .inl (.error e)
                      | .ok (some fd) => .inl (.ok fd)
                      | .ok none =>
                        .inr <|
                          (pollConnectUntilReadyMachine sockPath monitorParentFd? 160 50).bind fun cRes =>
                            PosixMachine.ofFree (A := Except Bytes Fd) do
                              let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none lockDir true))).toSys hFsA
                              return cRes
            else
              .inr <|
                -- Another node holds `lockDir`; wait up to 5s for it to finish booting, recovering if stale.
                (pollConnectUntilReadyMachine sockPath monitorParentFd? 50 100).bind fun waitRes =>
                  PosixMachine.doneOr (A := Except Bytes Fd) <|
                    match waitRes with
                    | .ok fd => .inl (.ok fd)
                    | .error e =>
                      if e == utf8Bytes "PARENT_DISCONNECTED" then .inl (.error e)
                      else
                        .inr <|
                          (prepareCleanCatalogMachine codexHome cleanCatPath).bind fun effCat =>
                            (PosixMachine.ofFree (A := Except Bytes Unit) do
                              let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none lockDir true))).toSys hFsA
                              let lk2 : Ret Unit ←
                                FreeSys.call (PolyOp.mutate (.graph (.mkdir none lockDir 0o700))).toSys hFsA
                              match lk2 with
                              | .ok () =>
                                let r ← spawnDetachedAppServerFree workspace codexBin sockPath codexHome effCat
                                return r
                              | _ => return .ok ()
                            ).bind fun sp2 =>
                              eitherMachine <|
                                match sp2 with
                                | .error err2 =>
                                  .inl <| PosixMachine.ofFree (A := Except Bytes Fd) do
                                    let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none lockDir true))).toSys hFsA
                                    return .error err2
                                | .ok () =>
                                  .inr <|
                                    (pollConnectUntilReadyMachine sockPath monitorParentFd? 160 50).bind fun cRes2 =>
                                      PosixMachine.ofFree (A := Except Bytes Fd) do
                                        let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none lockDir true))).toSys hFsA
                                        return cRes2

/- ## 3. RFC 6455 WebSocket Client over `AF_UNIX` (Pure `ByteArray` + Integer Cursor) -/

private def findCrlfCrlfBA (ba : ByteArray) (pos : Nat) : Option Nat :=
  if h : pos + 3 < ba.size then
    if ba[pos]'(by omega) == 13 && ba[pos + 1]'(by omega) == 10 &&
       ba[pos + 2]'(by omega) == 13 && ba[pos + 3] == 10 then
      some (pos + 4)
    else
      findCrlfCrlfBA ba (pos + 1)
  else none
termination_by ba.size - pos

private def wsHandshakeReqBA : ByteArray :=
  ("GET / HTTP/1.1\r\n" ++
   "Host: localhost\r\n" ++
   "Upgrade: websocket\r\n" ++
   "Connection: Upgrade\r\n" ++
   "Sec-WebSocket-Key: dGhlIHNhbXBsZSBub25jZQ==\r\n" ++
   "Sec-WebSocket-Version: 13\r\n\r\n").toUTF8

private def wsUpgradeHandshakeMachine (wsFd : Fd) :=
  (writeByteArrayMachine hIoA wsFd wsHandshakeReqBA).bind fun okW =>
    PosixMachine.doneOr (A := Except Bytes RpcReadBuf) <|
      if !okW then .inl (.error (utf8Bytes "WS_HANDSHAKE_WRITE_FAILED"))
      else
        .inr <|
          loopMachA ByteArray.empty fun acc =>
            PosixMachine.doneOr (A := ByteArray ⊕ Except Bytes RpcReadBuf) <|
              match findCrlfCrlfBA acc 0 with
              | some afterHdr =>
                let hdrStr := baToString (acc.extract 0 afterHdr)
                if containsAsciiSub hdrStr " 101 " || containsAsciiSub hdrStr " 101\r" then
                  let rem : RpcReadBuf :=
                    if afterHdr >= acc.size then RpcReadBuf.empty
                    else { buf := acc, pos := afterHdr }
                  .inl (.inr (.ok rem))
                else
                  .inl (.inr (.error (utf8Bytes "WS_HANDSHAKE_NOT_101")))
              | none =>
                if acc.size > 65536 then
                  .inl (.inr (.error (utf8Bytes "WS_HANDSHAKE_HEADER_TOO_LARGE")))
                else
                  .inr <|
                    let rd : FreeSys CoreCaps (Ret ByteArray) :=
                      FreeSys.call (PolyOp.observe (.stream wsFd 16384 none)).toSys hIoA
                    (PosixMachine.ofFree rd).map fun
                      | .err .EINTR => Sum.inl acc
                      | .ok chunk =>
                        if chunk.size == 0 then Sum.inr (.error (utf8Bytes "WS_HANDSHAKE_EOF"))
                        else Sum.inl (acc ++ chunk)
                      | _ => Sum.inr (.error (utf8Bytes "WS_HANDSHAKE_READ_ERR"))

private def maskPayloadLoopBA (src : ByteArray) (m0 m1 m2 m3 : UInt8) (i : Nat) (acc : ByteArray) :
    ByteArray :=
  if h : i < src.size then
    let mk :=
      match i % 4 with
      | 0 => m0
      | 1 => m1
      | 2 => m2
      | _ => m3
    maskPayloadLoopBA src m0 m1 m2 m3 (i + 1) (acc.push (src[i] ^^^ mk))
  else acc
termination_by src.size - i

private def encodeWsClientFrameBA (opcode : UInt8) (payload : ByteArray) (seedNs : Nat) : ByteArray :=
  let len := payload.size
  let b0 : UInt8 := 0x80 ||| (opcode &&& 0x0F)
  let hdr0 := (ByteArray.emptyWithCapacity (14 + len)).push b0
  let hdr1 :=
    if len < 126 then
      hdr0.push (0x80 ||| UInt8.ofNat len)
    else if len < 65536 then
      ((hdr0.push 0xFE).push (UInt8.ofNat ((len / 256) % 256))).push (UInt8.ofNat (len % 256))
    else
      ((((((((hdr0.push 0xFF).push (UInt8.ofNat ((len >>> 56) % 256))).push
        (UInt8.ofNat ((len >>> 48) % 256))).push
        (UInt8.ofNat ((len >>> 40) % 256))).push
        (UInt8.ofNat ((len >>> 32) % 256))).push
        (UInt8.ofNat ((len >>> 24) % 256))).push
        (UInt8.ofNat ((len >>> 16) % 256))).push
        (UInt8.ofNat ((len >>> 8) % 256))).push
        (UInt8.ofNat (len % 256))
  let m0 : UInt8 := UInt8.ofNat ((seedNs + 0x5A) % 256)
  let m1 : UInt8 := UInt8.ofNat (((seedNs >>> 8) + 0xA5) % 256)
  let m2 : UInt8 := UInt8.ofNat (((seedNs >>> 16) + 0x3C) % 256)
  let m3 : UInt8 := UInt8.ofNat (((seedNs >>> 24) + 0xC3) % 256)
  let hdr2 := (((hdr1.push m0).push m1).push m2).push m3
  maskPayloadLoopBA payload m0 m1 m2 m3 0 hdr2

private def sendWsFrameMachine (wsFd : Fd) (opcode : UInt8) (payload : ByteArray) :=
  (PosixMachine.ofFree clockNsFreeA).bind fun ns =>
    writeByteArrayMachine hIoA wsFd (encodeWsClientFrameBA opcode payload ns)

private def sendWsJsonMachine (wsFd : Fd) (j : JVal) :=
  sendWsFrameMachine wsFd 0x01 (renderJValBA j)

private inductive WsDecodeStep where
  | needMore
  | frame (fin : Bool) (opcode : UInt8) (payload : ByteArray) (rest : RpcReadBuf)
  | protocolErr (msg : String)

private def decodeOneWsFrameBA (rb : RpcReadBuf) : WsDecodeStep :=
  let ba := rb.buf
  let p := rb.pos
  if h2 : p + 1 < ba.size then
    let b0 := ba[p]'(by omega)
    let b1 := ba[p + 1]
    let fin := (b0 &&& 0x80) != 0
    let opcode := b0 &&& 0x0F
    let masked := (b1 &&& 0x80) != 0
    let len7 := (b1 &&& 0x7F).toNat
    let lenAndOff? : Option (Nat × Nat) :=
      if len7 < 126 then
        some (len7, p + 2)
      else if len7 == 126 then
        if h4 : p + 3 < ba.size then
          let n := (ba[p + 2]'(by omega)).toNat * 256 + (ba[p + 3]).toNat
          some (n, p + 4)
        else none
      else
        if h10 : p + 9 < ba.size then
          let n :=
            ((ba[p + 2]'(by omega)).toNat <<< 56) +
            ((ba[p + 3]'(by omega)).toNat <<< 48) +
            ((ba[p + 4]'(by omega)).toNat <<< 40) +
            ((ba[p + 5]'(by omega)).toNat <<< 32) +
            ((ba[p + 6]'(by omega)).toNat <<< 24) +
            ((ba[p + 7]'(by omega)).toNat <<< 16) +
            ((ba[p + 8]'(by omega)).toNat <<< 8) +
            (ba[p + 9]).toNat
          some (n, p + 10)
        else none
    match lenAndOff? with
    | none => .needMore
    | some (payLen, hdrEnd) =>
      let maskBytes := if masked then 4 else 0
      let payStart := hdrEnd + maskBytes
      let frameEnd := payStart + payLen
      if hFull : frameEnd ≤ ba.size then
        let rawSlice := ba.extract payStart frameEnd
        let payload :=
          if masked then
            if hM : hdrEnd + 3 < ba.size then
              maskPayloadLoopBA rawSlice
                (ba[hdrEnd]'(by omega)) (ba[hdrEnd + 1]'(by omega))
                (ba[hdrEnd + 2]'(by omega)) (ba[hdrEnd + 3])
                0 (ByteArray.emptyWithCapacity payLen)
            else rawSlice
          else rawSlice
        let nextRb : RpcReadBuf :=
          if frameEnd >= ba.size then RpcReadBuf.empty
          else ({ buf := ba, pos := frameEnd } : RpcReadBuf).compact
        .frame fin opcode payload nextRb
      else
        .needMore
  else
    .needMore

private structure WsConnState where
  wsFd    : Fd
  rb      : RpcReadBuf := RpcReadBuf.empty
  fragAcc : ByteArray  := ByteArray.empty

private inductive WsRecvOutcome where
  | textMsg (payload : ByteArray) (st : WsConnState)
  | parentDisconnected
  | closed
  | err (msg : Bytes)

/-- Receive the next complete WebSocket text message from `codex app-server`, automatically
    answering `Ping` frames with `Pong`, reassembling fragmented frames, and monitoring `parentFd?`. -/
private def recvWsMessageMachine (initSt : WsConnState) (monitorParentFd? : Option Fd) :=
  loopMachA initSt fun st =>
    PosixMachine.doneOr (A := WsConnState ⊕ WsRecvOutcome) <|
      match decodeOneWsFrameBA st.rb with
      | .protocolErr e => .inl (.inr (.err (utf8Bytes ("WS_PROTO_ERR: " ++ e))))
      | .frame fin opcode pay restRb =>
        let st1 : WsConnState := { st with rb := restRb }
        if opcode == 0x08 then
          .inl (.inr .closed)
        else if opcode == 0x09 then
          -- Answer Ping with Pong
          .inr <| eitherMachine <| .inl <|
            (sendWsFrameMachine st.wsFd 0x0A pay).map fun okW =>
              if okW then Sum.inl st1 else Sum.inr (WsRecvOutcome.err (utf8Bytes "WS_PONG_WRITE_ERR"))
        else if opcode == 0x0A then
          .inl (.inl st1)
        else if opcode == 0x01 || opcode == 0x02 then
          if fin then .inl (.inr (.textMsg pay { st1 with fragAcc := ByteArray.empty }))
          else .inl (.inl { st1 with fragAcc := pay })
        else if opcode == 0x00 then
          let combined := st1.fragAcc ++ pay
          if fin then .inl (.inr (.textMsg combined { st1 with fragAcc := ByteArray.empty }))
          else .inl (.inl { st1 with fragAcc := combined })
        else
          .inl (.inl st1)
      | .needMore =>
        .inr <| eitherMachine <| .inr <|
          (PosixMachine.ofFree (A := Bool ⊕ Ret ByteArray) do
            let reqs : List PollReq :=
              match monitorParentFd? with
              | some pfd => [{ fd := st.wsFd, events := 1 }, { fd := pfd, events := 1 }]
              | none     => [{ fd := st.wsFd, events := 1 }]
            let pRes : Ret (List Nat) ←
              FreeSys.call (PolyOp.await (.poll reqs none false)).toSys hIoA
            match pRes with
            | .err .EINTR => return .inl false
            | .ok masks =>
              match monitorParentFd?, masks with
              | some _, mWs :: mPar :: _ =>
                if mPar != 0 then return .inl true
                else if mWs != 0 then
                  let rd ← FreeSys.call (PolyOp.observe (.stream st.wsFd 65536 none)).toSys hIoA
                  return .inr rd
                else return .inl false
              | none, mWs :: _ =>
                if mWs != 0 then
                  let rd ← FreeSys.call (PolyOp.observe (.stream st.wsFd 65536 none)).toSys hIoA
                  return .inr rd
                else return .inl false
              | _, _ => return .inl false
            | _ => return .inr (.err .EIO)
          ).map fun (pollOrRead : Bool ⊕ Ret ByteArray) =>
            (match pollOrRead with
            | .inl true  => Sum.inr WsRecvOutcome.parentDisconnected
            | .inl false => Sum.inl st
            | .inr (.err .EINTR) => Sum.inl st
            | .inr (.ok chunk) =>
              if chunk.size == 0 then Sum.inr WsRecvOutcome.closed
              else
                let c := st.rb.compact
                Sum.inl { st with rb := { buf := c.buf ++ chunk, pos := c.pos } }
            | .inr _ => Sum.inr (WsRecvOutcome.err (utf8Bytes "WS_SOCKET_READ_ERR"))
            : WsConnState ⊕ WsRecvOutcome)

/- ## 4. Per-Node Session Lifecycle (`initialize` -> `thread/start|resume` -> `.kv` -> `turn/start`) -/

structure CodexSessionReq where
  workspace           : Bytes
  nodeDir             : Bytes
  codexHome           : Bytes
  codexBin            : Bytes := utf8Bytes "codex"
  appSockPath         : Bytes
  sessionRegistryDir  : Bytes
  cleanCatPath        : Bytes
  mcpServerKey        : String := "lojita_sys"
  mcpBin              : Bytes
  mcpBaseEnv          : List (String × Bytes)
  taskKey             : Bytes := []
  checkpointSock      : Bytes := []
  checkpointReportKey : Bytes := []
  taskImage           : Bytes := []
  refOracleBin        : Bytes := []
  baseInstructions    : String
  promptText          : String
  model               : String
  reasoningEffort     : String := "max"
  serviceTier         : String := "default"
  resumeSessionRef    : String := ""
  eventsJsonlPath     : Bytes
  lastMsgPath         : Bytes
  monitorParentFd?    : Option Fd := some 3
  deriving Inhabited

structure CodexTurnResult where
  exitCode      : Nat
  threadId      : String
  lastAgentText : String
  interrupted   : Bool := false
  errorMsg      : String := ""
  deriving Repr, DecidableEq, Inhabited

private def mkRpcReqJson (reqId : Nat) (method : String) (params : JVal) : JVal :=
  .obj [
    ("jsonrpc", .str "2.0"),
    ("id",      .num (toString reqId)),
    ("method",  .str method),
    ("params",  params)
  ]

private def mkRpcNotifJson (method : String) (params : JVal) : JVal :=
  .obj [
    ("jsonrpc", .str "2.0"),
    ("method",  .str method),
    ("params",  params)
  ]

private def buildThreadConfigObj (req : CodexSessionReq) : JVal :=
  let envFields : List (String × JVal) :=
    req.mcpBaseEnv.map fun (k, v) => (k, .str (bytesToString v))
  let mcpSrvObj : JVal := .obj [
    ("command", .str (bytesToString req.mcpBin)),
    ("startup_timeout_sec", .num "60"),
    ("tool_timeout_sec", .num "7200"),
    ("default_tools_approval_mode", .str "approve"),
    ("env", .obj envFields)
  ]
  .obj [
    ("approval_policy", .str "never"),
    ("include_permissions_instructions", .bool false),
    ("include_environment_context_time", .bool false),
    ("project_doc_max_bytes", .num "0"),
    ("tool_output_token_limit", .num "200000"),
    ("model_reasoning_effort", .str req.reasoningEffort),
    ("mcp_servers", .obj [(req.mcpServerKey, mcpSrvObj)])
  ]

private def buildThreadStartParams (req : CodexSessionReq) : JVal :=
  let base : List (String × JVal) := [
    ("cwd", .str (bytesToString req.nodeDir)),
    ("sandbox", .str "read-only"),
    ("approvalPolicy", .str "never"),
    ("ephemeral", .bool false),
    ("baseInstructions", .str req.baseInstructions),
    ("config", buildThreadConfigObj req)
  ]
  let mField := if req.model.isEmpty then [] else [("model", .str req.model)]
  let tField := if req.serviceTier.isEmpty then [] else [("serviceTier", .str req.serviceTier)]
  .obj (base ++ mField ++ tField)

private def buildThreadResumeParams (req : CodexSessionReq) (threadId : String) : JVal :=
  let base : List (String × JVal) := [
    ("threadId", .str threadId),
    ("cwd", .str (bytesToString req.nodeDir)),
    ("sandbox", .str "read-only"),
    ("approvalPolicy", .str "never"),
    ("excludeTurns", .bool true),
    ("baseInstructions", .str req.baseInstructions),
    ("config", buildThreadConfigObj req)
  ]
  let mField := if req.model.isEmpty then [] else [("model", .str req.model)]
  let tField := if req.serviceTier.isEmpty then [] else [("serviceTier", .str req.serviceTier)]
  .obj (base ++ mField ++ tField)

private def buildTurnStartParams (req : CodexSessionReq) (threadId : String) : JVal :=
  let inputItem : JVal := .obj [
    ("type", .str "text"),
    ("text", .str req.promptText),
    ("text_elements", .arr [])
  ]
  let base : List (String × JVal) := [
    ("threadId", .str threadId),
    ("cwd", .str (bytesToString req.nodeDir)),
    ("approvalPolicy", .str "never"),
    ("input", .arr [inputItem])
  ]
  let mField := if req.model.isEmpty then [] else [("model", .str req.model)]
  let eField := if req.reasoningEffort.isEmpty then [] else [("effort", .str req.reasoningEffort)]
  let tField := if req.serviceTier.isEmpty then [] else [("serviceTier", .str req.serviceTier)]
  .obj (base ++ mField ++ eField ++ tField)

private def sanitizeSingleLineKv (bs : Bytes) : String :=
  let clean := bs.filter (fun c => c != 10 && c != 13 && c != 0)
  bytesToString clean

private def buildSessionKvPayloadBA (req : CodexSessionReq) : ByteArray :=
  let s :=
    "NODE_DIR=" ++ sanitizeSingleLineKv req.nodeDir ++ "\n" ++
    "TASK_KEY=" ++ sanitizeSingleLineKv req.taskKey ++ "\n" ++
    "CHECKPOINT_SOCK=" ++ sanitizeSingleLineKv req.checkpointSock ++ "\n" ++
    "CHECKPOINT_REPORT_KEY=" ++ sanitizeSingleLineKv req.checkpointReportKey ++ "\n" ++
    "TASK_IMAGE=" ++ sanitizeSingleLineKv req.taskImage ++ "\n" ++
    "REF_ORACLE_BIN=" ++ sanitizeSingleLineKv req.refOracleBin ++ "\n"
  s.toUTF8

private def sessionKvFilePath (regDir : Bytes) (threadId : String) : Bytes :=
  joinPath regDir (utf8Bytes (threadId ++ ".kv"))

private def appendEventLineMachine (eventsFd? : Option Fd) (frameBA : ByteArray) :=
  PosixMachine.doneOr (A := Unit) <|
    match eventsFd? with
    | none => .inl ()
    | some efd =>
      .inr <| (writeByteArrayMachine hIoA efd (frameBA.push 10)).map fun _ => ()

private def idMatchesNat (j : JVal) (expectedId : Nat) : Bool :=
  let expStr := toString expectedId
  match jGet j "id" with
  | some (.num raw) => raw == expStr
  | some (.str raw) => raw == expStr
  | _               => false

/-- Send a JSON-RPC request over WebSocket and await its matching `id` reply, logging any
    interleaved notifications to `eventsFd?` and declining unexpected server-to-client requests. -/
private def wsRpcCallMachine (st0 : WsConnState) (eventsFd? : Option Fd)
    (monitorParentFd? : Option Fd) (reqId : Nat) (method : String) (params : JVal) :=
  (sendWsJsonMachine st0.wsFd (mkRpcReqJson reqId method params)).bind fun okW =>
    PosixMachine.doneOr (A := Except Bytes (JVal × WsConnState)) <|
      if !okW then .inl (.error (utf8Bytes ("WS_RPC_WRITE_FAILED:" ++ method)))
      else
        .inr <|
          loopMachA st0 fun st =>
            (recvWsMessageMachine st monitorParentFd?).bind fun rOut =>
              PosixMachine.doneOr (A := WsConnState ⊕ Except Bytes (JVal × WsConnState)) <|
                match rOut with
                | .parentDisconnected => .inl (.inr (.error (utf8Bytes "PARENT_DISCONNECTED")))
                | .closed             => .inl (.inr (.error (utf8Bytes ("WS_CLOSED_DURING_" ++ method))))
                | .err e              => .inl (.inr (.error e))
                | .textMsg pay stNext =>
                  .inr <|
                    (appendEventLineMachine eventsFd? pay).bind fun () =>
                      PosixMachine.doneOr (A := WsConnState ⊕ Except Bytes (JVal × WsConnState)) <|
                        match parseJsonBA pay with
                        | none => .inl (.inl stNext)
                        | some j =>
                          if idMatchesNat j reqId then
                            match jGet j "error" with
                            | some errObj =>
                              let msg :=
                                match jGet errObj "message" with
                                | some (.str s) => s
                                | _             => method ++ "_RPC_ERROR"
                              .inl (.inr (.error (utf8Bytes msg)))
                            | none =>
                              let resVal := (jGet j "result").getD (.obj [])
                              .inl (.inr (.ok (resVal, stNext)))
                          else
                            -- Check if server sent a client request with both `id` and `method`
                            match jGet j "id", jGet j "method" with
                            | some srvId, some (.str _) =>
                              let errRep := mkErrorReplyBodyBA (jIdRawBA srvId) (-32601)
                                "Unsupported client request in headless Lojita node".toUTF8
                              .inr <|
                                (sendWsFrameMachine stNext.wsFd 0x01 errRep).map fun _ =>
                                  Sum.inl stNext
                            | _, _ =>
                              .inl (.inl stNext)

private def openOrResumeThreadMachine (req : CodexSessionReq) (st0 : WsConnState)
    (eventsFd? : Option Fd) :=
  let startFresh (st : WsConnState) (reqId : Nat) :=
    (wsRpcCallMachine st eventsFd? req.monitorParentFd? reqId "thread/start"
      (buildThreadStartParams req)).map fun
      | .error e => .error e
      | .ok (resObj, st') =>
        match jGet resObj "thread" >>= (fun t => jGet t "id") with
        | some (.str tid) =>
          if tid.isEmpty then .error (utf8Bytes "EMPTY_THREAD_ID")
          else .ok (tid, st')
        | _ => .error (utf8Bytes "MISSING_THREAD_ID_IN_START")
  eitherMachine <|
    if req.resumeSessionRef.isEmpty then
      .inl (startFresh st0 2)
    else
      .inr <|
        (wsRpcCallMachine st0 eventsFd? req.monitorParentFd? 2 "thread/resume"
          (buildThreadResumeParams req req.resumeSessionRef)).bind fun resR =>
          PosixMachine.doneOr (A := Except Bytes (String × WsConnState)) <|
            match resR with
            | .ok (resObj, st1) =>
              match jGet resObj "thread" >>= (fun t => jGet t "id") with
              | some (.str tid) =>
                if !tid.isEmpty then .inl (.ok (tid, st1))
                else .inr (startFresh st1 3)
              | _ => .inr (startFresh st1 3)
            | .error e =>
              if e == utf8Bytes "PARENT_DISCONNECTED" then .inl (.error e)
              else
                -- e.g. `-32600 no rollout found for thread id`: fall back cleanly to `thread/start`!
                .inr (startFresh st0 3)

private def extractLastAgentTextFromItems (items : List JVal) : Option String :=
  let texts : List String := items.filterMap fun item =>
    match jGet item "type", jGet item "text" with
    | some (.str "agentMessage"), some (.str txt) =>
      if txt.isEmpty then none else some txt
    | _, _ => none
  texts.getLast?

private structure TurnStreamState where
  wsSt         : WsConnState
  turnId       : String    := ""
  completedMsg : String    := ""
  deltaAcc     : ByteArray := ByteArray.empty

private def cleanupSessionAndCloseMachine (wsFd : Fd) (eventsFd? : Option Fd)
    (regDir : Bytes) (threadId turnId : String) (doInterrupt : Bool) :=
  let kvPath := sessionKvFilePath regDir threadId
  (PosixMachine.doneOr (A := Bool) <|
    if doInterrupt && !turnId.isEmpty then
      let p : JVal := .obj [("threadId", .str threadId), ("turnId", .str turnId)]
      .inr (sendWsJsonMachine wsFd (mkRpcReqJson 9001 "turn/interrupt" p))
    else .inl true
  ).bind fun _ =>
    (PosixMachine.doneOr (A := Bool) <|
      if !threadId.isEmpty then
        let p : JVal := .obj [("threadId", .str threadId)]
        .inr (sendWsJsonMachine wsFd (mkRpcReqJson 9002 "thread/unsubscribe" p))
      else .inl true
    ).bind fun _ =>
      (sendWsFrameMachine wsFd 0x08 ByteArray.empty).bind fun _ =>
        PosixMachine.ofFree (A := Unit) do
          if !threadId.isEmpty then
            let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none kvPath false))).toSys hFsA
          let _ ← FreeSys.call (PolyOp.release (.fd wsFd)).toSys hIoA
          if let some efd := eventsFd? then
            let _ ← FreeSys.call (PolyOp.release (.fd efd)).toSys hIoA
          return ()

private def streamTurnEventsMachine (req : CodexSessionReq) (threadId initTurnId : String)
    (wsSt0 : WsConnState) (eventsFd? : Option Fd) :=
  let initTS : TurnStreamState := { wsSt := wsSt0, turnId := initTurnId }
  loopMachA initTS fun ts =>
    (recvWsMessageMachine ts.wsSt req.monitorParentFd?).bind fun rOut =>
      PosixMachine.doneOr (A := TurnStreamState ⊕ (Except Bytes CodexTurnResult × String)) <|
        match rOut with
        | .parentDisconnected =>
          .inl (.inr (.error (utf8Bytes "PARENT_DISCONNECTED"), ts.turnId))
        | .closed =>
          let fallbackTxt :=
            if !ts.completedMsg.isEmpty then ts.completedMsg else baToString ts.deltaAcc
          if !fallbackTxt.isEmpty then
            .inl (.inr (.ok { exitCode := 1, threadId := threadId, lastAgentText := fallbackTxt,
                              errorMsg := "WS_CLOSED_BEFORE_TURN_COMPLETED" }, ts.turnId))
          else
            .inl (.inr (.error (utf8Bytes "WS_CLOSED_BEFORE_TURN_COMPLETED"), ts.turnId))
        | .err e =>
          .inl (.inr (.error e, ts.turnId))
        | .textMsg pay wsNext =>
          .inr <|
            (appendEventLineMachine eventsFd? pay).bind fun () =>
              PosixMachine.doneOr (A := TurnStreamState ⊕ (Except Bytes CodexTurnResult × String)) <|
                let ts1 : TurnStreamState := { ts with wsSt := wsNext }
                match parseJsonBA pay with
                | none => .inl (.inl ts1)
                | some j =>
                  let methodStr : String :=
                    match jGet j "method" with | some (.str m) => m | _ => ""
                  let params := (jGet j "params").getD (.obj [])
                  if methodStr == "turn/started" then
                    let tid :=
                      match jGet params "turn" >>= (fun t => jGet t "id") with
                      | some (.str s) => if s.isEmpty then ts1.turnId else s
                      | _             => ts1.turnId
                    .inl (.inl { ts1 with turnId := tid })
                  else if methodStr == "item/agentMessage/delta" then
                    let d : String :=
                      match jGet params "delta" with | some (.str s) => s | _ => ""
                    .inl (.inl { ts1 with deltaAcc := ts1.deltaAcc ++ d.toUTF8 })
                  else if methodStr == "item/completed" then
                    let item := (jGet params "item").getD (.obj [])
                    match jGet item "type", jGet item "text" with
                    | some (.str "agentMessage"), some (.str txt) =>
                      if !txt.isEmpty then
                        .inl (.inl { ts1 with completedMsg := txt, deltaAcc := ByteArray.empty })
                      else
                        .inl (.inl ts1)
                    | _, _ => .inl (.inl ts1)
                  else if methodStr == "turn/completed" then
                    let evThread : String :=
                      match jGet params "threadId" with | some (.str s) => s | _ => threadId
                    if !evThread.isEmpty && evThread != threadId then
                      .inl (.inl ts1)
                    else
                      let turnObj := (jGet params "turn").getD (.obj [])
                      let statusStr : String :=
                        match jGet turnObj "status" with | some (.str s) => s | _ => "completed"
                      let itemsTxt? : Option String :=
                        match jGet turnObj "items" with
                        | some (.arr xs) => extractLastAgentTextFromItems xs
                        | _              => none
                      let finalTxt : String :=
                        if !ts1.completedMsg.isEmpty then ts1.completedMsg
                        else match itemsTxt? with
                          | some t => t
                          | none   => baToString ts1.deltaAcc
                      let errMsg : String :=
                        match jGet turnObj "error" >>= (fun e => jGet e "message") with
                        | some (.str s) => s
                        | _             => ""
                      let rc : Nat :=
                        if statusStr == "completed" then 0
                        else if statusStr == "interrupted" then 130
                        else 1
                      .inl (.inr (.ok {
                        exitCode      := rc
                        threadId      := threadId
                        lastAgentText := finalTxt
                        interrupted   := (statusStr == "interrupted")
                        errorMsg      := errMsg
                      }, ts1.turnId))
                  else
                    -- Decline any unexpected server-to-client JSON-RPC request so turn never stalls
                    match jGet j "id" with
                    | some srvId =>
                      if !methodStr.isEmpty then
                        let errRep := mkErrorReplyBodyBA (jIdRawBA srvId) (-32601)
                          "Unsupported client request in headless Lojita node".toUTF8
                        .inr <|
                          (sendWsFrameMachine wsNext.wsFd 0x01 errRep).map fun _ =>
                            Sum.inl ts1
                      else
                        .inl (.inl ts1)
                    | none =>
                      .inl (.inl ts1)

/-- Execute a single node turn as an isolated `threadId` session over the workspace's single
    shared `codex app-server` instance (`0` per-node `codex` process spawns). -/
def runCodexSessionTurnMachine (req : CodexSessionReq) :=
  (connectSingletonAppServerMachine req.workspace req.codexHome req.codexBin
    req.appSockPath req.cleanCatPath req.monitorParentFd?).bind fun connRes =>
    PosixMachine.doneOr (A := Except Bytes CodexTurnResult) <|
      match connRes with
      | .error e => .inl (.error e)
      | .ok wsFd =>
        .inr <|
          (PosixMachine.ofFree (A := Option Fd) do
            let wFlags : OpenFlags := { access := .writeOnly, create := true, trunc := true, cloexec := true }
            match ← FreeSys.call (PolyOp.acquire (.openFile none req.eventsJsonlPath wFlags 0o644)).toSys hFsA with
            | .ok efd => return some efd
            | _       => return none
          ).bind fun eventsFd? =>
            (wsUpgradeHandshakeMachine wsFd).bind fun hsRes =>
              eitherMachine <|
                match hsRes with
                | .error e =>
                  .inl <|
                    (cleanupSessionAndCloseMachine wsFd eventsFd? req.sessionRegistryDir "" "" false).map
                      fun () => .error e
                | .ok initRb =>
                  let st0 : WsConnState := { wsFd := wsFd, rb := initRb }
                  let initParams : JVal := .obj [
                    ("clientInfo", .obj [
                      ("name", .str "lojita-codex-mux"),
                      ("title", .str "Lojita Codex Session Multiplexer"),
                      ("version", .str "1.0.0")
                    ]),
                    ("capabilities", .null)
                  ]
                  .inr <|
                    (wsRpcCallMachine st0 eventsFd? req.monitorParentFd? 1 "initialize" initParams).bind fun initRes =>
                      eitherMachine <|
                        match initRes with
                        | .error e =>
                          .inl <|
                            (cleanupSessionAndCloseMachine wsFd eventsFd? req.sessionRegistryDir "" "" false).map
                              fun () => .error e
                        | .ok (_, st1) =>
                          .inr <|
                            (sendWsJsonMachine wsFd (mkRpcNotifJson "initialized" (.obj []))).bind fun _ =>
                              (openOrResumeThreadMachine req st1 eventsFd?).bind fun thRes =>
                                eitherMachine <|
                                  match thRes with
                                  | .error e =>
                                    .inl <|
                                      (cleanupSessionAndCloseMachine wsFd eventsFd? req.sessionRegistryDir "" "" false).map
                                        fun () => .error e
                                  | .ok (threadId, st2) =>
                                    let kvPath := sessionKvFilePath req.sessionRegistryDir threadId
                                    let kvPay := buildSessionKvPayloadBA req
                                    .inr <|
                                      (writeFileAtomicMachineBA kvPath kvPay).bind fun kvRes =>
                                        eitherMachine <|
                                          match kvRes with
                                          | .error _ =>
                                            .inl <|
                                              (cleanupSessionAndCloseMachine wsFd eventsFd? req.sessionRegistryDir threadId "" false).map
                                                fun () => .error (utf8Bytes "WRITE_SESSION_KV_FAILED")
                                          | .ok () =>
                                            .inr <|
                                              (wsRpcCallMachine st2 eventsFd? req.monitorParentFd? 4 "turn/start"
                                                (buildTurnStartParams req threadId)).bind fun turnStartRes =>
                                                eitherMachine <|
                                                  match turnStartRes with
                                                  | .error e =>
                                                    .inl <|
                                                      (cleanupSessionAndCloseMachine wsFd eventsFd? req.sessionRegistryDir threadId "" true).map
                                                        fun () => .error e
                                                  | .ok (turnResObj, st3) =>
                                                    let initTurnId : String :=
                                                      match jGet turnResObj "turn" >>= (fun t => jGet t "id") with
                                                      | some (.str tid) => tid
                                                      | _               => ""
                                                    .inr <|
                                                      (streamTurnEventsMachine req threadId initTurnId st3 eventsFd?).bind
                                                        fun (turnOut, finalTurnId) =>
                                                          let needInterrupt :=
                                                            match turnOut with
                                                            | .error e => e == utf8Bytes "PARENT_DISCONNECTED"
                                                            | .ok _    => false
                                                          (cleanupSessionAndCloseMachine wsFd eventsFd?
                                                            req.sessionRegistryDir threadId finalTurnId needInterrupt).bind fun () =>
                                                            PosixMachine.doneOr (A := Except Bytes CodexTurnResult) <|
                                                              match turnOut with
                                                              | .error e => .inl (.error e)
                                                              | .ok tr =>
                                                                .inr <|
                                                                  (writeFileBytesMachineBA req.lastMsgPath tr.lastAgentText.toUTF8 0o644).map
                                                                    fun _ => .ok tr

end LojitaSys.Chassis.CodexAppClient

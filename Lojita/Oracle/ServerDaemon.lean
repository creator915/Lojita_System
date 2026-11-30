import LojitaCtx.Oracle.PosixFunctor
import Lojita.Kernel.Driver
import Lojita.Store.TreeCAS
import Lojita.Runtime.WorldRunner

namespace Lojita.Oracle
open System LojitaCtx.Posix LojitaCtx.Oracle Lojita.Kernel Lojita.Store.TreeCAS

/-!
# Root Meta-Layer `Driver Server` Daemon (`Lojita.Oracle.ServerDaemon`)

Implements the resident root verification & verified-compilation server (`lojita-kerneld`):
1. Preloads `Init + Std + LojitaCtx` **once** at startup (`Driver.preload`);
2. Services all 6 `KernelOp` requests (`checkClosed`, `checkGlue`, `satisfies`, `checkRefute`,
   `buildExe`, `verifyExeSeal`) with bounded draft cache (`ScratchParseCache`) and monotonic
   `SealLedger` (`SoundKernelLedger`);
3. Listens on a local `AF_UNIX` `SOCK_STREAM` socket, servicing arbitrarily many concurrent
   and sequential client OS processes;
4. Cannot be shut down by any message on the `AF_UNIX` socket (zero `stop` opcode; client
   `EOF` only closes that client's connection descriptor). Only the outer Meta-Layer host
   supervisor holds the out-of-band lifecycle scope.
-/

private def strToBytes (s : String) : Bytes := s.toUTF8.data.toList
private def bytesToStr (bs : Bytes) : String := String.fromUTF8Lossy bs.toByteArray

private def hexDigest (b : ByteArray) : String := Id.run do
  let chars := "0123456789abcdef".toUTF8
  let mut out := ByteArray.emptyWithCapacity 64
  for x in b do
    out := (out.push chars[x.toNat / 16]!).push chars[x.toNat % 16]!
  return String.fromUTF8! out

private def parseHexDigest (s : String) : IO ByteArray := do
  let b := s.toUTF8
  unless b.size == 64 do throw (IO.userError "TreeCAS: invalid 64-hex SHA-256 digest")
  let mut out := ByteArray.emptyWithCapacity 32
  for j in [:32] do
    let nibble (c : UInt8) : IO Nat := do
      if c >= 48 && c <= 57 then return c.toNat - 48
      if c >= 97 && c <= 102 then return c.toNat - 87
      throw (IO.userError "TreeCAS: non-hex digit in SHA-256")
    let hi ← nibble b[2 * j]!
    let lo ← nibble b[2 * j + 1]!
    out := out.push (hi * 16 + lo).toUInt8
  return out

/-- Store raw bytes as an immutable `0444` `TreeCAS` blob (`kind = 'b' = 98`) and return its 64-hex SHA-256. -/
def putCasBlob (store : FilePath) (data : ByteArray) : IO String := do
  let fd ← Native.openDir store.toString true
  try
    let digest ← Native.putObject fd 98 data
    Native.syncStore fd
    return hexDigest digest
  finally
    Native.closeDir fd

/-- Read and SHA-256-verify an immutable `TreeCAS` blob (`kind = 'b' = 98`) by its 64-hex digest. -/
def getCasBlob (store : FilePath) (shaHex : String) : IO ByteArray := do
  let digest ← parseHexDigest shaHex
  let fd ← Native.openDir store.toString false
  try
    Native.getObject fd 98 digest
  finally
    Native.closeDir fd

/-- Bounded FIFO cache for parsed inline draft modules so long-running `Driver Server`
    sessions never accumulate unbounded draft ASTs. -/
structure ScratchParseCache where
  capacity : Nat := 128
  order    : Array Bytes := #[]
  entries  : Std.HashMap ByteArray LeanMod := {}

def ScratchParseCache.lookupOrInsert (c : ScratchParseCache) (raw : Bytes) (m : LeanMod) :
    ScratchParseCache :=
  let key := raw.toByteArray
  if c.entries.contains key then c
  else
    let (order', entries') :=
      if c.order.size >= c.capacity && !c.order.isEmpty then
        let oldest := c.order[0]!
        (c.order.extract 1 c.order.size, c.entries.erase oldest.toByteArray)
      else
        (c.order, c.entries)
    { c with order := order'.push raw, entries := entries'.insert key m }

structure ServerStats where
  acceptedConns : Nat := 0
  handledCalls  : Nat := 0
  deriving Repr, DecidableEq, Inhabited

/-- Root Meta-Layer `Driver Server` state. -/
structure KernelServerHost where
  casStore     : FilePath
  ledger       : Std.Mutex SealLedger
  scratchCache : Std.Mutex ScratchParseCache
  stats        : Std.Mutex ServerStats

/-- Boot and preload the resident Lean 4 Kernel (`Init + Std + LojitaCtx`) once. -/
def mkKernelServerHost (casStore : FilePath)
    (libPath : FilePath := ".lake/build/lib/lean")
    (scratchCap : Nat := 128) : IO KernelServerHost := do
  preload libPath
  IO.FS.createDirAll casStore
  return {
    casStore
    ledger       := ← Std.Mutex.new {}
    scratchCache := ← Std.Mutex.new { capacity := scratchCap }
    stats        := ← Std.Mutex.new {}
  }

private def parseQNameDot (s : String) : Except String QName := do
  let segs := s.splitOn "."
  if segs.isEmpty || segs.any String.isEmpty then
    throw s!"INVALID_QNAME: {s}"
  return ⟨segs⟩

private def resolveModRef (host : KernelServerHost) (r : ModRef) : IO (LeanMod × String) := do
  match r with
  | .inline raw =>
    let key := raw.toByteArray
    let cached? ← host.scratchCache.atomically do return (← get).entries[key]?
    let mod ← match cached? with
      | some m => pure m
      | none =>
        let some text := String.fromUTF8? key
          | throw (IO.userError "INVALID_UTF8_MODULE")
        let m ← IO.ofExcept (parseLeanMod text)
        host.scratchCache.atomically <| modify (·.lookupOrInsert raw m)
        pure m
    let canonicalBytes := (renderLeanMod mod).toUTF8
    let sha ← putCasBlob host.casStore canonicalBytes
    return (mod, sha)
  | .casBlob shaBytes =>
    let sha := bytesToStr shaBytes
    let raw ← getCasBlob host.casStore sha
    let some text := String.fromUTF8? raw
      | throw (IO.userError s!"CORRUPT_CAS_MODULE_UTF8: {sha}")
    let mod ← IO.ofExcept (parseLeanMod text)
    return (mod, sha)

private def guardKernel {P : Type} (act : IO (Except Bytes P)) : IO (Except Bytes P) :=
  try act catch e => return .error (strToBytes (toString e))

/-- Concrete 1-step Mealy transition of the root `Driver Server`, satisfying `SoundKernelLedger`. -/
def evalKernelOp (host : KernelServerHost) : (op : KernelOp) → IO (KernelSig.Ret op)
  | .checkClosed depsRef modRef => guardKernel do
      let deps ← depsRef.mapM (fun d => Prod.fst <$> resolveModRef host d)
      let (mod, sha) ← resolveModRef host modRef
      discard <| checkClosedModule deps mod
      let cSeal : ClosedSeal := ⟨strToBytes sha, strToBytes mod.modName.dotName⟩
      host.ledger.atomically <| modify fun L =>
        if L.mintedClosed.contains cSeal then L else { L with mintedClosed := cSeal :: L.mintedClosed }
      return .ok cSeal

  | .checkGlue depsRef stubsRef modRef isSpec => guardKernel do
      let deps  ← depsRef.mapM (fun d => Prod.fst <$> resolveModRef host d)
      let stubs ← stubsRef.mapM (fun d => Prod.fst <$> resolveModRef host d)
      let (mod, sha) ← resolveModRef host modRef
      let snap ← checkConditionalGlue deps stubs mod isSpec
      let pending := snap.axioms.toList.filter (!trustedBaseAxioms.contains ·)
        |>.map (strToBytes ∘ toString)
      return .ok ⟨strToBytes sha, pending⟩

  | .satisfies depsRef stubsRef specRef implRef sub => guardKernel do
      let deps  ← depsRef.mapM (fun d => Prod.fst <$> resolveModRef host d)
      let stubs ← stubsRef.mapM (fun d => Prod.fst <$> resolveModRef host d)
      let (spec, specSha) ← resolveModRef host specRef
      let (impl, implSha) ← resolveModRef host implRef
      let mode : SatisfactionMode := if sub then .subspec else .closedImplOK
      satisfies spec impl deps mode stubs
      let sSeal : SatSeal := ⟨strToBytes specSha, strToBytes implSha, sub⟩
      host.ledger.atomically <| modify fun L =>
        if L.mintedSat.contains sSeal then L else { L with mintedSat := sSeal :: L.mintedSat }
      return .ok sSeal

  | .checkRefute depsRef specRef witRef => guardKernel do
      let deps ← depsRef.mapM (fun d => Prod.fst <$> resolveModRef host d)
      let (spec, specSha) ← resolveModRef host specRef
      let (wit, _)        ← resolveModRef host witRef
      let snap ← checkRefutation deps (stubOf spec) wit
      let culprits := snap.axioms.toList.filter (!trustedBaseAxioms.contains ·)
        |>.map (strToBytes ∘ toString)
      return .ok ⟨strToBytes specSha, culprits⟩

  | .buildExe depsRef entryBytes => guardKernel do
      let deps ← depsRef.mapM (fun d => Prod.fst <$> resolveModRef host d)
      let entryQ ← IO.ofExcept (parseQNameDot (bytesToStr entryBytes))
      let binHash ← IO.FS.withTempDir fun dir => do
        let outBin := dir / "verified-exe"
        compileVerifiedExe deps entryQ outBin
        let elfBytes ← IO.FS.readBinFile outBin
        putCasBlob host.casStore elfBytes
      let eSeal : ExeSeal := ⟨strToBytes binHash, entryBytes⟩
      host.ledger.atomically <| modify fun L =>
        if L.mintedExes.contains eSeal then L else { L with mintedExes := eSeal :: L.mintedExes }
      return .ok eSeal

  | .verifyExeSeal cand => guardKernel do
      let isMinted ← host.ledger.atomically do return (← get).mintedExes.contains cand
      return .ok isMinted

/-- Dispatch one raw unframed wire request byte buffer into an unframed wire reply buffer. -/
def dispatchRawKernelReq (host : KernelServerHost) (rawReq : Bytes) : IO Bytes := do
  host.stats.atomically <| modify fun s => { s with handledCalls := s.handledCalls + 1 }
  let some op := decodeKernelOp rawReq
    | return encodeKernelReply .closed (.error (strToBytes "KERNEL_IPC_MALFORMED_REQUEST"))
  let reply ← evalKernelOp host op
  return encodeKernelReply op.retKind reply

private def readExactFd (fd : Fd) (need : Nat) : IO (Option Bytes) := do
  let mut acc : ByteArray := ByteArray.emptyWithCapacity need
  while acc.size < need do
    match ← Runtime.WorldRunner.perform [] (.read fd (need - acc.size)) with
    | .ok (chunk : ByteArray) =>
      if chunk.isEmpty then return none
      acc := acc ++ chunk
    | .err .EINTR => pure ()
    | _ => return none
  return some acc.data.toList

private def writeAllFd (fd : Fd) (bs : Bytes) : IO Bool := do
  let arr := bs.toByteArray
  let mut off := 0
  while off < arr.size do
    let slice := arr.extract off arr.size
    match ← Runtime.WorldRunner.perform [] (.write fd slice) with
    | .ok (n : Nat) =>
      if n == 0 then return false
      off := off + n
    | .err .EINTR => pure ()
    | _ => return false
  return true

/-- Service one accepted `AF_UNIX` client connection until client `EOF` (`close`).
    Client disconnect or malformed frames close ONLY `clientFd`; `Driver Server` stays alive! -/
def serveClientConn (host : KernelServerHost) (clientFd : Fd) : IO Unit := do
  try
    repeat
      let some hdr ← readExactFd clientFd 4 | break
      let some (len, _) := readU32be hdr | break
      if len > maxWireFrameBytes then break
      let some reqBytes ← readExactFd clientFd len | break
      let repPayload ← dispatchRawKernelReq host reqBytes
      let ok ← writeAllFd clientFd (packChunk repPayload)
      unless ok do break
  finally
    discard <| Runtime.WorldRunner.perform [] (.close clientFd)

/-- Run the resident `AF_UNIX` `SOCK_STREAM` `Driver Server` across the lifetime of `body`.
    Services arbitrarily many concurrent & sequential client processes; only torn down
    when the outer Meta-Layer `body` exits! -/
def withKernelServerDaemon {A : Type} (host : KernelServerHost) (sockPath : FilePath)
    (body : FilePath → IO A) : IO A := do
  if ← sockPath.pathExists then IO.FS.removeFile sockPath
  let .ok (listenFd : Fd) ← Runtime.WorldRunner.perform [] (.socketEx true false false true)
    | throw (IO.userError "lojita-kerneld: socketEx failed")
  let stopFlag ← IO.mkRef false
  let clientTasks ← Std.Mutex.new (#[] : Array (Task (Except IO.Error Unit)))
  try
    let sockBytes := strToBytes sockPath.toString
    let .ok () ← Runtime.WorldRunner.perform [] (.bindSock listenFd (.unix sockBytes))
      | throw (IO.userError s!"lojita-kerneld: bindSock failed on {sockPath}")
    let .ok () ← Runtime.WorldRunner.perform [] (.listenSock listenFd 64)
      | throw (IO.userError "lojita-kerneld: listenSock failed")
    let acceptLoop ← IO.asTask (prio := .dedicated) do
      while !(← stopFlag.get) do
        match ← Runtime.WorldRunner.perform [] (.ppoll [⟨listenFd, 1⟩] (some 25) false) with
        | .ok ([revents] : List Nat) =>
          if revents &&& 1 != 0 then
            if let .ok (cfd : Fd) ← Runtime.WorldRunner.perform [] (.acceptSock listenFd false true) then
              host.stats.atomically <| modify fun s => { s with acceptedConns := s.acceptedConns + 1 }
              let t ← IO.asTask (prio := .dedicated) (serveClientConn host cfd)
              clientTasks.atomically <| modify (·.push t)
        | _ => pure ()
    try
      body sockPath
    finally
      stopFlag.set true
      discard <| IO.wait acceptLoop
      let tasks ← clientTasks.atomically get
      for t in tasks do
        discard <| IO.wait t
  finally
    discard <| Runtime.WorldRunner.perform [] (.close listenFd)
    if ← sockPath.pathExists then try IO.FS.removeFile sockPath catch _ => pure ()

/-- Run `lojita-kerneld` indefinitely as the workspace's permanent root `Driver Server`.
    Does not accumulate finished `Task` handles, so memory stays flat across arbitrarily many
    client sessions. -/
def runKernelServerForever (host : KernelServerHost) (sockPath : FilePath)
    (pidFile? : Option FilePath := none) : IO UInt32 := do
  if let some p := sockPath.parent then IO.FS.createDirAll p
  if ← sockPath.pathExists then IO.FS.removeFile sockPath
  let .ok (listenFd : Fd) ← Runtime.WorldRunner.perform [] (.socketEx true false false true)
    | throw (IO.userError "lojita-kerneld: socketEx failed")
  try
    let sockBytes := strToBytes sockPath.toString
    let .ok () ← Runtime.WorldRunner.perform [] (.bindSock listenFd (.unix sockBytes))
      | throw (IO.userError s!"lojita-kerneld: bindSock failed on {sockPath}")
    let .ok () ← Runtime.WorldRunner.perform [] (.listenSock listenFd 128)
      | throw (IO.userError "lojita-kerneld: listenSock failed")
    let pid ← IO.Process.getPID
    if let some pf := pidFile? then
      if let some p := pf.parent then IO.FS.createDirAll p
      IO.FS.writeFile pf s!"{pid}\n"
    IO.println s!"[lojita-kerneld] READY pid={pid} sock={sockPath} cas={host.casStore}"
    (← IO.getStdout).flush
    repeat
      match ← Runtime.WorldRunner.perform [] (.ppoll [⟨listenFd, 1⟩] (some 250) false) with
      | .ok ([revents] : List Nat) =>
        if revents &&& 1 != 0 then
          if let .ok (cfd : Fd) ← Runtime.WorldRunner.perform [] (.acceptSock listenFd false true) then
            host.stats.atomically <| modify fun s => { s with acceptedConns := s.acceptedConns + 1 }
            discard <| IO.asTask (prio := .dedicated) (serveClientConn host cfd)
      | _ => pure ()
    return 0
  finally
    discard <| Runtime.WorldRunner.perform [] (.close listenFd)

end Lojita.Oracle

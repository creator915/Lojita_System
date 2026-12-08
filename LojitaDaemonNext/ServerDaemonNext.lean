import LojitaCtx.Oracle.PosixFunctor
import LojitaDaemonNext.DriverNext
import Lojita.Store.TreeCAS
import Lojita.Runtime.WorldRunner

namespace LojitaDaemonNext.ServerDaemonNext
open System LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle Lojita.Kernel Lojita.Store.TreeCAS
open LojitaDaemonNext.Kernel LojitaDaemonNext.DriverNext

private def strToBytes (s : String) : Bytes := s.toUTF8.data.toList
private def bytesToStr (bs : Bytes) : String := String.fromUTF8Lossy bs.toByteArray
private theorem hIoCore : .fdIoCap ∈ CoreCaps := List.Mem.head _

private def runFreeSysIO {A : Type} : FreeSys CoreCaps A → IO A
  | .pure v => return v
  | .step op _ next => do runFreeSysIO (next (← Lojita.Runtime.WorldRunner.perform [] op))

private partial def runPosixMachineIO {S A : Type} (m : PosixMachine CoreCaps S A) : IO A :=
  let rec go (st : S) : IO A := do
    match ← runFreeSysIO (m.step st) with
    | .inl st' => go st'
    | .inr res => return res
  go m.init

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

def putCasBlob (store : FilePath) (data : ByteArray) : IO String := do
  let fd ← Native.openDir store.toString true
  try
    let digest ← Native.putObject fd 98 data
    Native.syncStore fd
    return hexDigest digest
  finally
    Native.closeDir fd

def getCasBlob (store : FilePath) (shaHex : String) : IO ByteArray := do
  let digest ← parseHexDigest shaHex
  let fd ← Native.openDir store.toString false
  try
    Native.getObject fd 98 digest
  finally
    Native.closeDir fd

structure ScratchParseCache where
  capacity : Nat := 32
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

structure KernelServerHost where
  casStore     : FilePath
  ledger       : Std.Mutex SealLedger
  scratchCache : Std.Mutex ScratchParseCache

def mkKernelServerHost (casStore : FilePath)
    (libPath : FilePath := ".lake/build/lib/lean")
    (scratchCap : Nat := 32) : IO KernelServerHost := do
  DriverNext.preload libPath
  IO.FS.createDirAll casStore
  return {
    casStore
    ledger       := ← Std.Mutex.new {}
    scratchCache := ← Std.Mutex.new { capacity := scratchCap }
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

def evalKernelOp (host : KernelServerHost) : (op : KernelOp) → IO (KernelSig.Ret op)
  | .checkModule depsRef modRef => guardKernel do
      let deps ← depsRef.mapM (fun d => Prod.fst <$> resolveModRef host d)
      let (mod, sha) ← resolveModRef host modRef
      discard <| DriverNext.checkModule deps mod
      let mSeal : ModSeal := ⟨strToBytes sha, strToBytes mod.modName.dotName⟩
      host.ledger.atomically <| modify fun L =>
        if L.mintedMods.contains mSeal then L else { L with mintedMods := mSeal :: L.mintedMods }
      return .ok mSeal

  | .buildExe depsRef entryBytes => guardKernel do
      let deps ← depsRef.mapM (fun d => Prod.fst <$> resolveModRef host d)
      let entryQ ← IO.ofExcept (parseQNameDot (bytesToStr entryBytes))
      let binHash ← IO.FS.withTempDir fun dir => do
        let outBin := dir / "verified-exe"
        DriverNext.compileVerifiedExe deps entryQ outBin
        let elfBytes ← IO.FS.readBinFile outBin
        putCasBlob host.casStore elfBytes
      let eSeal : ExeSeal := ⟨strToBytes binHash, entryBytes⟩
      host.ledger.atomically <| modify fun L =>
        if L.mintedExes.contains eSeal then L else { L with mintedExes := eSeal :: L.mintedExes }
      return .ok eSeal

  | .verifyExeSeal cand => guardKernel do
      let isMinted ← host.ledger.atomically do return (← get).mintedExes.contains cand
      return .ok isMinted

  | .evalFast depsRef modRef declBytes => guardKernel do
      let deps ← depsRef.mapM (fun d => Prod.fst <$> resolveModRef host d)
      let (mod, _) ← resolveModRef host modRef
      let declQ ← IO.ofExcept (parseQNameDot (bytesToStr declBytes))
      let (eng, val) ← DriverNext.evalFastDecl deps mod declQ
      return .ok ⟨strToBytes eng, strToBytes val⟩

def dispatchRawKernelReq (host : KernelServerHost) (rawReq : Bytes) : IO Bytes := do
  let some op := decodeKernelOp rawReq
    | return wireMalformedReqErr
  let reply ← evalKernelOp host op
  return encodeKernelReply op.retKind reply

def serveClientConn (host : KernelServerHost) (clientFd : Fd) : IO Unit := do
  try
    let mut rdr : BufReader := { fd := clientFd }
    repeat
      let (reqOpt, rdr') ← runPosixMachineIO (recvWireFrameMachine hIoCore rdr)
      rdr := rdr'
      let some reqBytes := reqOpt | break
      let repPayload ← dispatchRawKernelReq host reqBytes
      let ok ← runPosixMachineIO (sendWireFrameMachine hIoCore clientFd repPayload)
      unless ok do break
  finally
    discard <| Lojita.Runtime.WorldRunner.perform [] (.close clientFd)

def runKernelServerForever (host : KernelServerHost) (sockPath : FilePath)
    (pidFile? : Option FilePath := none) : IO UInt32 := do
  if let some p := sockPath.parent then IO.FS.createDirAll p
  if ← sockPath.pathExists then IO.FS.removeFile sockPath
  let .ok (listenFd : Fd) ← Lojita.Runtime.WorldRunner.perform [] (.socketEx true false false true)
    | throw (IO.userError "lojita-kerneld-next: socketEx failed")
  try
    let sockBytes := strToBytes sockPath.toString
    let .ok () ← Lojita.Runtime.WorldRunner.perform [] (.bindSock listenFd (.unix sockBytes))
      | throw (IO.userError s!"lojita-kerneld-next: bindSock failed on {sockPath}")
    let .ok () ← Lojita.Runtime.WorldRunner.perform [] (.listenSock listenFd 128)
      | throw (IO.userError "lojita-kerneld-next: listenSock failed")
    let pid ← IO.Process.getPID
    if let some pf := pidFile? then
      if let some p := pf.parent then IO.FS.createDirAll p
      IO.FS.writeFile pf s!"{pid}\n"
    IO.println s!"[lojita-kerneld-next] READY pid={pid} sock={sockPath} cas={host.casStore}"
    (← IO.getStdout).flush
    repeat
      match ← Lojita.Runtime.WorldRunner.perform [] (.ppoll [⟨listenFd, 1⟩] (some 250) false) with
      | .ok ([revents] : List Nat) =>
        if revents &&& 1 != 0 then
          if let .ok (cfd : Fd) ← Lojita.Runtime.WorldRunner.perform [] (.acceptSock listenFd false true) then
            discard <| IO.asTask (prio := .dedicated) (serveClientConn host cfd)
      | _ => pure ()
    return 0
  finally
    discard <| Lojita.Runtime.WorldRunner.perform [] (.close listenFd)

end LojitaDaemonNext.ServerDaemonNext

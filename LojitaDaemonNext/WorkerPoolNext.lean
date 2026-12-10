import LojitaCtx.Oracle.PosixFunctor
import LojitaDaemonNext.ServerDaemonNext

namespace LojitaDaemonNext.WorkerPoolNext
open System LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle Lojita.Kernel
open LojitaDaemonNext.Kernel LojitaDaemonNext.ServerDaemonNext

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

structure PoolConfig where
  numWorkers     : Nat := 8
  cgroupRoot     : FilePath := "/sys/fs/cgroup/lojita-sandbox/workers"
  workerMemMax   : String := "12884901888" -- 12 GiB hard ceiling per worker
  workerSwapMax  : String := "0"           -- ZERO swap: instant cgroup OOM kill, zero host thrashing
  workerCpuMax   : String := "400000 100000" -- 4 vCPU per worker
  workerPidsMax  : String := "256"

def readPoolConfig : IO PoolConfig := do
  let envOr (k d : String) : IO String := do
    match ← IO.getEnv k with
    | some s =>
      let t := s.trimAscii.toString
      return if t.isEmpty then d else t
    | none => return d
  let workersStr ← envOr "LOJITA_WORKERS" "8"
  let numWorkers := workersStr.toNat?.getD 8
  let cgroupRoot := FilePath.mk (← envOr "LOJITA_WORKER_CGROUP_ROOT" "/sys/fs/cgroup/lojita-sandbox/workers")
  let workerMemMax ← envOr "LOJITA_WORKER_MEM_MAX" "12884901888"
  let workerSwapMax ← envOr "LOJITA_WORKER_SWAP_MAX" "0"
  let workerCpuMax ← envOr "LOJITA_WORKER_CPU_MAX" "400000 100000"
  let workerPidsMax ← envOr "LOJITA_WORKER_PIDS_MAX" "256"
  return { numWorkers, cgroupRoot, workerMemMax, workerSwapMax, workerCpuMax, workerPidsMax }

private def tryWriteFile (p : FilePath) (content : String) : IO Bool := do
  try
    IO.FS.writeFile p content
    return true
  catch _ =>
    return false

private def ensureCgroupRoot (cfg : PoolConfig) : IO Bool := do
  try
    if let some parent := cfg.cgroupRoot.parent then
      if parent.toString != "/sys/fs/cgroup" && parent.toString != "/" then
        IO.FS.createDirAll parent
        discard <| tryWriteFile (parent / "memory.max") "137438953472\n"
        discard <| tryWriteFile (parent / "memory.swap.max") "0\n"
        discard <| tryWriteFile (parent / "pids.max") "4096\n"
        discard <| tryWriteFile (parent / "cgroup.subtree_control") "+memory +cpu +pids\n"
    IO.FS.createDirAll cfg.cgroupRoot
    discard <| tryWriteFile (cfg.cgroupRoot / "memory.max") "103079215104\n"
    discard <| tryWriteFile (cfg.cgroupRoot / "memory.swap.max") "0\n"
    discard <| tryWriteFile (cfg.cgroupRoot / "pids.max") "2048\n"
    discard <| tryWriteFile (cfg.cgroupRoot / "cgroup.subtree_control") "+memory +cpu +pids\n"
    return true
  catch _ =>
    return false

private def setupWorkerCgroup (cfg : PoolConfig) (idx : Nat) : IO (Option FilePath) := do
  let cgDir := cfg.cgroupRoot / s!"worker-{idx}"
  try
    IO.FS.createDirAll cgDir
    -- Kill any stragglers left over from a previous coordinator crash
    discard <| tryWriteFile (cgDir / "cgroup.kill") "1\n"
    let okMem ← tryWriteFile (cgDir / "memory.max") s!"{cfg.workerMemMax}\n"
    let okSwap ← tryWriteFile (cgDir / "memory.swap.max") s!"{cfg.workerSwapMax}\n"
    discard <| tryWriteFile (cgDir / "pids.max") s!"{cfg.workerPidsMax}\n"
    if cfg.workerCpuMax != "max" then
      discard <| tryWriteFile (cgDir / "cpu.max") s!"{cfg.workerCpuMax}\n"
    if okMem && okSwap then
      return some cgDir
    else
      return none
  catch _ =>
    return none

private def readCgroupOomKills (cgDir? : Option FilePath) : IO Nat := do
  let some cgDir := cgDir? | return 0
  try
    let text ← IO.FS.readFile (cgDir / "memory.events")
    for line in text.splitOn "\n" do
      let toks := (line.trimAscii.toString.splitOn " ").filter (!·.isEmpty)
      if toks[0]? == some "oom_kill" then
        if let some n := (toks[1]?.getD "0").toNat? then
          return n
    return 0
  catch _ =>
    return 0

private def killWorkerCgroup (cgDir? : Option FilePath) : IO Unit := do
  if let some cgDir := cgDir? then
    discard <| tryWriteFile (cgDir / "cgroup.kill") "1\n"

private structure WorkerProc where
  child? : Option (IO.Process.Child { stdin := .null, stdout := .inherit, stderr := .inherit }) := none
  pid    : UInt32 := 0
  cgDir? : Option FilePath := none

private structure WorkerSlot where
  idx      : Nat
  sockPath : FilePath
  busy     : IO.Ref Bool
  lock     : Std.Mutex WorkerProc

private def waitSockReady (sockPath : FilePath) (maxWaitMs : Nat := 30000) : IO Bool := do
  let sockBytes := strToBytes sockPath.toString
  let mut waited := 0
  while waited < maxWaitMs do
    if ← sockPath.pathExists then
      match ← Lojita.Runtime.WorldRunner.perform [] (.socketEx true false false true) with
      | .ok (fd : Fd) =>
        let ok ← match ← Lojita.Runtime.WorldRunner.perform [] (.connectSock fd (.unix sockBytes)) with
          | .ok () => pure true
          | _      => pure false
        discard <| Lojita.Runtime.WorldRunner.perform [] (.close fd)
        if ok then return true
      | _ => pure ()
    IO.sleep 50
    waited := waited + 50
  return false

private def spawnWorkerInSlot (selfExe : FilePath) (cfg : PoolConfig) (casDir libPath : FilePath)
    (idx : Nat) (sockPath : FilePath) : IO WorkerProc := do
  if let some p := sockPath.parent then IO.FS.createDirAll p
  if ← sockPath.pathExists then
    try IO.FS.removeFile sockPath catch _ => pure ()
  let cgDir? ← setupWorkerCgroup cfg idx
  let child ← IO.Process.spawn {
    cmd    := selfExe.toString
    args   := #["--worker", sockPath.toString, casDir.toString, libPath.toString]
    stdin  := .null
    stdout := .inherit
    stderr := .inherit
  }
  if let some cgDir := cgDir? then
    let placed ← tryWriteFile (cgDir / "cgroup.procs") s!"{child.pid}\n"
    unless placed do
      IO.eprintln s!"[lojita-kerneld-pool] WARNING: failed to place worker-{idx} pid={child.pid} into {cgDir}"
  let ready ← waitSockReady sockPath 60000
  unless ready do
    killWorkerCgroup cgDir?
    try discard <| child.kill catch _ => pure ()
    try discard <| child.wait catch _ => pure ()
    throw (IO.userError s!"[lojita-kerneld-pool] worker-{idx} failed to become ready at {sockPath}")
  return { child? := some child, pid := child.pid, cgDir? }

private def teardownWorkerProc (wp : WorkerProc) : IO Unit := do
  killWorkerCgroup wp.cgDir?
  if let some ch := wp.child? then
    try discard <| ch.kill catch _ => pure ()
    try discard <| ch.wait catch _ => pure ()

/-- Send one framed raw `KernelOp` to worker Unix socket and receive the raw reply frame. -/
private def forwardRawFrame (sockPath : FilePath) (rawReq : Bytes) : IO (Option Bytes) := do
  let .ok (fd : Fd) ← Lojita.Runtime.WorldRunner.perform [] (.socketEx true false false true)
    | return none
  try
    let .ok () ← Lojita.Runtime.WorldRunner.perform [] (.connectSock fd (.unix (strToBytes sockPath.toString)))
      | return none
    let okSend ← runPosixMachineIO (sendWireFrameMachine hIoCore fd rawReq)
    unless okSend do return none
    let (repOpt, _) ← runPosixMachineIO (recvWireFrameMachine hIoCore { fd := fd })
    return repOpt
  finally
    discard <| Lojita.Runtime.WorldRunner.perform [] (.close fd)

/-- Deterministic hash key for cache-affine worker routing (same project/module prefers same warm worker). -/
private def affinityHash (op : KernelOp) : Nat :=
  let keyBytes : Bytes := match op with
    | .checkModule _ (.inline src)  => src.take 96
    | .checkModule _ (.casBlob sha) => sha
    | .buildExe _ entry             => entry
    | .evalFast _ _ decl            => decl
    | .verifyExeSeal _              => []
  keyBytes.foldl (fun h b => (h * 131 + b.toNat) % 1000000007) 17

structure PoolCoordinator where
  selfExe  : FilePath
  casDir   : FilePath
  libPath  : FilePath
  cfg      : PoolConfig
  ledger   : Std.Mutex SealLedger
  rrCursor : Std.Mutex Nat
  slots    : Array WorkerSlot

private def pickSlot (coord : PoolCoordinator) (op : KernelOp) : IO WorkerSlot := do
  if hPos : 0 < coord.slots.size then
    let pref := affinityHash op % coord.slots.size
    have hPref : pref < coord.slots.size := Nat.mod_lt _ hPos
    -- 1. Prefer cache-affine slot if idle
    if !(← coord.slots[pref].busy.get) then
      return coord.slots[pref]
    -- 2. Otherwise pick first idle slot for maximum parallelism
    for off in [1:coord.slots.size] do
      let j := (pref + off) % coord.slots.size
      have hJ : j < coord.slots.size := Nat.mod_lt _ hPos
      if !(← coord.slots[j].busy.get) then
        return coord.slots[j]
    -- 3. All workers busy: round-robin so one slow worker never blocks unrelated modules
    let cur ← coord.rrCursor.atomically do
      let c ← get
      set ((c + 1) % coord.slots.size)
      return c
    let idx := cur % coord.slots.size
    have hIdx : idx < coord.slots.size := Nat.mod_lt _ hPos
    return coord.slots[idx]
  else
    throw (IO.userError "lojita-kerneld-pool: zero workers configured")

private def recordMintedSeal (coord : PoolCoordinator) (op : KernelOp) (rawRep : Bytes) : IO Unit := do
  match op with
  | .checkModule .. =>
    if let some (.ok mSeal) := decodeKernelReply .modSeal rawRep then
      coord.ledger.atomically <| modify fun L =>
        if L.mintedMods.contains mSeal then L else { L with mintedMods := mSeal :: L.mintedMods }
  | .buildExe .. =>
    if let some (.ok eSeal) := decodeKernelReply .exeSeal rawRep then
      coord.ledger.atomically <| modify fun L =>
        if L.mintedExes.contains eSeal then L else { L with mintedExes := eSeal :: L.mintedExes }
  | _ => pure ()

private def dispatchPooledReq (coord : PoolCoordinator) (rawReq : Bytes) : IO Bytes := do
  let some op := decodeKernelOp rawReq
    | return wireMalformedReqErr
  -- Fast path: `verifyExeSeal` answered directly by Coordinator's authoritative SealLedger (< 0.1 ms)
  match op with
  | .verifyExeSeal cand =>
    let isMinted ← coord.ledger.atomically do return (← get).mintedExes.contains cand
    return encodeKernelReply .sealValid (.ok isMinted)
  | _ =>
    let slot ← pickSlot coord op
    slot.busy.set true
    try
      slot.lock.atomically do
        let wp ← get
        let oomBefore ← readCgroupOomKills wp.cgDir?
        let repOpt ← forwardRawFrame slot.sockPath rawReq
        match repOpt with
        | some repBytes =>
          recordMintedSeal coord op repBytes
          return repBytes
        | none =>
          -- Worker died or connection broke: inspect cgroup OOM counter, clean up, and respawn!
          IO.sleep 60
          let oomAfter ← readCgroupOomKills wp.cgDir?
          let wasOom : Bool := decide (oomAfter > oomBefore)
          teardownWorkerProc wp
          try
            let wpNew ← spawnWorkerInSlot coord.selfExe coord.cfg coord.casDir coord.libPath slot.idx slot.sockPath
            set wpNew
            IO.println s!"[lojita-kerneld-pool] RESPAWNED worker-{slot.idx} pid={wpNew.pid} (oom={wasOom})"
            (← IO.getStdout).flush
          catch e =>
            IO.eprintln s!"[lojita-kerneld-pool] ERROR respawning worker-{slot.idx}: {e}"
            set ({ cgDir? := wp.cgDir? } : WorkerProc)
          if wasOom then
            let te : TabooError := {
              code   := .workerOom
              detail := s!"worker-{slot.idx} exceeded cgroup v2 hard memory limit ({coord.cfg.workerMemMax} bytes, swap={coord.cfg.workerSwapMax}); host unaffected and worker-{slot.idx} automatically respawned"
            }
            return encodeKernelReply op.retKind (.error (strToBytes (toString te)))
          else
            return encodeKernelReply op.retKind (.error (strToBytes s!"WORKER_CRASHED: worker-{slot.idx} exited unexpectedly and was respawned"))
    finally
      slot.busy.set false

private def servePooledClientConn (coord : PoolCoordinator) (clientFd : Fd) : IO Unit := do
  try
    let mut rdr : BufReader := { fd := clientFd }
    repeat
      let (reqOpt, rdr') ← runPosixMachineIO (recvWireFrameMachine hIoCore rdr)
      rdr := rdr'
      let some reqBytes := reqOpt | break
      let repPayload ← dispatchPooledReq coord reqBytes
      let ok ← runPosixMachineIO (sendWireFrameMachine hIoCore clientFd repPayload)
      unless ok do break
  finally
    discard <| Lojita.Runtime.WorldRunner.perform [] (.close clientFd)

def runPoolCoordinatorForever (selfExe sockPath casDir libPath : FilePath)
    (pidFile? : Option FilePath := none) : IO UInt32 := do
  let cfg ← readPoolConfig
  let numWorkers := max 1 cfg.numWorkers
  IO.FS.createDirAll casDir
  let cgReady ← ensureCgroupRoot cfg
  let workerSockDir := (sockPath.parent.getD ".") / "workers"
  IO.FS.createDirAll workerSockDir
  -- Spawn all N isolated workers in parallel!
  let mut spawnTasks : Array (Nat × FilePath × Task (Except IO.Error WorkerProc)) := Array.mkEmpty numWorkers
  for i in [:numWorkers] do
    let wSock := workerSockDir / s!"w{i}.sock"
    let t ← IO.asTask (prio := .dedicated) do
      spawnWorkerInSlot selfExe cfg casDir libPath i wSock
    spawnTasks := spawnTasks.push (i, wSock, t)
  let mut slots : Array WorkerSlot := Array.mkEmpty numWorkers
  for (i, wSock, t) in spawnTasks do
    let wp ← IO.ofExcept (← IO.wait t)
    slots := slots.push {
      idx      := i
      sockPath := wSock
      busy     := ← IO.mkRef false
      lock     := ← Std.Mutex.new wp
    }
  let coord : PoolCoordinator := {
    selfExe, casDir, libPath, cfg
    ledger   := ← Std.Mutex.new {}
    rrCursor := ← Std.Mutex.new 0
    slots
  }
  if let some p := sockPath.parent then IO.FS.createDirAll p
  if ← sockPath.pathExists then IO.FS.removeFile sockPath
  let .ok (listenFd : Fd) ← Lojita.Runtime.WorldRunner.perform [] (.socketEx true false false true)
    | throw (IO.userError "lojita-kerneld-pool: socketEx failed")
  try
    let sockBytes := strToBytes sockPath.toString
    let .ok () ← Lojita.Runtime.WorldRunner.perform [] (.bindSock listenFd (.unix sockBytes))
      | throw (IO.userError s!"lojita-kerneld-pool: bindSock failed on {sockPath}")
    let .ok () ← Lojita.Runtime.WorldRunner.perform [] (.listenSock listenFd 256)
      | throw (IO.userError "lojita-kerneld-pool: listenSock failed")
    let pid ← IO.Process.getPID
    if let some pf := pidFile? then
      if let some p := pf.parent then IO.FS.createDirAll p
      IO.FS.writeFile pf s!"{pid}\n"
    IO.println s!"[lojita-kerneld-pool] READY pid={pid} workers={numWorkers} cgroup={cgReady} memMax={cfg.workerMemMax} swapMax={cfg.workerSwapMax} sock={sockPath} cas={casDir}"
    (← IO.getStdout).flush
    repeat
      match ← Lojita.Runtime.WorldRunner.perform [] (.ppoll [⟨listenFd, 1⟩] (some 250) false) with
      | .ok ([revents] : List Nat) =>
        if revents &&& 1 != 0 then
          if let .ok (cfd : Fd) ← Lojita.Runtime.WorldRunner.perform [] (.acceptSock listenFd false true) then
            discard <| IO.asTask (prio := .dedicated) (servePooledClientConn coord cfd)
      | _ => pure ()
    return 0
  finally
    discard <| Lojita.Runtime.WorldRunner.perform [] (.close listenFd)
    for slot in slots do
      slot.lock.atomically do teardownWorkerProc (← get)

end LojitaDaemonNext.WorkerPoolNext

import Lojita.Runtime.PosixNative

namespace Lojita.Runtime.WorldRunner
open LojitaCtx.Posix Lojita.Runtime.PosixNative

def perform (args : List Bytes) (op : SysOp) : IO (Ret op.Result) :=
  match (motive := (o : SysOp) → IO (Ret o.Result)) op with
  | .read fd n => do return (← invoke 0 (fdArg fd) (min n 0x7ffff000)).packed
  | .write fd bs => do return (← invoke 1 (fdArg fd) 0 0 bs).number
  | .pread fd n off => do
    if off > 9223372036854775807 then return .err (.other 75)
    return (← invoke 2 (fdArg fd) (min n 0x7ffff000) off).packed
  | .pwrite fd bs off => do
    if off > 9223372036854775807 then return .err (.other 75)
    return (← invoke 3 (fdArg fd) 0 off bs).number
  | .lseek fd off whence => do
    if off < -9223372036854775808 || off > 9223372036854775807 then return .err (.other 75)
    let w := match whence with | .set => 0 | .cur => 1 | .end => 2
    return (← invoke 4 (fdArg fd) off.toInt64.toUInt64.toNat w).number
  | .close fd => do return (← invoke 5 (fdArg fd)).unit
  | .dup2 src dst => do return (← invoke 6 (fdArg src) (fdArg dst)).number
  | .setNonblock fd on => do
    let before ← invoke 7 (fdArg fd)
    if before.error != 0 then return .err (Errno.decode before.error)
    let clear := before.value - (before.value &&& 2048)
    return (← invoke 8 (fdArg fd) (clear + on.toNat * 2048)).unit
  | .setCloexec fd on => do return (← invoke 9 (fdArg fd) on.toNat).unit
  | .pipe2 nb ce => do
    return (← invoke 10 nb.toNat ce.toNat).result (fun r => (r.value, word r.data 0 4))
  | .ppoll reqs timeout catchSignals => do
    let input := reqs.flatMap fun r => encodeWord (fdArg r.fd) 4 ++ encodeWord r.events 4
    let r ← invoke 11 (timeout.getD 0) timeout.isSome.toNat catchSignals.toNat input.toByteArray
    return r.result (fun v => (List.range reqs.length).map (fun i => word v.data (2*i) 2))
  | .fstat fd => do return stat (← invoke 12 (fdArg fd))
  | .openat d p f mode => do return (← pathCall 13 (dirArg d) p (flags f) mode).number
  | .mkdirat d p mode => do return (← pathCall 14 (dirArg d) p mode).unit
  | .unlinkat d p rd => do return (← pathCall 15 (dirArg d) p rd.toNat).unit
  | .symlinkat target d p => do return (← pathCall 16 (dirArg d) p 0 0 target).unit
  | .renameat d p e q => do return (← pathCall 17 (dirArg d) p (dirArg e) 0 q).unit
  | .readlinkat d p => do return (← pathCall 18 (dirArg d) p).bytes
  | .fstatat d p follow => do return stat (← pathCall 19 (dirArg d) p follow.toNat)
  | .chdir p => do return (← pathCall 20 0 p).unit
  | .getcwd => do return (← invoke 21).bytes
  | .tcgetattr fd => do return (← invoke 22 (fdArg fd)).result (fun r => fromBits r.value)
  | .tcsetattr fd t => do
    let before ← invoke 22 (fdArg fd)
    if before.error != 0 then return .err (Errno.decode before.error)
    return (← invoke 23 (fdArg fd) (ttyBits t) 0 before.data).unit
  | .getWinsize fd => do
    return (← invoke 24 (fdArg fd)).result (fun r => ⟨r.value, word r.data 0 2⟩)
  | .setWinsize fd ws => do return (← invoke 25 (fdArg fd) ws.rows ws.cols).unit
  | .isatty fd => do return (← invoke 26 (fdArg fd)).result (fun r => r.value != 0)
  | .socketStream nb ce => do return (← invoke 27 nb.toNat ce.toNat).number
  | .connectLoopback fd port => do
    if port > 65535 then return .err .EINVAL
    return (← invoke 28 (fdArg fd) port).unit
  | .shutdown fd rd wr => do
    if !rd && !wr then return .err .EINVAL
    return (← invoke 29 (fdArg fd) (if rd then (if wr then 2 else 0) else 1)).unit
  | .clockGettime => do return (← invoke 30).number
  | .nanosleep ns => do return (← invoke 31 ns).unit
  | .getArgs => pure (.ok args)
  | .lookupEnv key => do
    return (← pathCall 32 0 key).result fun r => if r.value = 0 then none else some r.data.data.toList
  | .dupMin src minFd ce => do return (← invoke 34 (fdArg src) (fdArg minFd) ce.toNat).number
  | .closeRange a b => do return (← invoke 35 a b).unit
  | .getdents64 fd maxE => do return decodeDirents (← invoke 36 (fdArg fd) maxE)
  | .fchmod fd m => do return (← invoke 37 (fdArg fd) m).unit
  | .fchmodat d p m => do return (← pathCall 38 (dirArg d) p m).unit
  | .umask m => do return (← invoke 39 m).number
  | .faccessat d p am eff => do return (← pathCall 40 (dirArg d) p am eff.toNat).unit
  | .ftruncate fd sz => do return (← invoke 41 (fdArg fd) sz).unit
  | .fsync fd ds => do return (← invoke 42 (fdArg fd) ds.toNat).unit
  | .utimensat d p atS mtS flw => callUtimens d p atS mtS flw
  | .fchdir fd => do return (← invoke 44 (fdArg fd)).unit
  | .renameat2 d p e q nr ex => do
    return (← pathCall 45 (dirArg d) p (dirArg e) (nr.toNat + 2 * ex.toNat) q).unit
  | .flock fd ex un nb => do
    return (← invoke 46 (fdArg fd) (ex.toNat + 2 * un.toNat + 4 * nb.toNat)).unit
  | .linkat d p e q flw => do return (← pathCall 47 (dirArg d) p (dirArg e) flw.toNat q).unit
  | .statfs p => do return decodeFsStats (← pathCall 48 0 p)
  | .fstatfs fd => do return decodeFsStats (← invoke 49 (fdArg fd))
  | .inotifyInit nb ce => do return (← invoke 50 nb.toNat ce.toNat).number
  | .inotifyAdd ifd p m => do return (← pathCall 51 (fdArg ifd) p m).number
  | .inotifyRm ifd wd => do return (← invoke 52 (fdArg ifd) wd).unit
  | .openpty nb ce => do
    return (← invoke 53 nb.toNat ce.toNat).result (fun r => (r.value, word r.data 0 4))
  | .tcsetattrWhen fd w t => do
    let before ← invoke 22 (fdArg fd)
    if before.error != 0 then return .err (Errno.decode before.error)
    return (← invoke 23 (fdArg fd) (ttyBits t) w.ctorIdx before.data).unit
  | .tcflush fd iQ oQ => do return (← invoke 54 (fdArg fd) iQ.toNat oQ.toNat).unit
  | .getArgv0 => do return (← invoke 55).bytes
  | .getEnviron => do return decodeEnviron (← invoke 56)
  | .getSysInfo => do return decodeSysInfo (← invoke 57)
  | .spawn spec => callSpawn spec
  | .waitChild cfd nh => do return decodeWait (← invoke 59 (fdArg cfd) nh.toNat)
  | .killChild cfd sig grp => do return (← invoke 60 (fdArg cfd) sig grp.toNat).unit
  | .socketEx ux dg nb ce => do return (← invoke 61 ux.toNat dg.toNat (nb.toNat + 2 * ce.toNat)).number
  | .socketpair dg nb ce => do
    return (← invoke 62 dg.toNat nb.toNat ce.toNat).result (fun r => (r.value, word r.data 0 4))
  | .bindSock fd addr => callSockAddrOp 63 fd addr
  | .listenSock fd bl => do return (← invoke 64 (fdArg fd) bl).unit
  | .acceptSock fd nb ce => do return (← invoke 65 (fdArg fd) nb.toNat ce.toNat).number
  | .connectSock fd addr => callSockAddrOp 66 fd addr
  | .getSockAddr fd peer => do return decodeSockAddr (← invoke 67 (fdArg fd) peer.toNat)
  | .setSockOptBool fd opt on => do return (← invoke 68 (fdArg fd) opt on.toNat).unit
  | .sendtoSock fd bs addr => callSendto fd bs addr
  | .recvfromSock fd n => do return decodeRecvfrom (← invoke 70 (fdArg fd) (min n 0x7fff0000))
  | .sendFds fd bs fds => do
    let fb := (fds.flatMap fun f => [(f &&& 255).toUInt8, ((f >>> 8) &&& 255).toUInt8,
      ((f >>> 16) &&& 255).toUInt8, ((f >>> 24) &&& 255).toUInt8]).toByteArray
    return (← invoke 73 (fdArg fd) 0 0 bs fb).number
  | .clockRealtime => do return (← invoke 71).number
  | .getrandom n => do return (← invoke 72 (min n 65536)).packed
  | .mkfifoat d p m => do return (← pathCall 74 (dirArg d) p m).unit
  | .getxattr fd? p nm flw => callGetxattr fd? p nm flw
  | .setxattr fd? p nm val fl flw => callSetxattr fd? p nm val fl flw
  | .listxattr fd? p flw => callListxattr fd? p flw
  | .socketProto dom pr nb ce => do return (← invoke 78 dom.ctorIdx pr.ctorIdx (nb.toNat + 2 * ce.toNat)).number
  | .getSockError fd => do return (← invoke 79 (fdArg fd)).number
  | .waitChildUsage cfd nh => do return decodeReap (← invoke 80 (fdArg cfd) nh.toNat)
  | .takeSignals => do return (← invoke 81).number

private def runStep {A : Type} (args : List Bytes) (tree : FreeSys CoreCaps A) : IO A := do
  let mut current := tree
  repeat
    match current with
    | .pure a => return a
    | .step op _ next => current := next (← perform args op)

def runBytes {S : Type} (p : PosixMachine CoreCaps S UInt32) (args : List Bytes) : IO UInt32 := do
  for signal in [0,1] do
    let setup ← invoke 33 signal
    if setup.error != 0 then throw (IO.userError s!"sigaction: errno {setup.error}")
  let mut state := p.init
  repeat
    match ← runStep args (p.step state) with
    | .inl next => state := next
    | .inr code => return code

def run {S : Type} (p : PosixMachine CoreCaps S UInt32) (args : List String := []) : IO UInt32 :=
  runBytes p (args.map fun s => s.toUTF8.data.toList)

def processMain {S : Type} (p : PosixMachine CoreCaps S UInt32) (encoded : List String) : IO UInt32 := do
  let args ← encoded.mapM fun s => do
    let digits := s.toUTF8
    if digits.size % 2 != 0 then throw (IO.userError "invalid argv encoding")
    let nibble := fun (b : UInt8) => if b ≤ 57 then b-48 else b-87
    let mut bytes : Array UInt8 := #[]
    for i in [:digits.size/2] do
      bytes := bytes.push ((nibble digits[2*i]!) * (16 : UInt8) + nibble digits[2*i+1]!)
    return bytes.toList
  runBytes p args

end Lojita.Runtime.WorldRunner

import LojitaCtx.Posix.Kernel

namespace LojitaCtx.Posix

local instance : Repr ByteArray where
  reprPrec bytes prec := reprPrec bytes.data.toList prec

/-- The 7 polymorphic OS operation classes (categorical morphism shapes). -/
inductive OpClass where
  | acquire
  | release
  | observe
  | mutate
  | getAttr
  | setAttr
  | await
  deriving Repr, Inhabited

def OpClass.ctorIdx : OpClass → Nat
  | .acquire => 0 | .release => 1 | .observe => 2 | .mutate => 3
  | .getAttr => 4 | .setAttr => 5 | .await => 6

deriving instance DecidableEq for OpClass
deriving instance BEq for OpClass

/-- Polymorphic addressing modes factored out of POSIX operation names. -/
inductive StatRef where
  | fd (fd : Fd)
  | atPath (dir : DirFd) (path : Bytes) (follow : Bool)
  deriving Repr

inductive FsRef where
  | fd (fd : Fd)
  | path (path : Bytes)
  deriving Repr

inductive ModeRef where
  | fd (fd : Fd)
  | atPath (dir : DirFd) (path : Bytes)
  deriving Repr

inductive DirRef where
  | fd (fd : Fd)
  | path (path : Bytes)
  deriving Repr

inductive ConnectRef where
  | addr (addr : SockAddr)
  | loopbackPort (port : Nat)
  deriving Repr

/-- VFS directory-graph topology mutations. -/
inductive GraphEdit where
  | mkdir (dir : DirFd) (path : Bytes) (mode : FileMode)
  | mkfifo (dir : DirFd) (path : Bytes) (mode : FileMode)
  | unlink (dir : DirFd) (path : Bytes) (removedir : Bool)
  | symlink (target : Bytes) (dir : DirFd) (path : Bytes)
  | hardlink (oldDir : DirFd) (oldPath : Bytes) (newDir : DirFd) (newPath : Bytes) (follow : Bool)
  | rename (oldDir : DirFd) (oldPath : Bytes) (newDir : DirFd) (newPath : Bytes) (noreplace exchange : Bool)
  deriving Repr

/-- 1. Acquire: construct, duplicate, accept, or spawn kernel handles. -/
inductive AcquireOp where
  | openFile (dir : DirFd) (path : Bytes) (flags : OpenFlags) (mode : FileMode)
  | dupExact (src dst : Fd)
  | dupFrom (src minFd : Fd) (cloexec : Bool)
  | pipe (nonblock cloexec : Bool)
  | ptyPair (nonblock cloexec : Bool)
  | socket (dom : SockDomain) (proto : SockProto) (nonblock cloexec : Bool)
  | socketPair (dgram nonblock cloexec : Bool)
  | accept (fd : Fd) (nonblock cloexec : Bool)
  | spawnChild (spec : SpawnSpec)
  | inotify (nonblock cloexec : Bool)
  | inotifyWatch (ifd : Fd) (path : Bytes) (mask : Nat)
  deriving Repr

/-- 2. Release: close descriptor slots, shut down endpoints, or remove watches. -/
inductive ReleaseOp where
  | fd (fd : Fd)
  | fdRange (first last : Fd)
  | sockHalf (fd : Fd) (readEnd writeEnd : Bool)
  | inotifyWatch (ifd : Fd) (wd : WatchId)
  deriving Repr

/-- 3. Observe: read data-plane streams, datagrams, dirents, child reap, entropy, or clear-on-read queues. -/
inductive ObserveOp where
  | stream (fd count : Nat) (off : Option Nat)
  | dgram (fd count : Nat)
  | dirEntries (fd maxEntries : Nat)
  | childReap (childFd : Fd) (nohang : Bool)
  | entropy (count : Nat)
  | sockError (fd : Fd)
  | signals
  deriving Repr

/-- 4. Mutate: write data-plane streams, datagrams, FDs, flushes, signals, or VFS graph edges. -/
inductive MutateOp where
  | stream (fd : Fd) (data : ByteArray) (off : Option Nat)
  | dgram (fd : Fd) (data : ByteArray) (addr : Option SockAddr)
  | passFds (sock : Fd) (data : ByteArray) (fds : List Fd)
  | sync (fd : Fd) (datasync : Bool)
  | flushTty (fd : Fd) (inQueue outQueue : Bool)
  | signalChild (childFd : Fd) (sig : Nat) (group : Bool)
  | graph (edit : GraphEdit)
  deriving Repr

/-- 5. GetAttr: pure coalgebraic projection of metadata, terminal/socket config, clocks, and environment. -/
inductive GetAttrOp where
  | stat (ref : StatRef)
  | access (dir : DirFd) (path : Bytes) (amode : Nat) (effective : Bool)
  | readlink (dir : DirFd) (path : Bytes)
  | fsStat (ref : FsRef)
  | xattr (fd : Option Fd) (path name : Bytes) (follow : Bool)
  | xattrList (fd : Option Fd) (path : Bytes) (follow : Bool)
  | cwd
  | ttyAttr (fd : Fd)
  | ttyWinsize (fd : Fd)
  | isatty (fd : Fd)
  | sockAddr (fd : Fd) (peer : Bool)
  | clock (realtime : Bool)
  | args
  | argv0
  | environ
  | sysInfo
  deriving Repr

/-- 6. SetAttr: control-plane attribute and endpoint state updates preserving descriptor bindings. -/
inductive SetAttrOp where
  | seek (fd : Fd) (offset : Int) (whence : Whence)
  | nonblock (fd : Fd) (on : Bool)
  | cloexec (fd : Fd) (on : Bool)
  | chmod (ref : ModeRef) (mode : FileMode)
  | truncate (fd : Fd) (size : Nat)
  | utimes (dir : DirFd) (path : Option Bytes) (atime mtime : TimeSpec) (follow : Bool)
  | xattr (fd : Option Fd) (path name : Bytes) (val : Option ByteArray) (flags : Nat) (follow : Bool)
  | flock (fd : Fd) (exclusive unlock nonblock : Bool)
  | umask (mask : FileMode)
  | chdir (ref : DirRef)
  | ttyAttr (fd : Fd) (when : TtyWhen) (attrs : Termios)
  | ttyWinsize (fd : Fd) (size : Winsize)
  | sockBind (fd : Fd) (addr : SockAddr)
  | sockListen (fd : Fd) (backlog : Nat)
  | sockConnect (fd : Fd) (ref : ConnectRef)
  | sockOptBool (fd : Fd) (opt : Nat) (on : Bool)
  deriving Repr

/-- 7. Await: multiplexed readiness polling and monotonic sleep. -/
inductive AwaitOp where
  | poll (reqs : List PollReq) (timeoutMs : Option Nat) (catchSigs : Bool)
  | sleep (nanoseconds : Nat)
  deriving Repr

/-- Type-indexed polymorphic OS operation classified by its morphism shape `OpClass`. -/
inductive PolyOp : OpClass → Type where
  | acquire (op : AcquireOp) : PolyOp .acquire
  | release (op : ReleaseOp) : PolyOp .release
  | observe (op : ObserveOp) : PolyOp .observe
  | mutate  (op : MutateOp)  : PolyOp .mutate
  | getAttr (op : GetAttrOp) : PolyOp .getAttr
  | setAttr (op : SetAttrOp) : PolyOp .setAttr
  | await   (op : AwaitOp)   : PolyOp .await
  deriving Repr

/-- Canonical lowering from the polymorphic algebra to the POSIX kernel syscall basis. -/
def PolyOp.toSys : {cls : OpClass} → PolyOp cls → SysOp
  | .acquire, .acquire op => match op with
    | .openFile d p fl mode => .openat d p fl mode
    | .dupExact src dst => .dup2 src dst
    | .dupFrom src minFd ce => .dupMin src minFd ce
    | .pipe nb ce => .pipe2 nb ce
    | .ptyPair nb ce => .openpty nb ce
    | .socket dom pr nb ce => .socketProto dom pr nb ce
    | .socketPair dg nb ce => .socketpair dg nb ce
    | .accept fd nb ce => .acceptSock fd nb ce
    | .spawnChild spec => .spawn spec
    | .inotify nb ce => .inotifyInit nb ce
    | .inotifyWatch ifd p mask => .inotifyAdd ifd p mask
  | .release, .release op => match op with
    | .fd f => .close f
    | .fdRange a b => .closeRange a b
    | .sockHalf f rd wr => .shutdown f rd wr
    | .inotifyWatch ifd wd => .inotifyRm ifd wd
  | .observe, .observe op => match op with
    | .stream fd n none => .read fd n
    | .stream fd n (some off) => .pread fd n off
    | .dgram fd n => .recvfromSock fd n
    | .dirEntries fd maxE => .getdents64 fd maxE
    | .childReap cfd nh => .waitChildUsage cfd nh
    | .entropy n => .getrandom n
    | .sockError fd => .getSockError fd
    | .signals => .takeSignals
  | .mutate, .mutate op => match op with
    | .stream fd bs none => .write fd bs
    | .stream fd bs (some off) => .pwrite fd bs off
    | .dgram fd bs addr => .sendtoSock fd bs addr
    | .passFds sock bs fds => .sendFds sock bs fds
    | .sync fd ds => .fsync fd ds
    | .flushTty fd inQ outQ => .tcflush fd inQ outQ
    | .signalChild cfd sig grp => .killChild cfd sig grp
    | .graph g => match g with
      | .mkdir d p mode => .mkdirat d p mode
      | .mkfifo d p mode => .mkfifoat d p mode
      | .unlink d p rm => .unlinkat d p rm
      | .symlink tgt d p => .symlinkat tgt d p
      | .hardlink d p e q flw => .linkat d p e q flw
      | .rename d p e q nr ex => .renameat2 d p e q nr ex
  | .getAttr, .getAttr op => match op with
    | .stat (.fd fd) => .fstat fd
    | .stat (.atPath d p flw) => .fstatat d p flw
    | .access d p am eff => .faccessat d p am eff
    | .readlink d p => .readlinkat d p
    | .fsStat (.fd fd) => .fstatfs fd
    | .fsStat (.path p) => .statfs p
    | .xattr fd? p nm flw => .getxattr fd? p nm flw
    | .xattrList fd? p flw => .listxattr fd? p flw
    | .cwd => .getcwd
    | .ttyAttr fd => .tcgetattr fd
    | .ttyWinsize fd => .getWinsize fd
    | .isatty fd => .isatty fd
    | .sockAddr fd peer => .getSockAddr fd peer
    | .clock false => .clockGettime
    | .clock true => .clockRealtime
    | .args => .getArgs
    | .argv0 => .getArgv0
    | .environ => .getEnviron
    | .sysInfo => .getSysInfo
  | .setAttr, .setAttr op => match op with
    | .seek fd off w => .lseek fd off w
    | .nonblock fd on => .setNonblock fd on
    | .cloexec fd on => .setCloexec fd on
    | .chmod (.fd fd) mode => .fchmod fd mode
    | .chmod (.atPath d p) mode => .fchmodat d p mode
    | .truncate fd sz => .ftruncate fd sz
    | .utimes d p atS mtS flw => .utimensat d p atS mtS flw
    | .xattr fd? p nm val fl flw => .setxattr fd? p nm val fl flw
    | .flock fd ex un nb => .flock fd ex un nb
    | .umask mask => .umask mask
    | .chdir (.fd fd) => .fchdir fd
    | .chdir (.path p) => .chdir p
    | .ttyAttr fd wh attrs => .tcsetattrWhen fd wh attrs
    | .ttyWinsize fd sz => .setWinsize fd sz
    | .sockBind fd addr => .bindSock fd addr
    | .sockListen fd bl => .listenSock fd bl
    | .sockConnect fd (.addr addr) => .connectSock fd addr
    | .sockConnect fd (.loopbackPort port) => .connectLoopback fd port
    | .sockOptBool fd opt on => .setSockOptBool fd opt on
  | .await, .await op => match op with
    | .poll reqs ms sigs => .ppoll reqs ms sigs
    | .sleep ns => .nanosleep ns

abbrev PolyOp.cap {cls : OpClass} (op : PolyOp cls) : Cap := op.toSys.cap
abbrev PolyOp.kind {cls : OpClass} (op : PolyOp cls) : ResultKind := op.toSys.kind
abbrev PolyOp.Result {cls : OpClass} (op : PolyOp cls) : Type := op.toSys.Result

abbrev dispatchOp {cls : OpClass} (m : Machine) (sl : StepSlice) (op : PolyOp cls) :
    Except Errno (Transition op.Result) :=
  dispatchSyscall m sl op.toSys

abbrev stepOp {cls : OpClass} (m : Machine) (sl : StepSlice) (op : PolyOp cls) :
    Transition op.Result :=
  stepSyscall m sl op.toSys

/-- Coyoneda-encoded polymorphic call: a single `PolyOp` followed by a pure projection. -/
structure PolyStep (R : Type) where
  cls  : OpClass
  op   : PolyOp cls
  proj : op.Result → R

def stepPoly {R : Type} (m : Machine) (sl : StepSlice) (s : PolyStep R) : Transition R :=
  let (r, m') := stepOp m sl s.op
  (r.map s.proj, m')

/-- Total compilation of all 82 base `SysOp`s into the 7-class `PolyOp` algebra
    (collapsing legacy duplicates `socketStream`, `socketEx`, `renameat`, `tcsetattr`,
    `lookupEnv`, `waitChild` and unifying offset/target variants). -/
def liftSysOp : (op : SysOp) → PolyStep op.Result
  | .read fd n => ⟨.observe, .observe (.stream fd n none), id⟩
  | .pread fd n off => ⟨.observe, .observe (.stream fd n (some off)), id⟩
  | .write fd bs => ⟨.mutate, .mutate (.stream fd bs none), id⟩
  | .pwrite fd bs off => ⟨.mutate, .mutate (.stream fd bs (some off)), id⟩
  | .lseek fd off w => ⟨.setAttr, .setAttr (.seek fd off w), id⟩
  | .close fd => ⟨.release, .release (.fd fd), id⟩
  | .dup2 src dst => ⟨.acquire, .acquire (.dupExact src dst), id⟩
  | .setNonblock fd on => ⟨.setAttr, .setAttr (.nonblock fd on), id⟩
  | .setCloexec fd on => ⟨.setAttr, .setAttr (.cloexec fd on), id⟩
  | .pipe2 nb ce => ⟨.acquire, .acquire (.pipe nb ce), id⟩
  | .ppoll reqs ms sigs => ⟨.await, .await (.poll reqs ms sigs), id⟩
  | .fstat fd => ⟨.getAttr, .getAttr (.stat (.fd fd)), id⟩
  | .openat d p fl mode => ⟨.acquire, .acquire (.openFile d p fl mode), id⟩
  | .mkdirat d p mode => ⟨.mutate, .mutate (.graph (.mkdir d p mode)), id⟩
  | .unlinkat d p rm => ⟨.mutate, .mutate (.graph (.unlink d p rm)), id⟩
  | .symlinkat tgt d p => ⟨.mutate, .mutate (.graph (.symlink tgt d p)), id⟩
  | .renameat d p e q => ⟨.mutate, .mutate (.graph (.rename d p e q false false)), id⟩
  | .readlinkat d p => ⟨.getAttr, .getAttr (.readlink d p), id⟩
  | .fstatat d p flw => ⟨.getAttr, .getAttr (.stat (.atPath d p flw)), id⟩
  | .chdir p => ⟨.setAttr, .setAttr (.chdir (.path p)), id⟩
  | .getcwd => ⟨.getAttr, .getAttr .cwd, id⟩
  | .tcgetattr fd => ⟨.getAttr, .getAttr (.ttyAttr fd), id⟩
  | .tcsetattr fd a => ⟨.setAttr, .setAttr (.ttyAttr fd .now a), id⟩
  | .getWinsize fd => ⟨.getAttr, .getAttr (.ttyWinsize fd), id⟩
  | .setWinsize fd sz => ⟨.setAttr, .setAttr (.ttyWinsize fd sz), id⟩
  | .isatty fd => ⟨.getAttr, .getAttr (.isatty fd), id⟩
  | .socketStream nb ce => ⟨.acquire, .acquire (.socket .inet .stream nb ce), id⟩
  | .connectLoopback fd port => ⟨.setAttr, .setAttr (.sockConnect fd (.loopbackPort port)), id⟩
  | .shutdown fd rd wr => ⟨.release, .release (.sockHalf fd rd wr), id⟩
  | .clockGettime => ⟨.getAttr, .getAttr (.clock false), id⟩
  | .nanosleep ns => ⟨.await, .await (.sleep ns), id⟩
  | .getArgs => ⟨.getAttr, .getAttr .args, id⟩
  | .lookupEnv name => ⟨.getAttr, .getAttr .environ, fun es => (es.find? (fun e => e.1 == name)).map Prod.snd⟩
  | .dupMin src minFd ce => ⟨.acquire, .acquire (.dupFrom src minFd ce), id⟩
  | .closeRange a b => ⟨.release, .release (.fdRange a b), id⟩
  | .getdents64 fd maxE => ⟨.observe, .observe (.dirEntries fd maxE), id⟩
  | .fchmod fd mode => ⟨.setAttr, .setAttr (.chmod (.fd fd) mode), id⟩
  | .fchmodat d p mode => ⟨.setAttr, .setAttr (.chmod (.atPath d p) mode), id⟩
  | .umask mask => ⟨.setAttr, .setAttr (.umask mask), id⟩
  | .faccessat d p am eff => ⟨.getAttr, .getAttr (.access d p am eff), id⟩
  | .ftruncate fd sz => ⟨.setAttr, .setAttr (.truncate fd sz), id⟩
  | .fsync fd ds => ⟨.mutate, .mutate (.sync fd ds), id⟩
  | .utimensat d p atS mtS flw => ⟨.setAttr, .setAttr (.utimes d p atS mtS flw), id⟩
  | .fchdir fd => ⟨.setAttr, .setAttr (.chdir (.fd fd)), id⟩
  | .renameat2 d p e q nr ex => ⟨.mutate, .mutate (.graph (.rename d p e q nr ex)), id⟩
  | .flock fd ex un nb => ⟨.setAttr, .setAttr (.flock fd ex un nb), id⟩
  | .linkat d p e q flw => ⟨.mutate, .mutate (.graph (.hardlink d p e q flw)), id⟩
  | .statfs p => ⟨.getAttr, .getAttr (.fsStat (.path p)), id⟩
  | .fstatfs fd => ⟨.getAttr, .getAttr (.fsStat (.fd fd)), id⟩
  | .inotifyInit nb ce => ⟨.acquire, .acquire (.inotify nb ce), id⟩
  | .inotifyAdd ifd p mask => ⟨.acquire, .acquire (.inotifyWatch ifd p mask), id⟩
  | .inotifyRm ifd wd => ⟨.release, .release (.inotifyWatch ifd wd), id⟩
  | .openpty nb ce => ⟨.acquire, .acquire (.ptyPair nb ce), id⟩
  | .tcsetattrWhen fd wh a => ⟨.setAttr, .setAttr (.ttyAttr fd wh a), id⟩
  | .tcflush fd inQ outQ => ⟨.mutate, .mutate (.flushTty fd inQ outQ), id⟩
  | .getArgv0 => ⟨.getAttr, .getAttr .argv0, id⟩
  | .getEnviron => ⟨.getAttr, .getAttr .environ, id⟩
  | .getSysInfo => ⟨.getAttr, .getAttr .sysInfo, id⟩
  | .spawn spec => ⟨.acquire, .acquire (.spawnChild spec), id⟩
  | .waitChild cfd nh => ⟨.observe, .observe (.childReap cfd nh), Option.map ChildReap.status⟩
  | .killChild cfd sig grp => ⟨.mutate, .mutate (.signalChild cfd sig grp), id⟩
  | .socketEx ux dg nb ce =>
    ⟨.acquire, .acquire (.socket (if ux then .unix else .inet) (if dg then .dgram else .stream) nb ce), id⟩
  | .socketpair dg nb ce => ⟨.acquire, .acquire (.socketPair dg nb ce), id⟩
  | .bindSock fd addr => ⟨.setAttr, .setAttr (.sockBind fd addr), id⟩
  | .listenSock fd bl => ⟨.setAttr, .setAttr (.sockListen fd bl), id⟩
  | .acceptSock fd nb ce => ⟨.acquire, .acquire (.accept fd nb ce), id⟩
  | .connectSock fd addr => ⟨.setAttr, .setAttr (.sockConnect fd (.addr addr)), id⟩
  | .getSockAddr fd peer => ⟨.getAttr, .getAttr (.sockAddr fd peer), id⟩
  | .setSockOptBool fd opt on => ⟨.setAttr, .setAttr (.sockOptBool fd opt on), id⟩
  | .sendtoSock fd bs addr => ⟨.mutate, .mutate (.dgram fd bs addr), id⟩
  | .recvfromSock fd n => ⟨.observe, .observe (.dgram fd n), id⟩
  | .clockRealtime => ⟨.getAttr, .getAttr (.clock true), id⟩
  | .getrandom n => ⟨.observe, .observe (.entropy n), id⟩
  | .sendFds sock bs fds => ⟨.mutate, .mutate (.passFds sock bs fds), id⟩
  | .mkfifoat d p mode => ⟨.mutate, .mutate (.graph (.mkfifo d p mode)), id⟩
  | .getxattr fd? p nm flw => ⟨.getAttr, .getAttr (.xattr fd? p nm flw), id⟩
  | .setxattr fd? p nm val fl flw => ⟨.setAttr, .setAttr (.xattr fd? p nm val fl flw), id⟩
  | .listxattr fd? p flw => ⟨.getAttr, .getAttr (.xattrList fd? p flw), id⟩
  | .socketProto dom pr nb ce => ⟨.acquire, .acquire (.socket dom pr nb ce), id⟩
  | .getSockError fd => ⟨.observe, .observe (.sockError fd), id⟩
  | .waitChildUsage cfd nh => ⟨.observe, .observe (.childReap cfd nh), id⟩
  | .takeSignals => ⟨.observe, .observe .signals, id⟩

end LojitaCtx.Posix

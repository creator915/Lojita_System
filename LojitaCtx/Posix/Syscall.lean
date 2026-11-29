import LojitaCtx.Posix.Tty
import LojitaCtx.Posix.ExtTypes

namespace LojitaCtx.Posix

abbrev DirFd := Option Fd
structure PollReq where
  fd : Fd
  events : Nat
  deriving Repr, DecidableEq, Inhabited

inductive Whence where | set | cur | «end»
  deriving Repr, Inhabited

def Whence.ctorIdx : Whence → Nat
  | .set => 0 | .cur => 1 | .end => 2
deriving instance BEq for Whence

local instance : Repr ByteArray where
  reprPrec bytes prec := reprPrec bytes.data.toList prec

inductive SysOp where
  | read (fd count : Nat)
  | write (fd : Fd) (data : ByteArray)
  | pread (fd count off : Nat)
  | pwrite (fd : Fd) (data : ByteArray) (off : Nat)
  | lseek (fd : Fd) (offset : Int) (whence : Whence)
  | close (fd : Fd)
  | dup2 (src dst : Fd)
  | setNonblock (fd : Fd) (on : Bool)
  | setCloexec (fd : Fd) (on : Bool)
  | pipe2 (nonblock cloexec : Bool)
  | ppoll (reqs : List PollReq) (timeoutMs : Option Nat) (catchSigs : Bool)
  | fstat (fd : Fd)
  | openat (dir : DirFd) (path : Bytes) (flags : OpenFlags) (mode : FileMode)
  | mkdirat (dir : DirFd) (path : Bytes) (mode : FileMode)
  | unlinkat (dir : DirFd) (path : Bytes) (removedir : Bool)
  | symlinkat (target : Bytes) (dir : DirFd) (path : Bytes)
  | renameat (oldDir : DirFd) (oldPath : Bytes) (newDir : DirFd) (newPath : Bytes)
  | readlinkat (dir : DirFd) (path : Bytes)
  | fstatat (dir : DirFd) (path : Bytes) (follow : Bool)
  | chdir (path : Bytes)
  | getcwd
  | tcgetattr (fd : Fd)
  | tcsetattr (fd : Fd) (attrs : Termios)
  | getWinsize (fd : Fd)
  | setWinsize (fd : Fd) (size : Winsize)
  | isatty (fd : Fd)
  | socketStream (nonblock cloexec : Bool)
  | connectLoopback (fd : Fd) (port : Nat)
  | shutdown (fd : Fd) (readEnd writeEnd : Bool)
  | clockGettime
  | nanosleep (nanoseconds : Nat)
  | getArgs
  | lookupEnv (name : Bytes)
  -- Extended Ubuntu 24 PosixCore operations
  | dupMin (src minFd : Fd) (cloexec : Bool)
  | closeRange (first last : Fd)
  | getdents64 (fd : Fd) (maxEntries : Nat)
  | fchmod (fd : Fd) (mode : FileMode)
  | fchmodat (dir : DirFd) (path : Bytes) (mode : FileMode)
  | umask (mask : FileMode)
  | faccessat (dir : DirFd) (path : Bytes) (amode : Nat) (effective : Bool)
  | ftruncate (fd : Fd) (size : Nat)
  | fsync (fd : Fd) (datasync : Bool)
  | utimensat (dir : DirFd) (path : Option Bytes) (atime mtime : TimeSpec) (follow : Bool)
  | fchdir (fd : Fd)
  | renameat2 (oldDir : DirFd) (oldPath : Bytes) (newDir : DirFd) (newPath : Bytes) (noreplace exchange : Bool)
  | flock (fd : Fd) (exclusive unlock nonblock : Bool)
  | linkat (oldDir : DirFd) (oldPath : Bytes) (newDir : DirFd) (newPath : Bytes) (follow : Bool)
  | statfs (path : Bytes)
  | fstatfs (fd : Fd)
  | inotifyInit (nonblock cloexec : Bool)
  | inotifyAdd (ifd : Fd) (path : Bytes) (mask : Nat)
  | inotifyRm (ifd : Fd) (wd : WatchId)
  | openpty (nonblock cloexec : Bool)
  | tcsetattrWhen (fd : Fd) (when : TtyWhen) (attrs : Termios)
  | tcflush (fd : Fd) (inQueue outQueue : Bool)
  | getArgv0
  | getEnviron
  | getSysInfo
  | spawn (spec : SpawnSpec)
  | waitChild (childFd : Fd) (nohang : Bool)
  | killChild (childFd : Fd) (sig : Nat) (group : Bool)
  | socketEx (unix dgram nonblock cloexec : Bool)
  | socketpair (dgram nonblock cloexec : Bool)
  | bindSock (fd : Fd) (addr : SockAddr)
  | listenSock (fd : Fd) (backlog : Nat)
  | acceptSock (fd : Fd) (nonblock cloexec : Bool)
  | connectSock (fd : Fd) (addr : SockAddr)
  | getSockAddr (fd : Fd) (peer : Bool)
  | setSockOptBool (fd : Fd) (opt : Nat) (on : Bool)
  | sendtoSock (fd : Fd) (data : ByteArray) (addr : Option SockAddr)
  | recvfromSock (fd count : Nat)
  | clockRealtime
  | getrandom (count : Nat)
  | sendFds (sock : Fd) (data : ByteArray) (fds : List Fd)
  | mkfifoat (dir : DirFd) (path : Bytes) (mode : FileMode)
  | getxattr (fd : Option Fd) (path name : Bytes) (follow : Bool)
  | setxattr (fd : Option Fd) (path name : Bytes) (val : Option ByteArray) (flags : Nat) (follow : Bool)
  | listxattr (fd : Option Fd) (path : Bytes) (follow : Bool)
  | socketProto (dom : SockDomain) (proto : SockProto) (nonblock cloexec : Bool)
  | getSockError (fd : Fd)
  | waitChildUsage (childFd : Fd) (nohang : Bool)
  | takeSignals
  deriving Repr

def SysOp.ctorIdx : SysOp → Nat
  | .read .. => 0 | .write .. => 1 | .pread .. => 2 | .pwrite .. => 3
  | .lseek .. => 4 | .close .. => 5 | .dup2 .. => 6 | .setNonblock .. => 7
  | .setCloexec .. => 8 | .pipe2 .. => 9 | .ppoll .. => 10 | .fstat .. => 11
  | .openat .. => 12 | .mkdirat .. => 13 | .unlinkat .. => 14 | .symlinkat .. => 15
  | .renameat .. => 16 | .readlinkat .. => 17 | .fstatat .. => 18 | .chdir .. => 19
  | .getcwd => 20 | .tcgetattr .. => 21 | .tcsetattr .. => 22 | .getWinsize .. => 23
  | .setWinsize .. => 24 | .isatty .. => 25 | .socketStream .. => 26 | .connectLoopback .. => 27
  | .shutdown .. => 28 | .clockGettime => 29 | .nanosleep .. => 30 | .getArgs => 31
  | .lookupEnv .. => 32 | .dupMin .. => 33 | .closeRange .. => 34 | .getdents64 .. => 35
  | .fchmod .. => 36 | .fchmodat .. => 37 | .umask .. => 38 | .faccessat .. => 39
  | .ftruncate .. => 40 | .fsync .. => 41 | .utimensat .. => 42 | .fchdir .. => 43
  | .renameat2 .. => 44 | .flock .. => 45 | .linkat .. => 46 | .statfs .. => 47
  | .fstatfs .. => 48 | .inotifyInit .. => 49 | .inotifyAdd .. => 50 | .inotifyRm .. => 51
  | .openpty .. => 52 | .tcsetattrWhen .. => 53 | .tcflush .. => 54 | .getArgv0 => 55
  | .getEnviron => 56 | .getSysInfo => 57 | .spawn .. => 58 | .waitChild .. => 59
  | .killChild .. => 60 | .socketEx .. => 61 | .socketpair .. => 62 | .bindSock .. => 63
  | .listenSock .. => 64 | .acceptSock .. => 65 | .connectSock .. => 66 | .getSockAddr .. => 67
  | .setSockOptBool .. => 68 | .sendtoSock .. => 69 | .recvfromSock .. => 70
  | .clockRealtime => 71 | .getrandom .. => 72 | .sendFds .. => 73
  | .mkfifoat .. => 74 | .getxattr .. => 75 | .setxattr .. => 76 | .listxattr .. => 77
  | .socketProto .. => 78 | .getSockError .. => 79 | .waitChildUsage .. => 80 | .takeSignals => 81

set_option deriving.beq.linear_construction_threshold 140 in
deriving instance BEq for SysOp

def SysOp.cap : SysOp → Cap
  | .openat .. | .mkdirat .. | .unlinkat .. | .symlinkat .. | .renameat .. | .readlinkat ..
  | .fstatat .. | .chdir .. | .getcwd | .getdents64 .. | .fchmod .. | .fchmodat ..
  | .umask .. | .faccessat .. | .ftruncate .. | .fsync .. | .utimensat .. | .fchdir ..
  | .renameat2 .. | .flock .. | .linkat .. | .statfs .. | .fstatfs ..
  | .inotifyInit .. | .inotifyAdd .. | .inotifyRm ..
  | .mkfifoat .. | .getxattr .. | .setxattr .. | .listxattr .. => .fsPathCap
  | .tcgetattr .. | .tcsetattr .. | .getWinsize .. | .setWinsize .. | .isatty ..
  | .openpty .. | .tcsetattrWhen .. | .tcflush .. => .ttyCap
  | .socketStream .. | .connectLoopback .. | .shutdown .. | .socketEx .. | .socketpair ..
  | .bindSock .. | .listenSock .. | .acceptSock .. | .connectSock .. | .getSockAddr ..
  | .setSockOptBool .. | .sendtoSock .. | .recvfromSock .. | .sendFds ..
  | .socketProto .. | .getSockError .. => .netCap
  | .clockGettime | .clockRealtime | .nanosleep .. | .getrandom .. | .takeSignals => .clockCap
  | .getArgs | .lookupEnv .. | .getArgv0 | .getEnviron | .getSysInfo => .envCap
  | .spawn .. | .waitChild .. | .killChild .. | .waitChildUsage .. => .procCap
  | _ => .fdIoCap

inductive ResultKind where
  | unit | nat | pair | bytes | masks | stat | tty | size | boolean | argv | env | packed
  | dirents | fsstat | sysinfo | envList | waitRes | sockaddr | recvPkt | reapRes

def ResultKind.ctorIdx : ResultKind → Nat
  | .unit => 0 | .nat => 1 | .pair => 2 | .bytes => 3 | .masks => 4 | .stat => 5
  | .tty => 6 | .size => 7 | .boolean => 8 | .argv => 9 | .env => 10 | .packed => 11
  | .dirents => 12 | .fsstat => 13 | .sysinfo => 14 | .envList => 15 | .waitRes => 16
  | .sockaddr => 17 | .recvPkt => 18 | .reapRes => 19

deriving instance DecidableEq for ResultKind

def ResultKind.denote : ResultKind → Type
  | .unit => Unit | .nat => Nat | .pair => Fd × Fd | .bytes => Bytes
  | .masks => List Nat | .stat => StatObs | .tty => Termios | .size => Winsize
  | .boolean => Bool | .argv => List Bytes | .env => Option Bytes | .packed => ByteArray
  | .dirents => List DirEntry | .fsstat => FsStats | .sysinfo => SysInfo
  | .envList => List (Bytes × Bytes) | .waitRes => Option ExitStatus | .sockaddr => SockAddr
  | .recvPkt => ByteArray × Option SockAddr | .reapRes => Option ChildReap

def SysOp.kind : SysOp → ResultKind
  | .read .. | .pread .. | .getrandom .. | .getxattr .. | .listxattr .. => .packed
  | .recvfromSock .. => .recvPkt
  | .getcwd | .readlinkat .. | .getArgv0 => .bytes
  | .write .. | .pwrite .. | .lseek .. | .dup2 .. | .openat .. | .socketStream ..
  | .clockGettime | .clockRealtime | .dupMin .. | .umask .. | .inotifyInit ..
  | .inotifyAdd .. | .spawn .. | .socketEx .. | .acceptSock .. | .sendtoSock .. | .sendFds ..
  | .socketProto .. | .getSockError .. | .takeSignals => .nat
  | .pipe2 .. | .openpty .. | .socketpair .. => .pair
  | .ppoll .. => .masks | .isatty .. => .boolean
  | .fstat .. | .fstatat .. => .stat | .tcgetattr .. => .tty | .getWinsize .. => .size
  | .getArgs => .argv | .lookupEnv .. => .env
  | .getdents64 .. => .dirents | .statfs .. | .fstatfs .. => .fsstat
  | .getSysInfo => .sysinfo | .getEnviron => .envList | .waitChild .. => .waitRes
  | .waitChildUsage .. => .reapRes
  | .getSockAddr .. => .sockaddr
  | _ => .unit

abbrev SysOp.Result (op : SysOp) := op.kind.denote

end LojitaCtx.Posix

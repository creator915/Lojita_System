import LojitaCtx.Posix.Types

namespace LojitaCtx.Posix

abbrev ChildId := Nat
abbrev WatchId := Nat

structure DirEntry where
  ino : InodeId
  kind : FileKind
  name : Bytes
  deriving Repr, DecidableEq, Inhabited

structure FsStats where
  bsize : Nat := 4096
  blocks : Nat := 1048576
  bfree : Nat := 524288
  bavail : Nat := 524288
  files : Nat := 1048576
  ffree : Nat := 1000000
  deriving Repr, DecidableEq, Inhabited

structure SysInfo where
  pid : Nat := 1
  ppid : Nat := 0
  uid : Nat := 1000
  euid : Nat := 1000
  gid : Nat := 1000
  egid : Nat := 1000
  nofileSoft : Nat := 1024
  nofileHard : Nat := 1048576
  cpuCount : Nat := 1
  sysname : Bytes := []
  release : Bytes := []
  machine : Bytes := []
  deriving Repr, DecidableEq, Inhabited

inductive TimeSpec where
  | omit
  | now
  | ns (value : Nat)
  deriving Repr, Inhabited

def TimeSpec.ctorIdx : TimeSpec → Nat
  | .omit => 0 | .now => 1 | .ns _ => 2
deriving instance DecidableEq for TimeSpec
deriving instance BEq for TimeSpec

inductive ExitStatus where
  | exited (code : Nat)
  | signaled (sig : Nat)
  deriving Repr, Inhabited

def ExitStatus.ctorIdx : ExitStatus → Nat
  | .exited _ => 0 | .signaled _ => 1
deriving instance DecidableEq for ExitStatus
deriving instance BEq for ExitStatus

structure ChildReap where
  status : ExitStatus
  userNs : Nat := 0
  sysNs : Nat := 0
  maxRssKb : Nat := 0
  deriving Repr, DecidableEq, Inhabited

deriving instance BEq for ChildReap

structure SpawnSpec where
  program : Bytes
  argv : List Bytes
  envOverride : Option (List (Bytes × Bytes)) := none
  cwd : Option Bytes := none
  fdMap : List (Fd × Fd) := []
  controllingPty : Option Fd := none
  newProcessGroup : Bool := true
  deriving Repr, DecidableEq, Inhabited

inductive SockDomain where
  | inet | inet6 | unix
  deriving Repr, Inhabited

def SockDomain.ctorIdx : SockDomain → Nat
  | .inet => 0 | .inet6 => 1 | .unix => 2
deriving instance DecidableEq for SockDomain
deriving instance BEq for SockDomain

inductive SockProto where
  | stream | dgram | icmpRaw | icmpDgram
  deriving Repr, Inhabited

def SockProto.ctorIdx : SockProto → Nat
  | .stream => 0 | .dgram => 1 | .icmpRaw => 2 | .icmpDgram => 3
deriving instance DecidableEq for SockProto
deriving instance BEq for SockProto

inductive SockAddr where
  | ipv4 (addr : Nat) (port : Nat)
  | ipv6 (addr : Bytes) (port : Nat)
  | unix (path : Bytes)
  deriving Repr, Inhabited

def SockAddr.ctorIdx : SockAddr → Nat
  | .ipv4 .. => 0 | .ipv6 .. => 1 | .unix _ => 2
deriving instance DecidableEq for SockAddr
deriving instance BEq for SockAddr

abbrev SockAddr.loopback (port : Nat) : SockAddr := .ipv4 0x7f000001 port

inductive TtyWhen where
  | now | drain | flush
  deriving Repr, Inhabited

def TtyWhen.ctorIdx : TtyWhen → Nat
  | .now => 0 | .drain => 1 | .flush => 2
deriving instance DecidableEq for TtyWhen
deriving instance BEq for TtyWhen

end LojitaCtx.Posix

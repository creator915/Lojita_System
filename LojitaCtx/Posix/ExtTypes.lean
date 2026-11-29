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

structure SpawnSpec where
  program : Bytes
  argv : List Bytes
  envOverride : Option (List (Bytes × Bytes)) := none
  cwd : Option Bytes := none
  fdMap : List (Fd × Fd) := []
  controllingPty : Option Fd := none
  newProcessGroup : Bool := true
  deriving Repr, DecidableEq, Inhabited

inductive SockAddr where
  | loopback (port : Nat)
  | unix (path : Bytes)
  deriving Repr, Inhabited

def SockAddr.ctorIdx : SockAddr → Nat
  | .loopback _ => 0 | .unix _ => 1
deriving instance DecidableEq for SockAddr
deriving instance BEq for SockAddr

inductive TtyWhen where
  | now | drain | flush
  deriving Repr, Inhabited

def TtyWhen.ctorIdx : TtyWhen → Nat
  | .now => 0 | .drain => 1 | .flush => 2
deriving instance DecidableEq for TtyWhen
deriving instance BEq for TtyWhen

end LojitaCtx.Posix

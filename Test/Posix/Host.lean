import Lojita.Runtime.WorldRunner

open LojitaCtx.Posix

private instance : Repr ByteArray where
  reprPrec b prec := reprPrec b.data prec

private def call (op : SysOp) := Lojita.Runtime.WorldRunner.perform [] op

private def expect {α : Type} [DecidableEq α] [Repr α] (label : String) (actual expected : α) : IO Unit :=
  unless actual = expected do throw (IO.userError s!"{label}: got {repr actual}, expected {repr expected}")

private def ok (op : SysOp) : IO op.Result := do
  match ← call op with
  | .ok x => return x
  | .err e => throw (IO.userError s!"{repr op}: errno {e.code}")
  | .wouldBlock _ => throw (IO.userError s!"{repr op}: unexpected blocked result")

def main : IO Unit := IO.FS.withTempDir fun dir => do
  let name : Bytes := [102,255]
  let link : Bytes := [108]
  let moved : Bytes := [109]
  let parent ← ok (.openat none dir.toString.toUTF8.data.toList {directory := true} 0)
  let fd ← ok (.openat (some parent) name {create := true,access := .readWrite} 0o600)
  let data : Bytes := [0,255,10,9]
  expect (α := Nat) "write" (← ok (.write fd data.toByteArray)) 4
  expect (α := Nat) "pwrite" (← ok (.pwrite fd ⟨#[42]⟩ 1)) 1
  expect (α := Nat) "offset after pwrite" (← ok (.lseek fd 0 .cur)) 4
  expect (α := ByteArray) "pread" (← ok (.pread fd 4 0)) ⟨#[0,42,10,9]⟩
  let st ← ok (.fstat fd)
  expect (α := FileKind) "file kind" st.kind .regular
  expect (α := Nat) "file size" st.size 4
  expect (α := Nat) "mode" st.mode 0o600
  let _ ← ok (.symlinkat name (some parent) link)
  expect (α := Bytes) "raw symlink target" (← ok (.readlinkat (some parent) link)) name
  expect (α := FileKind) "raw symlink stat" (← ok (.fstatat (some parent) link false)).kind .symlink
  let _ ← ok (.renameat (some parent) name (some parent) moved)
  expect (α := Ret StatObs) "dangling link" (← call (.fstatat (some parent) link true)) (.err .ENOENT)
  expect (α := Ret Nat) "embedded NUL" (← call (.openat (some parent) [102,0,120] {} 0)) (.err .EINVAL)
  let _ ← ok (.unlinkat (some parent) moved false)
  expect (α := Nat) "unlinked inode" (← ok (.fstat fd)).nlink 0
  expect (α := Nat) "alias" (← ok (.dup2 fd 47)) 47
  let _ ← ok (.lseek fd 1 .set)
  expect (α := ByteArray) "alias reads" (← ok (.read 47 2)) ⟨#[42,10]⟩
  expect (α := Nat) "alias offset" (← ok (.lseek fd 0 .cur)) 3
  let (reader,writer) ← ok (.pipe2 true true)
  expect (α := Ret ByteArray) "would block" (← call (.read reader 1)) (.err .EAGAIN)
  expect (α := List Nat) "poll" (← ok (.ppoll [⟨reader,1⟩,⟨writer,4⟩] (some 0) false)) [0,4]
  expect (α := Nat) "pipe write" (← ok (.write writer ⟨#[255]⟩)) 1
  let _ ← ok (.close writer)
  expect (α := List Nat) "poll after close" (← ok (.ppoll [⟨reader,1⟩] (some 0) false)) [17]
  expect (α := ByteArray) "pipe data" (← ok (.read reader 10)) ⟨#[255]⟩
  expect (α := ByteArray) "EOF" (← ok (.read reader 10)) ⟨#[]⟩
  expect (α := Bool) "ordinary fd isatty" (← ok (.isatty reader)) false
  expect (α := Ret Termios) "termios error" (← call (.tcgetattr reader)) (.err .ENOTTY)
  let _ ← ok (.setNonblock reader false)
  let _ ← ok (.setCloexec fd true)
  for n in [reader,47,fd,parent] do discard <| ok (.close n)
  let now : Nat ← ok .clockGettime
  let _ ← ok (.nanosleep 1000000)
  let later : Nat ← ok .clockGettime
  unless later ≥ now + 1000000 do throw (IO.userError "monotonic clock did not advance")
  -- Extended Ubuntu 24 6-subsystem checks
  let wall : Nat ← ok .clockRealtime
  unless wall > 1700000000000000000 do throw (IO.userError "realtime clock invalid")
  let rnd ← ok (.getrandom 32)
  expect (α := Nat) "getrandom len" rnd.size 32
  let sinfo ← ok .getSysInfo
  unless sinfo.pid > 0 && sinfo.nofileSoft ≥ 64 && !sinfo.sysname.isEmpty do
    throw (IO.userError "sysinfo invalid")
  let dirBytes := dir.toString.toUTF8.data.toList
  let dfd ← ok (.openat none dirBytes { directory := true, cloexec := true } 0)
  let f1 : Bytes := "alpha.txt".toUTF8.data.toList
  let f2 : Bytes := "beta.txt".toUTF8.data.toList
  let xfd ← ok (.openat (some dfd) f1 { create := true, access := .readWrite, cloexec := true } 0o644)
  expect (α := Nat) "write alpha" (← ok (.write xfd "hello-world".toUTF8)) 11
  let _ ← ok (.ftruncate xfd 5)
  let _ ← ok (.fchmod xfd 0o750)
  let _ ← ok (.utimensat (some xfd) none (.ns 123000000000) (.ns 456000000000) false)
  let _ ← ok (.flock xfd true false true)
  let _ ← ok (.flock xfd false true false)
  let xst ← ok (.fstat xfd)
  expect (α := Nat) "ftruncate size" xst.size 5
  expect (α := Nat) "fchmod mode" xst.mode 0o750
  expect (α := Nat) "utimens mtime" xst.mtimeNs 456000000000
  unless xst.blocks > 0 && xst.dev > 0 do throw (IO.userError "StatObs missing blocks/dev")
  let _ ← ok (.linkat (some dfd) f1 (some dfd) f2 false)
  expect (α := Ret Unit) "renameat2 noreplace" (← call (.renameat2 (some dfd) f1 (some dfd) f2 true false)) (.err .EEXIST)
  let ents ← ok (.getdents64 dfd 16)
  let names := ents.map (·.name)
  unless names.contains f1 && names.contains f2 do throw (IO.userError "getdents64 missed entries")
  let fss ← ok (.fstatfs dfd)
  unless fss.bsize > 0 && fss.blocks > 0 do throw (IO.userError "fstatfs invalid")
  -- inotify + ppoll
  let ifd ← ok (.inotifyInit true true)
  let wd ← ok (.inotifyAdd ifd dirBytes 0x3ff)
  let _ ← ok (.unlinkat (some dfd) f2 false)
  expect (α := List Nat) "inotify readable" (← ok (.ppoll [⟨ifd, 1⟩] (some 50) false)) [1]
  let ibytes ← ok (.read ifd 512)
  unless ibytes.size ≥ 16 do throw (IO.userError "inotify event empty")
  let _ ← ok (.inotifyRm ifd wd)
  -- openpty + spawn + pidfd ppoll + waitChild
  let (mpty, spty) ← ok (.openpty true true)
  expect (α := Bool) "pty slave isatty" (← ok (.isatty spty)) true
  let cmd := "printf 'PTY_OK'; exit 7".toUTF8.data.toList
  let cfd ← ok (.spawn {
    program := "/bin/sh".toUTF8.data.toList,
    argv := ["sh", "-c"].map (·.toUTF8.data.toList) ++ [cmd],
    fdMap := [(spty, 0), (spty, 1), (spty, 2)],
    controllingPty := some spty
  })
  let _ ← ok (.close spty)
  let _ ← ok (.ppoll [⟨cfd, 1⟩] (some 2000) false)
  let wst ← ok (.waitChildUsage cfd true)
  let some reap := wst | throw (IO.userError "waitChildUsage returned none")
  expect (α := ExitStatus) "child exit 7" reap.status (.exited 7)
  unless reap.maxRssKb > 0 do throw (IO.userError "waitChildUsage missing maxRssKb")
  let ptyOut ← ok (.read mpty 64)
  expect (α := ByteArray) "pty child output" ptyOut "PTY_OK".toUTF8
  -- mkfifoat + xattrs (set / get / list / remove)
  let fifoName : Bytes := "pipe.fifo".toUTF8.data.toList
  let _ ← ok (.mkfifoat (some dfd) fifoName 0o600)
  expect (α := FileKind) "mkfifoat kind" (← ok (.fstatat (some dfd) fifoName false)).kind .fifo
  let attrKey : Bytes := "user.lojita_bin".toUTF8.data.toList
  let attrVal : ByteArray := ⟨#[0, 1, 42, 255]⟩
  let _ ← ok (.setxattr (some xfd) [] attrKey (some attrVal) 0 true)
  expect (α := ByteArray) "fgetxattr" (← ok (.getxattr (some xfd) [] attrKey true)) attrVal
  let xlist ← ok (.listxattr (some xfd) [] true)
  unless xlist.size ≥ attrKey.length do throw (IO.userError "flistxattr missing key")
  let _ ← ok (.setxattr (some xfd) [] attrKey none 0 true)
  expect (α := Ret ByteArray) "removed xattr ENODATA" (← call (.getxattr (some xfd) [] attrKey true)) (.err (.other 61))
  -- AF_UNIX server + client socket
  let sockPath := (dir.toString ++ "/srv.sock").toUTF8.data.toList
  let srv ← ok (.socketEx true false true true)
  let _ ← ok (.bindSock srv (.unix sockPath))
  let _ ← ok (.listenSock srv 4)
  let cli ← ok (.socketEx true false true true)
  let _ ← ok (.connectSock cli (.unix sockPath))
  let acc ← ok (.acceptSock srv true true)
  expect (α := Nat) "getSockError" (← ok (.getSockError cli)) 0
  expect (α := Nat) "unix send" (← ok (.sendtoSock cli "ping".toUTF8 none)) 4
  expect (α := ByteArray) "unix recv" (← ok (.recvfromSock acc 16)).1 "ping".toUTF8
  -- IPv6 Loopback UDP + recvfromSock peer SockAddr
  let v6Loop : Bytes := List.replicate 15 0 ++ [1]
  let uSrv ← ok (.socketProto .inet6 .dgram true true)
  let _ ← ok (.bindSock uSrv (.ipv6 v6Loop 0))
  let .ipv6 _ uPort ← ok (.getSockAddr uSrv false) | throw (IO.userError "expected ipv6 bound addr")
  let uCli ← ok (.socketProto .inet6 .dgram true true)
  expect (α := Nat) "udp6 sendto" (← ok (.sendtoSock uCli "quic".toUTF8 (some (.ipv6 v6Loop uPort)))) 4
  let (uMsg, uPeer?) ← ok (.recvfromSock uSrv 64)
  expect (α := ByteArray) "udp6 payload" uMsg "quic".toUTF8
  let .some (.ipv6 peerIp peerPort) := uPeer? | throw (IO.userError "recvfromSock missing ipv6 peer")
  expect (α := Bytes) "udp6 peer ip" peerIp v6Loop
  unless peerPort > 0 do throw (IO.userError "udp6 peer port 0")
  let _ ← ok .takeSignals
  for h in [uCli, uSrv, acc, cli, srv, cfd, mpty, ifd, xfd, dfd] do discard <| ok (.close h)
  IO.println "Native POSIX ABI passed all 6 Ubuntu-24 subsystems + xattr/mkfifo/IPv6-UDP-peer/waitChildUsage/takeSignals."

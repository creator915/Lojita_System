import Lojita.Runtime.WorldRunner

open LojitaCtx.Posix

namespace BackendBridge

private theorem hasFd : Cap.fdIoCap ∈ CoreCaps := by decide
private theorem hasFs : Cap.fsPathCap ∈ CoreCaps := by decide
private theorem hasTty : Cap.ttyCap ∈ CoreCaps := by decide
private theorem hasNet : Cap.netCap ∈ CoreCaps := by decide
private theorem hasClk : Cap.clockCap ∈ CoreCaps := by decide
private theorem hasEnv : Cap.envCap ∈ CoreCaps := by decide
private theorem hasProc : Cap.procCap ∈ CoreCaps := by decide

private def ctrlFd : Fd := 199

private def u32 (bs : ByteArray) (off : Nat) : Nat :=
  bs[off]!.toNat + (bs[off+1]!.toNat <<< 8) + (bs[off+2]!.toNat <<< 16) + (bs[off+3]!.toNat <<< 24)

private def u64 (bs : ByteArray) (off : Nat) : Nat :=
  u32 bs off + (u32 bs (off + 4) <<< 32)

private def putU32 (v : Nat) : Bytes :=
  [(v &&& 255).toUInt8, ((v >>> 8) &&& 255).toUInt8, ((v >>> 16) &&& 255).toUInt8, ((v >>> 24) &&& 255).toUInt8]

private def putU64 (v : Nat) : Bytes :=
  putU32 v ++ putU32 (v >>> 32)

private def readExact (n : Nat) : Nat → ByteArray → FreeSys CoreCaps (Option ByteArray)
  | 0, acc => pure (if acc.size == n then some acc else none)
  | fuel + 1, acc => do
    if acc.size ≥ n then return some acc
    match ← FreeSys.call (.read ctrlFd (n - acc.size)) hasFd with
    | .ok (chunk : ByteArray) =>
      if chunk.isEmpty then return none
      readExact n fuel (if acc.isEmpty then chunk else acc ++ chunk)
    | .err .EINTR => readExact n fuel acc
    | _ => return none

private def writeExact (bs : ByteArray) : Nat → Nat → FreeSys CoreCaps Bool
  | 0, off => pure (off ≥ bs.size)
  | fuel + 1, off => do
    if off ≥ bs.size then return true
    let rem := if off == 0 then bs else (bs.data.toList.drop off).toByteArray
    match ← FreeSys.call (.write ctrlFd rem) hasFd with
    | .ok (k : Nat) => writeExact bs fuel (off + k)
    | .err .EINTR => writeExact bs fuel off
    | _ => return false

private abbrev RpcReply := ByteArray × List Fd

private def mkReply (err : Nat) (v1 v2 : Nat := 0) (payload : ByteArray := .empty) (fds : List Fd := []) : RpcReply :=
  ((putU32 err ++ putU32 payload.size ++ putU64 v1 ++ putU64 v2).toByteArray ++ payload, fds)

private def wrapRet {α : Type} (r : Ret α) (onOk : α → RpcReply) : RpcReply :=
  match r with
  | .ok a => onOk a
  | .err e => mkReply e.code
  | .wouldBlock _ => mkReply 11 -- EAGAIN

private def parseOpenFlags (fl : Nat) : OpenFlags := {
  access := match fl &&& 3 with | 1 => .writeOnly | 2 => .readWrite | _ => .readOnly
  create := (fl &&& 64) != 0
  excl := (fl &&& 128) != 0
  trunc := (fl &&& 512) != 0
  append := (fl &&& 1024) != 0
  nonblock := (fl &&& 2048) != 0
  directory := (fl &&& 65536) != 0
  nofollow := (fl &&& 131072) != 0
  cloexec := (fl &&& 524288) != 0
}

private def parseDirFd (v : Nat) : DirFd :=
  if v == 0xffffffff || v == 4294967196 || v == 0xffffffffffffff9c then none else some v

private def kindMode : FileKind → Nat
  | .regular => 0o100000 | .directory => 0o040000 | .symlink => 0o120000
  | .fifo => 0o010000 | .tty => 0o020000 | .block => 0o060000 | .socket => 0o140000

private def kindDtype : FileKind → UInt8
  | .regular => 8 | .directory => 4 | .symlink => 10
  | .fifo => 1 | .tty => 2 | .block => 6 | .socket => 12

private def packStat (s : StatObs) : ByteArray :=
  (putU64 s.dev ++ putU64 s.ino ++ putU64 (kindMode s.kind ||| s.mode) ++
   putU64 s.nlink ++ putU64 s.uid ++ putU64 s.gid ++ putU64 s.rdev ++
   putU64 s.size ++ putU64 s.blocks ++ putU64 s.atimeNs ++
   putU64 s.mtimeNs ++ putU64 s.ctimeNs).toByteArray

private def packDirents (es : List DirEntry) : ByteArray :=
  (es.flatMap fun e => putU64 e.ino ++ [kindDtype e.kind] ++ putU32 e.name.length ++ e.name).toByteArray

private def parseTimeSpec (tag ns : Nat) : TimeSpec :=
  if tag == 0 then .omit else if tag == 1 then .now else .ns ns

private def parseAddr (kind port : Nat) (xb : Bytes) : SockAddr :=
  if kind == 1 then .unix xb
  else if kind == 2 then .ipv6 (xb.take 16) port
  else
    let ip := if xb.length ≥ 4 then
      (xb[0]!.toNat <<< 24) ||| (xb[1]!.toNat <<< 16) ||| (xb[2]!.toNat <<< 8) ||| xb[3]!.toNat
    else 0x7f000001
    .ipv4 ip port

private def packAddrReply (sa : SockAddr) : Nat × Nat × ByteArray :=
  match sa with
  | .ipv4 ip p =>
    (0, p, #[((ip >>> 24) &&& 255).toUInt8, ((ip >>> 16) &&& 255).toUInt8,
             ((ip >>> 8) &&& 255).toUInt8, (ip &&& 255).toUInt8] |> ByteArray.mk)
  | .unix up => (1, 0, up.toByteArray)
  | .ipv6 ip p => (2, p, ip.toByteArray)

private def dispatchRpc (op a b c : Nat) (x y : ByteArray) : FreeSys CoreCaps RpcReply := do
  match op with
  | 0 => return wrapRet (← FreeSys.call (.read a b) hasFd) fun bs => mkReply 0 bs.size 0 bs
  | 1 => return wrapRet (← FreeSys.call (.write a x) hasFd) fun n => mkReply 0 n
  | 2 => return wrapRet (← FreeSys.call (.pread a b c) hasFd) fun bs => mkReply 0 bs.size 0 bs
  | 3 => return wrapRet (← FreeSys.call (.pwrite a x c) hasFd) fun n => mkReply 0 n
  | 4 =>
    let off := (Int.ofNat (a &&& 0x7fffffffffffffff)) - (if (a >>> 63) != 0 then (Int.ofNat 1 <<< 63) else 0)
    let wh : Whence := match c with | 1 => .cur | 2 => .end | _ => .set
    return wrapRet (← FreeSys.call (.lseek b off wh) hasFd) fun n => mkReply 0 n
  | 5 => return wrapRet (← FreeSys.call (.close a) hasFd) fun _ => mkReply 0
  | 6 => return wrapRet (← FreeSys.call (.dup2 a b) hasFd) fun f => mkReply 0 f 0 .empty [f]
  | 7 => return wrapRet (← FreeSys.call (.setNonblock a (b != 0)) hasFd) fun _ => mkReply 0
  | 8 => return wrapRet (← FreeSys.call (.setCloexec a (b != 0)) hasFd) fun _ => mkReply 0
  | 9 => return wrapRet (← FreeSys.call (.pipe2 (a != 0) (b != 0)) hasFd) fun (r, w) => mkReply 0 r w .empty [r, w]
  | 10 =>
    let cnt := x.size / 8
    let reqs := (List.range cnt).map fun i => { fd := u32 x (8*i), events := u32 x (8*i + 4) }
    let tmo := if b != 0 then some a else none
    return wrapRet (← FreeSys.call (.ppoll reqs tmo (c != 0)) hasFd) fun masks =>
      mkReply 0 masks.length 0 (masks.flatMap putU32).toByteArray
  | 11 => return wrapRet (← FreeSys.call (.fstat a) hasFd) fun st => mkReply 0 0 0 (packStat st)
  | 12 => return wrapRet (← FreeSys.call (.openat (parseDirFd a) x.data.toList (parseOpenFlags b) c) hasFs) fun f => mkReply 0 f 0 .empty [f]
  | 13 => return wrapRet (← FreeSys.call (.mkdirat (parseDirFd a) x.data.toList b) hasFs) fun _ => mkReply 0
  | 14 => return wrapRet (← FreeSys.call (.unlinkat (parseDirFd a) x.data.toList (b != 0)) hasFs) fun _ => mkReply 0
  | 15 => return wrapRet (← FreeSys.call (.symlinkat x.data.toList (parseDirFd a) y.data.toList) hasFs) fun _ => mkReply 0
  | 16 => return wrapRet (← FreeSys.call (.renameat (parseDirFd a) x.data.toList (parseDirFd b) y.data.toList) hasFs) fun _ => mkReply 0
  | 17 => return wrapRet (← FreeSys.call (.readlinkat (parseDirFd a) x.data.toList) hasFs) fun bs => mkReply 0 bs.length 0 bs.toByteArray
  | 18 => return wrapRet (← FreeSys.call (.fstatat (parseDirFd a) x.data.toList (b != 0)) hasFs) fun st => mkReply 0 0 0 (packStat st)
  | 19 => return wrapRet (← FreeSys.call (.chdir x.data.toList) hasFs) fun _ => mkReply 0
  | 20 => return wrapRet (← FreeSys.call .getcwd hasFs) fun bs => mkReply 0 bs.length 0 bs.toByteArray
  | 21 =>
    return wrapRet (← FreeSys.call (.tcgetattr a) hasTty) fun t =>
      let bits := t.icanon.toNat + 2*t.echo.toNat + 4*t.isig.toNat + 8*t.icrnl.toNat + 16*t.opost.toNat
      mkReply 0 bits (t.vmin + (t.vtime <<< 8))
  | 22 =>
    let t : Termios := ⟨a.testBit 0, a.testBit 1, a.testBit 2, a.testBit 3, a.testBit 4, b &&& 255, (b >>> 8) &&& 255⟩
    let wh : TtyWhen := match c >>> 16 with | 1 => .drain | 2 => .flush | _ => .now
    return wrapRet (← FreeSys.call (.tcsetattrWhen (c &&& 0xffff) wh t) hasTty) fun _ => mkReply 0
  | 23 => return wrapRet (← FreeSys.call (.getWinsize a) hasTty) fun ws => mkReply 0 ws.rows ws.cols
  | 24 => return wrapRet (← FreeSys.call (.setWinsize a ⟨b, c⟩) hasTty) fun _ => mkReply 0
  | 25 => return wrapRet (← FreeSys.call (.isatty a) hasTty) fun ok => mkReply 0 ok.toNat
  | 26 => return wrapRet (← FreeSys.call (.socketStream (a != 0) (b != 0)) hasNet) fun f => mkReply 0 f 0 .empty [f]
  | 27 => return wrapRet (← FreeSys.call (.connectLoopback a b) hasNet) fun _ => mkReply 0
  | 28 => return wrapRet (← FreeSys.call (.shutdown a (b != 0) (c != 0)) hasNet) fun _ => mkReply 0
  | 29 => return wrapRet (← FreeSys.call .clockGettime hasClk) fun ns => mkReply 0 ns
  | 30 => return wrapRet (← FreeSys.call (.nanosleep a) hasClk) fun _ => mkReply 0
  | 33 => return wrapRet (← FreeSys.call (.dupMin a b (c != 0)) hasFd) fun f => mkReply 0 f 0 .empty [f]
  | 34 => return wrapRet (← FreeSys.call (.closeRange a b) hasFd) fun _ => mkReply 0
  | 35 => return wrapRet (← FreeSys.call (.getdents64 a b) hasFs) fun es => mkReply 0 es.length 0 (packDirents es)
  | 36 => return wrapRet (← FreeSys.call (.fchmod a b) hasFs) fun _ => mkReply 0
  | 37 => return wrapRet (← FreeSys.call (.fchmodat (parseDirFd a) x.data.toList b) hasFs) fun _ => mkReply 0
  | 38 => return wrapRet (← FreeSys.call (.umask a) hasFs) fun old => mkReply 0 old
  | 39 => return wrapRet (← FreeSys.call (.faccessat (parseDirFd a) x.data.toList b (c != 0)) hasFs) fun _ => mkReply 0
  | 40 => return wrapRet (← FreeSys.call (.ftruncate a b) hasFs) fun _ => mkReply 0
  | 41 => return wrapRet (← FreeSys.call (.fsync a (b != 0)) hasFs) fun _ => mkReply 0
  | 42 =>
    let atS := if x.size ≥ 16 then parseTimeSpec (u64 x 0) (u64 x 8) else .now
    let mtS := if x.size ≥ 32 then parseTimeSpec (u64 x 16) (u64 x 24) else .now
    let p? := if (b &&& 1) != 0 then some y.data.toList else none
    return wrapRet (← FreeSys.call (.utimensat (parseDirFd a) p? atS mtS ((b &&& 2) != 0)) hasFs) fun _ => mkReply 0
  | 43 => return wrapRet (← FreeSys.call (.fchdir a) hasFs) fun _ => mkReply 0
  | 44 => return wrapRet (← FreeSys.call (.renameat2 (parseDirFd a) x.data.toList (parseDirFd b) y.data.toList ((c &&& 1) != 0) ((c &&& 2) != 0)) hasFs) fun _ => mkReply 0
  | 45 => return wrapRet (← FreeSys.call (.flock a ((b &&& 1) != 0) ((b &&& 2) != 0) ((b &&& 4) != 0)) hasFs) fun _ => mkReply 0
  | 46 => return wrapRet (← FreeSys.call (.linkat (parseDirFd a) x.data.toList (parseDirFd b) y.data.toList (c != 0)) hasFs) fun _ => mkReply 0
  | 47 =>
    return wrapRet (← FreeSys.call (.statfs x.data.toList) hasFs) fun s =>
      mkReply 0 s.bsize s.blocks (putU64 s.bfree ++ putU64 s.bavail ++ putU64 s.files ++ putU64 s.ffree).toByteArray
  | 48 =>
    return wrapRet (← FreeSys.call (.fstatfs a) hasFs) fun s =>
      mkReply 0 s.bsize s.blocks (putU64 s.bfree ++ putU64 s.bavail ++ putU64 s.files ++ putU64 s.ffree).toByteArray
  | 49 => return wrapRet (← FreeSys.call (.inotifyInit (a != 0) (b != 0)) hasFs) fun f => mkReply 0 f 0 .empty [f]
  | 50 => return wrapRet (← FreeSys.call (.inotifyAdd a x.data.toList b) hasFs) fun wd => mkReply 0 wd
  | 51 => return wrapRet (← FreeSys.call (.inotifyRm a b) hasFs) fun _ => mkReply 0
  | 52 => return wrapRet (← FreeSys.call (.openpty (a != 0) (b != 0)) hasTty) fun (m, s) => mkReply 0 m s .empty [m, s]
  | 54 => return wrapRet (← FreeSys.call (.tcflush a (b != 0) (c != 0)) hasTty) fun _ => mkReply 0
  | 57 =>
    return wrapRet (← FreeSys.call .getSysInfo hasEnv) fun (si : SysInfo) =>
      mkReply 0 si.pid si.nofileSoft
        (putU64 si.ppid ++ putU64 si.uid ++ putU64 si.euid ++ putU64 si.gid ++
         putU64 si.egid ++ putU64 si.nofileHard ++ putU64 si.cpuCount).toByteArray
  | 58 =>
    let xl := x.data.toList
    let pLen := if x.size ≥ 4 then u32 x 0 else 0
    let prog := (xl.drop 4).take pLen
    let cOff := 4 + pLen
    let cLen := if x.size ≥ cOff + 4 then u32 x cOff else 0
    let cwdB := (xl.drop (cOff + 4)).take cLen
    let aOff := cOff + 4 + cLen
    let argc := if x.size ≥ aOff + 4 then u32 x aOff else 0
    let rec parseArgs : Nat → Nat → List Bytes → List Bytes
      | 0, _, acc => acc.reverse
      | k + 1, pos, acc =>
        if pos + 4 > x.size then acc.reverse
        else
          let l := u32 x pos
          let arg := (xl.drop (pos + 4)).take l
          parseArgs k (pos + 4 + l) (arg :: acc)
    let argv := parseArgs argc (aOff + 4) []
    let nfd := y.size / 8
    let fdMap := (List.range nfd).map fun i => (u32 y (8 * i), u32 y (8 * i + 4))
    let spec : SpawnSpec := {
      program := prog, argv,
      cwd := if (a &&& 8) != 0 then some cwdB else none,
      fdMap,
      controllingPty := if (a &&& 2) != 0 then some b else none,
      newProcessGroup := (a &&& 1) != 0
    }
    return wrapRet (← FreeSys.call (.spawn spec) hasProc) fun (cfd : Fd) => mkReply 0 cfd 0 .empty [cfd]
  | 59 =>
    return wrapRet (← FreeSys.call (.waitChild a (b != 0)) hasProc) fun (st? : Option ExitStatus) =>
      match st? with
      | none => mkReply 0 0 0
      | some (.exited code) => mkReply 0 1 code
      | some (.signaled sig) => mkReply 0 2 sig
  | 60 => return wrapRet (← FreeSys.call (.killChild a b (c != 0)) hasProc) fun _ => mkReply 0
  | 61 => return wrapRet (← FreeSys.call (.socketEx ((a &&& 1) != 0) ((a &&& 2) != 0) (b != 0) (c != 0)) hasNet) fun f => mkReply 0 f 0 .empty [f]
  | 62 => return wrapRet (← FreeSys.call (.socketpair (a != 0) (b != 0) (c != 0)) hasNet) fun (f1, f2) => mkReply 0 f1 f2 .empty [f1, f2]
  | 63 => return wrapRet (← FreeSys.call (.bindSock a (parseAddr b c x.data.toList)) hasNet) fun _ => mkReply 0
  | 64 => return wrapRet (← FreeSys.call (.listenSock a b) hasNet) fun _ => mkReply 0
  | 65 => return wrapRet (← FreeSys.call (.acceptSock a (b != 0) (c != 0)) hasNet) fun f => mkReply 0 f 0 .empty [f]
  | 66 => return wrapRet (← FreeSys.call (.connectSock a (parseAddr b c x.data.toList)) hasNet) fun _ => mkReply 0
  | 67 =>
    return wrapRet (← FreeSys.call (.getSockAddr a (b != 0)) hasNet) fun sa =>
      let (k, p, raw) := packAddrReply sa
      mkReply 0 k p raw
  | 68 => return wrapRet (← FreeSys.call (.setSockOptBool a b (c != 0)) hasNet) fun _ => mkReply 0
  | 69 =>
    let addr? := if b == 0 then none else some (parseAddr (b - 1) c y.data.toList)
    return wrapRet (← FreeSys.call (.sendtoSock a x addr?) hasNet) fun n => mkReply 0 n
  | 70 =>
    return wrapRet (← FreeSys.call (.recvfromSock a b) hasNet) fun (bs, peer?) =>
      match peer? with
      | none => mkReply 0 bs.size 0 bs
      | some sa =>
        let (k, p, raw) := packAddrReply sa
        mkReply 0 bs.size ((k + 1) ||| (p <<< 8) ||| (raw.size <<< 32)) (bs ++ raw)
  | 71 => return wrapRet (← FreeSys.call .clockRealtime hasClk) fun ns => mkReply 0 ns
  | 72 => return wrapRet (← FreeSys.call (.getrandom a) hasClk) fun bs => mkReply 0 bs.size 0 bs
  | 74 => return wrapRet (← FreeSys.call (.mkfifoat (parseDirFd a) x.data.toList b) hasFs) fun _ => mkReply 0
  | 75 =>
    let fd? := if a == 0 then none else some (a - 1)
    return wrapRet (← FreeSys.call (.getxattr fd? x.data.toList y.data.toList (b != 0)) hasFs) fun bs =>
      mkReply 0 bs.size 0 bs
  | 76 =>
    let fd? := if a == 0 then none else some (a - 1)
    let xl := x.data.toList
    let pLen := if x.size ≥ 4 then u32 x 0 else 0
    let pathB := (xl.drop 4).take pLen
    let nameB := xl.drop (4 + pLen)
    let val? := if b == 0xffff then none else some y
    return wrapRet (← FreeSys.call (.setxattr fd? pathB nameB val? b (c != 0)) hasFs) fun _ => mkReply 0
  | 77 =>
    let fd? := if a == 0 then none else some (a - 1)
    return wrapRet (← FreeSys.call (.listxattr fd? x.data.toList (b != 0)) hasFs) fun bs =>
      mkReply 0 bs.size 0 bs
  | 78 =>
    let dom : SockDomain := match a with | 1 => .inet6 | 2 => .unix | _ => .inet
    let pr : SockProto := match b with | 1 => .dgram | 2 => .icmpRaw | 3 => .icmpDgram | _ => .stream
    return wrapRet (← FreeSys.call (.socketProto dom pr ((c &&& 1) != 0) ((c &&& 2) != 0)) hasNet) fun f =>
      mkReply 0 f 0 .empty [f]
  | 79 => return wrapRet (← FreeSys.call (.getSockError a) hasNet) fun err => mkReply 0 err
  | _ => return mkReply 38

def bridgeApp : PosixMachine CoreCaps Unit UInt32 :=
  ⟨(), fun _ => do
    let some hdr ← readExact 40 1024 .empty | return .inr 0
    let op := u64 hdr 0
    if op == 99 then return .inr 0
    let a := u64 hdr 8
    let b := u64 hdr 16
    let c := u64 hdr 24
    let xlen := u32 hdr 32
    let ylen := u32 hdr 36
    let some xb ← (if xlen == 0 then pure (some .empty) else readExact xlen (xlen + 1024) .empty) | return .inr 1
    let some yb ← (if ylen == 0 then pure (some .empty) else readExact ylen (ylen + 1024) .empty) | return .inr 1
    let (resp, fds) ← dispatchRpc op a b c xb yb
    if fds.isEmpty then
      let okW ← writeExact resp (resp.size + 1024) 0
      if !okW then return .inr 1
    else
      match ← FreeSys.call (.sendFds ctrlFd resp fds) hasNet with
      | .ok _ => pure ()
      | _ => return .inr 1
    return .inl ()⟩

end BackendBridge

def main (args : List String) : IO UInt32 :=
  Lojita.Runtime.WorldRunner.run BackendBridge.bridgeApp args

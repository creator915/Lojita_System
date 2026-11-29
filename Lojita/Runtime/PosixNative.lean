import LojitaCtx.Posix.Program

namespace Lojita.Runtime.PosixNative
open LojitaCtx.Posix

structure Reply where
  error : Nat
  value : Nat
  data : ByteArray
  deriving Inhabited

@[extern "lojita_posix_call"]
private opaque raw (op : UInt32) (a b c : UInt64) (x y : @& ByteArray) : IO Reply

def invoke (op : UInt32) (a b c : Nat := 0) (x y : ByteArray := .empty) : IO Reply :=
  raw op a.toUInt64 b.toUInt64 c.toUInt64 x y

def Reply.result {α : Type} (r : Reply) (f : Reply → α) : Ret α :=
  if r.error = 0 then .ok (f r) else .err (Errno.decode r.error)

def Reply.unit (r : Reply) : Ret Unit := r.result (fun _ => ())
def Reply.number (r : Reply) : Ret Nat := r.result Reply.value
def Reply.packed (r : Reply) : Ret ByteArray := r.result Reply.data
def Reply.bytes (r : Reply) : Ret Bytes := r.result (fun s => s.data.data.toList)

def word (bytes : ByteArray) (start width : Nat) : Nat :=
  (List.range width).foldl (fun n i => n + (bytes[start+i]!.toNat <<< (8*i))) 0

def encodeWord (n width : Nat) : Bytes :=
  (List.range width).map fun i => (n >>> (8*i)).toUInt8

def fdArg (n : Fd) : Nat := min n 2147483647
def dirArg : DirFd → Nat
  | none => 4294967196 -- AT_FDCWD (-100)
  | some n => fdArg n

def flags (f : OpenFlags) : Nat :=
  let access := match f.access with | .readOnly => 0 | .writeOnly => 1 | .readWrite => 2
  access + f.create.toNat*64 + f.excl.toNat*128 + f.trunc.toNat*512 + f.append.toNat*1024 +
    f.nonblock.toNat*2048 + f.directory.toNat*65536 + f.nofollow.toNat*131072 + f.cloexec.toNat*524288

def ttyBits (t : Termios) : Nat :=
  t.icanon.toNat + 2*t.echo.toNat + 4*t.isig.toNat + 8*t.icrnl.toNat + 16*t.opost.toNat +
    ((t.vmin &&& 255) <<< 8) + ((t.vtime &&& 255) <<< 16) + (1 <<< 24)

def fromBits (v : Nat) : Termios :=
  ⟨v.testBit 0, v.testBit 1, v.testBit 2, v.testBit 3, v.testBit 4, (v >>> 8) &&& 255, (v >>> 16) &&& 255⟩

def stat (r : Reply) : Ret StatObs := Id.run do
  if r.error != 0 then return .err (Errno.decode r.error)
  let w := fun i => word r.data (8*i) 8
  let kind : FileKind ← match w 1 with
    | 32768 => pure .regular | 16384 => pure .directory | 40960 => pure .symlink
    | 4096 | 0 => pure .fifo | 8192 => pure .tty | 49152 => pure .socket | 24576 => pure .block
    | _ => return .err .EOPNOTSUPP
  return .ok {
    ino := w 0, kind, mode := w 2, nlink := w 3, size := w 4,
    dev := w 5, rdev := w 6, uid := w 7, gid := w 8, blocks := w 9,
    atimeNs := w 10, mtimeNs := w 11, ctimeNs := w 12
  }

def pathCall (op : UInt32) (a : Nat) (path : Bytes) (b c : Nat := 0) (other : Bytes := []) : IO Reply :=
  if path.contains 0 || other.contains 0 then pure ⟨22,0,.empty⟩
  else invoke op a b c ((path ++ [0]).toByteArray) ((other ++ [0]).toByteArray)

def dtypeToKind : Nat → FileKind
  | 4 => .directory | 10 => .symlink | 1 => .fifo | 2 => .tty | 6 => .block | 12 => .socket | _ => .regular

def decodeDirents (r : Reply) : Ret (List DirEntry) :=
  r.result fun v => Id.run do
    let bs := v.data
    let mut pos := 0
    let mut out : Array DirEntry := #[]
    for _ in [:v.value] do
      if pos + 11 > bs.size then break
      let ino := word bs pos 8
      let dt := bs[pos + 8]!.toNat
      let nlen := word bs (pos + 9) 2
      pos := pos + 11
      if pos + nlen > bs.size then break
      let name := (bs.extract pos (pos + nlen)).data.toList
      pos := pos + nlen
      out := out.push { ino, kind := dtypeToKind dt, name }
    return out.toList

def decodeFsStats (r : Reply) : Ret FsStats :=
  r.result fun v =>
    let w := fun i => word v.data (8 * i) 8
    { bsize := w 0, blocks := w 1, bfree := w 2, bavail := w 3, files := w 4, ffree := w 5 }

def decodeSysInfo (r : Reply) : Ret SysInfo :=
  r.result fun v => Id.run do
    let bs := v.data
    let w := fun i => word bs (8 * i) 8
    let mut off := 72
    let readStr (start : Nat) : Bytes × Nat :=
      if start + 2 > bs.size then ([], start)
      else
        let n := word bs start 2
        let e := min (start + 2 + n) bs.size
        ((bs.extract (start + 2) e).data.toList, e)
    let (s1, o1) := readStr off
    let (s2, o2) := readStr o1
    let (s3, _) := readStr o2
    return {
      pid := w 0, ppid := w 1, uid := w 2, euid := w 3, gid := w 4, egid := w 5,
      nofileSoft := w 6, nofileHard := w 7, cpuCount := w 8,
      sysname := s1, release := s2, machine := s3
    }

def decodeEnviron (r : Reply) : Ret (List (Bytes × Bytes)) :=
  r.result fun v => Id.run do
    let bs := v.data
    let mut pos := 0
    let mut out : Array (Bytes × Bytes) := #[]
    for _ in [:v.value] do
      if pos + 8 > bs.size then break
      let kl := word bs pos 4
      let vl := word bs (pos + 4) 4
      pos := pos + 8
      if pos + kl + vl > bs.size then break
      let k := (bs.extract pos (pos + kl)).data.toList
      let val := (bs.extract (pos + kl) (pos + kl + vl)).data.toList
      pos := pos + kl + vl
      out := out.push (k, val)
    return out.toList

def encodeTimeSpec : TimeSpec → Bytes
  | .omit => encodeWord 0 8 ++ encodeWord 0 8
  | .now => encodeWord 1 8 ++ encodeWord 0 8
  | .ns v => encodeWord 2 8 ++ encodeWord v 8

def callUtimens (dir : DirFd) (path : Option Bytes) (atS mtS : TimeSpec) (follow : Bool) : IO (Ret Unit) := do
  let tsBytes := (encodeTimeSpec atS ++ encodeTimeSpec mtS).toByteArray
  match path with
  | none =>
    let some fd := dir | return .err .EINVAL
    return (← invoke 43 (fdArg fd) (if follow then 2 else 0) 0 tsBytes .empty).unit
  | some p =>
    if p.contains 0 then return .err .EINVAL
    let b := 1 + (if follow then 2 else 0)
    return (← invoke 43 (dirArg dir) b 0 tsBytes (p ++ [0]).toByteArray).unit

def callSpawn (spec : SpawnSpec) : IO (Ret Fd) := do
  if spec.program.isEmpty || spec.program.contains 0 then return .err .EINVAL
  if spec.argv.any (·.contains 0) then return .err .EINVAL
  let cwdBytes := spec.cwd.getD []
  if cwdBytes.contains 0 then return .err .EINVAL
  let envPairs := spec.envOverride.getD []
  if envPairs.any (fun (k, v) => k.contains 0 || k.contains 61 || v.contains 0) then return .err .EINVAL
  let fl := spec.newProcessGroup.toNat +
    (if spec.controllingPty.isSome then 2 else 0) +
    (if spec.envOverride.isSome then 4 else 0) +
    (if spec.cwd.isSome then 8 else 0)
  let ptyFd := match spec.controllingPty with | some f => fdArg f | none => 0
  let argvFlat := spec.argv.flatMap (· ++ [0])
  let envFlat := envPairs.flatMap fun (k, v) => k ++ [61] ++ v ++ [0]
  let xList : Bytes :=
    spec.program ++ [0] ++ cwdBytes ++ [0] ++
    encodeWord spec.argv.length 4 ++ argvFlat ++
    encodeWord envPairs.length 4 ++ envFlat
  let yList : Bytes := spec.fdMap.flatMap fun (s, d) => encodeWord (fdArg s) 4 ++ encodeWord (fdArg d) 4
  return (← invoke 58 fl ptyFd 0 xList.toByteArray yList.toByteArray).number

def decodeWait (r : Reply) : Ret (Option ExitStatus) :=
  r.result fun v =>
    let tag := v.value &&& 255
    let payload := v.value >>> 8
    if tag == 0 then none
    else if tag == 1 then some (.exited payload)
    else some (.signaled payload)

def callSockAddrOp (code : UInt32) (fd : Fd) (addr : SockAddr) : IO (Ret Unit) :=
  match addr with
  | .loopback port =>
    if port > 65535 then pure (.err .EINVAL)
    else return (← invoke code (fdArg fd) 0 port).unit
  | .unix p =>
    if p.isEmpty || p.contains 0 then pure (.err .EINVAL)
    else return (← invoke code (fdArg fd) 1 0 (p ++ [0]).toByteArray).unit

def decodeSockAddr (r : Reply) : Ret SockAddr :=
  r.result fun v =>
    if v.value == 65536 then .unix v.data.data.toList
    else .loopback v.value

def callSendto (fd : Fd) (bs : ByteArray) (addr : Option SockAddr) : IO (Ret Nat) :=
  match addr with
  | none => return (← invoke 69 (fdArg fd) 0 0 bs).number
  | some (.loopback port) =>
    if port > 65535 then pure (.err .EINVAL)
    else return (← invoke 69 (fdArg fd) 1 port bs).number
  | some (.unix p) =>
    if p.isEmpty || p.contains 0 then pure (.err .EINVAL)
    else return (← invoke 69 (fdArg fd) 2 0 bs (p ++ [0]).toByteArray).number

end Lojita.Runtime.PosixNative

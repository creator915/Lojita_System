import LojitaCtx.Posix.Kernel.FdIo
import LojitaCtx.Posix.Vfs.Ops

namespace LojitaCtx.Posix

def openTarget (t : InodeTable) (ino : InodeId) : KernelTarget :=
  match (t.nodes[ino]?).map Inode.payload with
  | some (.pty id) => .pty id false
  | some (.pipe id) => .pipe id false
  | some (.sock id) => .sock id
  | _ => .inode ino

def fdDupMin (m : Machine) (src minFd : Fd) (cloexec : Bool) : Except Errno (Transition Fd) := do
  let (id, _) ← m.lookup src
  if minFd ≥ m.proc.limit then throw .EINVAL
  let span := m.proc.limit - minFd
  let some dst := (List.range span).find? (fun k => !m.fds.contains (minFd + k))
    | throw .EMFILE
  let outFd := minFd + dst
  return (.ok outFd, m.setFds (m.fds.insert outFd ⟨id, cloexec⟩))

def eraseManyFds (m : Machine) : List Nat → Machine
  | [] => m
  | fd :: rest => eraseManyFds (m.setFds (m.fds.erase fd)) rest

def fdCloseRange (m : Machine) (first last : Fd) : Except Errno (Transition Unit) := do
  if first > last then throw .EINVAL
  let victims := m.fds.toList.filterMap fun (k, _) =>
    if first ≤ k && k ≤ last && k < m.proc.limit then some k else none
  return (.ok (), eraseManyFds m victims)

def sysGetdents (m : Machine) (fd maxEntries : Nat) : Except Errno (Transition (List DirEntry)) := do
  let (id, d) ← m.lookup fd
  let .inode ino := d.target | throw .ENOTDIR
  let (entries, nextOff) ← vfsGetdents m.kernel.vfs ino d.offset maxEntries
  return (.ok entries, m.setDesc id { d with offset := nextOff })

def sysFchmod (m : Machine) (fd : Fd) (mode : FileMode) : Except Errno (Transition Unit) := do
  let (_, d) ← m.lookup fd
  let .inode ino := d.target | throw .EINVAL
  return (.ok (), m.setVfs (← vfsFchmod m.kernel.vfs ino mode))

def sysFtruncate (m : Machine) (fd : Fd) (size : Nat) : Except Errno (Transition Unit) := do
  let (_, d) ← m.lookup fd
  if d.flags.access == .readOnly then throw .EINVAL
  let .inode ino := d.target | throw .EINVAL
  return (.ok (), m.setVfs (← vfsFtruncate m.kernel.vfs ino size))

def sysUtimensat (m : Machine) (dir : DirFd) (path : Option Bytes)
    (atSpec mtSpec : TimeSpec) (follow : Bool) : Except Errno (Transition Unit) := do
  let ino ← match path with
    | some p => do
      let start ← m.dirStart dir p
      resolveAt m.kernel.vfs m.proc.root start 40 p (follow || p.getLast? == some 47)
    | none => do
      let some fd := dir | throw .EINVAL
      let (_, d) ← m.lookup fd
      let .inode i := d.target | throw .EINVAL
      pure i
  return (.ok (), m.setVfs (← vfsUtimens m.kernel.vfs ino m.kernel.wallClock atSpec mtSpec))

def sysFchdir (m : Machine) (fd : Fd) : Except Errno (Transition Unit) := do
  let (_, d) ← m.lookup fd
  let .inode ino := d.target | throw .ENOTDIR
  discard <| m.kernel.vfs.directory ino
  return (.ok (), { m with proc := { m.proc with cwd := ino } })

def sysFlock (m : Machine) (fd : Fd) (exclusive unlock nonblock : Bool) :
    Except Errno (Transition Unit) := do
  let (_, d) ← m.lookup fd
  let .inode ino := d.target | return (.ok (), m)
  if unlock then
    return (.ok (), { m with kernel := { m.kernel with locks := m.kernel.locks.erase ino } })
  match m.kernel.locks[ino]? with
  | some heldEx =>
    if heldEx || exclusive then
      return (if nonblock then .err .EAGAIN else .wouldBlock .writable, m)
    return (.ok (), m)
  | none =>
    return (.ok (), { m with kernel := { m.kernel with locks := m.kernel.locks.insert ino exclusive } })

def sysInotifyInit (m : Machine) (nb ce : Bool) : Except Errno (Transition Fd) := do
  let id := tableFresh m.kernel.inotifies
  let m₁ := m.setInotify id {}
  let (fd, m₂) ← m₁.allocate (.inotify id) { access := .readOnly, nonblock := nb, cloexec := ce }
  return (.ok fd, m₂)

def sysInotifyAdd (m : Machine) (ifd : Fd) (path : Bytes) (_mask : Nat) :
    Except Errno (Transition WatchId) := do
  let (_, d) ← m.lookup ifd
  let .inotify id := d.target | throw .EINVAL
  let some st := m.kernel.inotifies[id]? | throw .EBADF
  let start ← m.dirStart none path
  discard <| resolveAt m.kernel.vfs m.proc.root start 40 path true
  let wd := tableFresh st.watches
  return (.ok wd, m.setInotify id { st with watches := st.watches.insert wd path })

def sysInotifyRm (m : Machine) (ifd : Fd) (wd : WatchId) : Except Errno (Transition Unit) := do
  let (_, d) ← m.lookup ifd
  let .inotify id := d.target | throw .EINVAL
  let some st := m.kernel.inotifies[id]? | throw .EBADF
  if !st.watches.contains wd then throw .EINVAL
  return (.ok (), m.setInotify id { st with watches := st.watches.erase wd })

def sysOpenpty (m : Machine) (nb ce : Bool) : Except Errno (Transition (Fd × Fd)) := do
  let id := tableFresh m.kernel.ptys
  let flags : OpenFlags := { access := .readWrite, nonblock := nb, cloexec := ce }
  let (master, m₁) ← (m.setPty id {}).allocate (.pty id true) flags
  let (slave, m₂) ← m₁.allocate (.pty id false) flags
  return (.ok (master, slave), m₂)

def sysTcflush (m : Machine) (fd : Fd) (inQ outQ : Bool) : Except Errno (Transition Unit) := do
  let (_, d) ← m.lookup fd
  let .pty id _ := d.target | throw .ENOTTY
  let some tty := m.kernel.ptys[id]? | throw .EBADF
  let tty' := { tty with
    editing := if inQ then [] else tty.editing,
    records := if inQ then [] else tty.records,
    toSlave := if inQ then { tty.toSlave with pendingBytes := [] } else tty.toSlave,
    toMaster := if outQ then { tty.toMaster with pendingBytes := [] } else tty.toMaster }
  return (.ok (), m.setPty id tty')

def aliasChildFds (m : Machine) (base : Nat) : List (Fd × Fd) → Except Errno (List Nat × Machine)
  | [] => .ok ([], m)
  | (pfd, _) :: rest => do
    let (ofd, _) ← m.lookup pfd
    let m₁ := m.setFds (m.fds.insert base ⟨ofd, true⟩)
    let (slots, m₂) ← aliasChildFds m₁ (base + 1) rest
    return (base :: slots, m₂)

def checkControllingPty (m : Machine) : Option Fd → Except Errno Unit
  | none => .ok ()
  | some ptyFd => do
    let (_, d) ← m.lookup ptyFd
    let .pty _ _ := d.target | throw .ENOTTY
    return ()

def sysSpawn (m : Machine) (spec : SpawnSpec) : Except Errno (Transition Fd) := do
  if spec.program.isEmpty || spec.program.contains 0 then throw .EINVAL
  checkControllingPty m spec.controllingPty
  let cid := tableFresh m.kernel.children
  let baseSlot := 1000000 + cid * 64
  let (slots, m₁) ← aliasChildFds m baseSlot spec.fdMap
  let m₂ := m₁.setChild cid { heldSlots := slots, status := none }
  let (cfd, m₃) ← m₂.allocate (.child cid) { access := .readOnly, cloexec := true }
  return (.ok cfd, m₃)

def sysWaitChild (m : Machine) (cfd : Fd) (nohang : Bool) :
    Except Errno (Transition (Option ExitStatus)) := do
  let (_, d) ← m.lookup cfd
  let .child cid := d.target | throw .EINVAL
  let some ch := m.kernel.children[cid]? | throw .ECHILD
  match ch.status with
  | some st => return (.ok (some st), m)
  | none => return (if nohang then .ok none else .wouldBlock .readable, m)

def sysWaitChildUsage (m : Machine) (cfd : Fd) (nohang : Bool) :
    Except Errno (Transition (Option ChildReap)) := do
  let (_, d) ← m.lookup cfd
  let .child cid := d.target | throw .EINVAL
  let some ch := m.kernel.children[cid]? | throw .ECHILD
  match ch.status with
  | some st =>
    return (.ok (some { status := st, userNs := ch.userNs, sysNs := ch.sysNs, maxRssKb := ch.maxRssKb }), m)
  | none => return (if nohang then .ok none else .wouldBlock .readable, m)

def sysKillChild (m : Machine) (cfd : Fd) (sig : Nat) (_group : Bool) :
    Except Errno (Transition Unit) := do
  let (_, d) ← m.lookup cfd
  let .child cid := d.target | throw .EINVAL
  let some ch := m.kernel.children[cid]? | throw .ESRCH
  if sig == 0 || ch.status.isSome then return (.ok (), m)
  let m₁ := eraseManyFds m ch.heldSlots
  return (.ok (), m₁.setChild cid { heldSlots := [], status := some (.signaled sig) })

def sysSocketEx (m : Machine) (_unix dgram nb ce : Bool) : Except Errno (Transition Fd) := do
  let id := tableFresh m.kernel.socks
  let s : SocketState := { dgram, connected := dgram }
  let (fd, m') ← (m.setSock id s).allocate (.sock id) { access := .readWrite, nonblock := nb, cloexec := ce }
  return (.ok fd, m')

def sysSocketProto (m : Machine) (_dom : SockDomain) (proto : SockProto) (nb ce : Bool) :
    Except Errno (Transition Fd) := do
  let id := tableFresh m.kernel.socks
  let dg := proto != .stream
  let s : SocketState := { dgram := dg, connected := dg }
  let (fd, m') ← (m.setSock id s).allocate (.sock id) { access := .readWrite, nonblock := nb, cloexec := ce }
  return (.ok fd, m')

def sysSocketpair (m : Machine) (dgram nb ce : Bool) : Except Errno (Transition (Fd × Fd)) := do
  let id1 := tableFresh m.kernel.socks
  let s1 : SocketState := { dgram, connected := true, input := { writers := 1 }, output := { readers := 1 } }
  let m₁ := m.setSock id1 s1
  let id2 := tableFresh m₁.kernel.socks
  let m₂ := m₁.setSock id2 s1
  let fl : OpenFlags := { access := .readWrite, nonblock := nb, cloexec := ce }
  let (fd1, m₃) ← m₂.allocate (.sock id1) fl
  let (fd2, m₄) ← m₃.allocate (.sock id2) fl
  return (.ok (fd1, fd2), m₄)

def sysBindSock (m : Machine) (fd : Fd) (addr : SockAddr) : Except Errno (Transition Unit) := do
  let (_, d) ← m.lookup fd
  let .sock id := d.target | throw .ENOTSOCK
  let some s := m.kernel.socks[id]? | throw .EBADF
  if s.boundAddr.isSome then throw .EINVAL
  let actualAddr ← match addr with
    | .ipv4 ip 0 => pure (.ipv4 ip (40000 + (id % 20000)))
    | .ipv4 ip p => if p > 65535 then throw .EINVAL else pure (.ipv4 ip p)
    | .ipv6 ip 0 => if ip.length != 16 then throw .EINVAL else pure (.ipv6 ip (40000 + (id % 20000)))
    | .ipv6 ip p => if p > 65535 || ip.length != 16 then throw .EINVAL else pure (.ipv6 ip p)
    | .unix p =>
      if p.isEmpty || p.contains 0 then throw .EINVAL
      pure (.unix p)
  return (.ok (), m.setSock id { s with boundAddr := some actualAddr })

def sysListenSock (m : Machine) (fd : Fd) (_backlog : Nat) : Except Errno (Transition Unit) := do
  let (_, d) ← m.lookup fd
  let .sock id := d.target | throw .ENOTSOCK
  let some s := m.kernel.socks[id]? | throw .EBADF
  let some addr := s.boundAddr | throw .EINVAL
  let s' := { s with listening := true }
  let m₁ := m.setSock id s'
  match addr with
  | .ipv4 _ port | .ipv6 _ port =>
    return (.ok (), { m₁ with kernel := { m₁.kernel with listeners := m₁.kernel.listeners.insert port s' } })
  | .unix p =>
    return (.ok (), { m₁ with kernel := { m₁.kernel with unixListeners := m₁.kernel.unixListeners.insert p s' } })

def sysAcceptSock (m : Machine) (fd : Fd) (nb ce : Bool) : Except Errno (Transition Fd) := do
  let (_, d) ← m.lookup fd
  let .sock id := d.target | throw .ENOTSOCK
  let some s := m.kernel.socks[id]? | throw .EBADF
  if !s.listening then throw .EINVAL
  match s.acceptQueue with
  | [] => return (if d.flags.nonblock then .err .EAGAIN else .wouldBlock .readable, m)
  | peerId :: rest =>
    let m₁ := m.setSock id { s with acceptQueue := rest }
    let (cfd, m₂) ← m₁.allocate (.sock peerId) { access := .readWrite, nonblock := nb, cloexec := ce }
    return (.ok cfd, m₂)

def sysConnectSock (m : Machine) (fd : Fd) (addr : SockAddr) : Except Errno (Transition Unit) := do
  let (_, d) ← m.lookup fd
  let .sock id := d.target | throw .ENOTSOCK
  let some s := m.kernel.socks[id]? | throw .EBADF
  if s.connected && !s.dgram then throw .EISCONN
  let peer ← match addr with
    | .ipv4 _ port =>
      if port > 65535 then throw .EINVAL
      let some p := m.kernel.listeners[port]? | throw .ECONNREFUSED
      pure p
    | .ipv6 ip port =>
      if port > 65535 || ip.length != 16 then throw .EINVAL
      let some p := m.kernel.listeners[port]? | throw .ECONNREFUSED
      pure p
    | .unix path =>
      let some p := m.kernel.unixListeners[path]? | throw .ENOENT
      pure p
  return (.ok (), m.setSock id { peer with connected := true, peerAddr := some addr })

def sysGetSockAddr (m : Machine) (fd : Fd) (peer : Bool) : Except Errno (Transition SockAddr) := do
  let (_, d) ← m.lookup fd
  let .sock id := d.target | throw .ENOTSOCK
  let some s := m.kernel.socks[id]? | throw .EBADF
  let opt := if peer then s.peerAddr else s.boundAddr
  let some a := opt | throw (if peer then .ENOTCONN else .EINVAL)
  return (.ok a, m)

def sysSetSockOptBool (m : Machine) (fd : Fd) (opt : Nat) (on : Bool) : Except Errno (Transition Unit) := do
  let (_, d) ← m.lookup fd
  let .sock id := d.target | throw .ENOTSOCK
  let some s := m.kernel.socks[id]? | throw .EBADF
  return (.ok (), m.setSock id (if opt == 2 then { s with reuseAddr := on } else s))

def sysGetSockError (m : Machine) (fd : Fd) : Except Errno (Transition Nat) := do
  let (_, d) ← m.lookup fd
  let .sock id := d.target | throw .ENOTSOCK
  let some s := m.kernel.socks[id]? | throw .EBADF
  return (.ok s.lastErr, m.setSock id { s with lastErr := 0 })

def sysMkfifoat (m : Machine) (dir : DirFd) (path : Bytes) (mode : FileMode) :
    Except Errno (Transition Unit) := do
  let start ← m.dirStart dir path
  let pid := tableFresh m.kernel.pipes
  let m₁ := m.setPipe pid {}
  let vfs' ← vfsMkfifoat m₁.kernel.vfs m₁.proc.root start path (mode &&& (511 - m₁.proc.umask)) pid
  return (.ok (), m₁.setVfs vfs')

def resolveXattrInode (m : Machine) (fd? : Option Fd) (path : Bytes) (follow : Bool) :
    Except Errno InodeId := do
  match fd? with
  | some fd =>
    let (_, d) ← m.lookup fd
    let .inode i := d.target | throw (.other 95)
    return i
  | none =>
    let start ← m.dirStart none path
    resolveAt m.kernel.vfs m.proc.root start 40 path (follow || path.getLast? == some 47)

def sysGetxattr (m : Machine) (fd? : Option Fd) (path name : Bytes) (follow : Bool) :
    Except Errno (Transition ByteArray) := do
  let ino ← resolveXattrInode m fd? path follow
  return (.ok (← vfsGetxattr m.kernel.vfs ino name), m)

def sysSetxattr (m : Machine) (fd? : Option Fd) (path name : Bytes)
    (val : Option ByteArray) (flags : Nat) (follow : Bool) : Except Errno (Transition Unit) := do
  let ino ← resolveXattrInode m fd? path follow
  return (.ok (), m.setVfs (← vfsSetxattr m.kernel.vfs ino name val flags))

def sysListxattr (m : Machine) (fd? : Option Fd) (path : Bytes) (follow : Bool) :
    Except Errno (Transition ByteArray) := do
  let ino ← resolveXattrInode m fd? path follow
  return (.ok (← vfsListxattr m.kernel.vfs ino), m)

def sigBit : PosixSignal → Nat
  | .interrupt => 1 | .winch => 2 | .term => 4 | .hup => 8 | .pipe => 0

def sysTakeSignals (m : Machine) : Transition Nat :=
  let mask := m.proc.sigQueue.foldl (fun acc s => acc ||| sigBit s) m.proc.caughtSigs
  (.ok mask, { m with proc := { m.proc with sigQueue := [], caughtSigs := 0 } })

def checkHeldFds (m : Machine) : List Fd → Except Errno Unit
  | [] => pure ()
  | f :: rest => do discard <| m.lookup f; checkHeldFds m rest

def sysGetrandom (m : Machine) (count : Nat) : Transition ByteArray :=
  let n := min count 65536
  let seed := m.kernel.entropySeed
  let bs : Bytes := (List.range n).map fun i => ((seed * 1103515245 + 12345 + i * 37) % 256).toUInt8
  (.ok bs.toByteArray, { m with kernel := { m.kernel with entropySeed := seed + n + 1 } })

/-- Time-ordered external world commit (Server / Multi-actor model). -/
inductive TimedWorldEvent where
  | advanceTime (deltaNs : Nat)
  | vfsCommit (nextVfs : InodeTable)
  | childExited (cid : ChildId) (st : ExitStatus) (vfsAfter : Option InodeTable)
  | inotifyTriggered (id : Nat) (rawEvent : Bytes)
  | incomingConn (listenerId : SockId) (clientSock : SocketState)

def stepWorldEvent (m : Machine) : TimedWorldEvent → Machine
  | .advanceTime dt =>
    { m with kernel := { m.kernel with clock := m.kernel.clock + dt, wallClock := m.kernel.wallClock + dt } }
  | .vfsCommit vfs' => (m.setVfs vfs').account
  | .childExited cid st vfs? =>
    let m₁ := match vfs? with | some v => m.setVfs v | none => m
    match m₁.kernel.children[cid]? with
    | none => m₁
    | some ch => ((eraseManyFds m₁ ch.heldSlots).setChild cid { heldSlots := [], status := some st }).account
  | .inotifyTriggered id ev =>
    match m.kernel.inotifies[id]? with
    | none => m
    | some st => m.setInotify id { st with events := { st.events with pendingBytes := st.events.pendingBytes ++ ev } }
  | .incomingConn lid cs =>
    match m.kernel.socks[lid]? with
    | none => m
    | some ls =>
      let pid := tableFresh m.kernel.socks
      let m₁ := m.setSock pid { cs with connected := true }
      m₁.setSock lid { ls with acceptQueue := ls.acceptQueue ++ [pid] }

end LojitaCtx.Posix

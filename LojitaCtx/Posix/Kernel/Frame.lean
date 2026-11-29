import LojitaCtx.Posix.Kernel.FrameBase

namespace LojitaCtx.Posix

private theorem pipe_frame {m n : Machine} (safe : ReadOnlyRegularFds m) {r : Ret (Fd × Fd)}
    {nb ce : Bool} (h : fdPipe m nb ce = .ok (r,n)) : Stable m n := by
  unfold fdPipe at h
  simp only [Bind.bind,Except.bind,Pure.pure,Except.pure] at h
  split at h <;> try contradiction
  rename_i pair h1
  rcases pair with ⟨rd,k⟩
  have p1 := allocate_frame (m := m.setPipe (tableFresh m.kernel.pipes) {}) safe _ _ (fun _ no => by cases no) h1
  split at h <;> try contradiction
  rename_i pair h2
  rcases pair with ⟨wr,k'⟩
  have p2 := allocate_frame p1.2 _ _ (fun _ no => by cases no) h2
  cases h
  exact ⟨p2.1.trans p1.1,p2.2⟩

private theorem openpty_frame {m n : Machine} (safe : ReadOnlyRegularFds m) {r : Ret (Fd × Fd)}
    {nb ce : Bool} (h : sysOpenpty m nb ce = .ok (r,n)) : Stable m n := by
  unfold sysOpenpty at h
  simp only [Bind.bind,Except.bind,Pure.pure,Except.pure] at h
  split at h <;> try contradiction
  rename_i pair h1
  rcases pair with ⟨rd,k⟩
  have p1 := allocate_frame (m := m.setPty (tableFresh m.kernel.ptys) {}) safe _ _ (fun _ no => by cases no) h1
  split at h <;> try contradiction
  rename_i pair h2
  rcases pair with ⟨wr,k'⟩
  have p2 := allocate_frame p1.2 _ _ (fun _ no => by cases no) h2
  cases h
  exact ⟨p2.1.trans p1.1,p2.2⟩

private theorem socketpair_frame {m n : Machine} (safe : ReadOnlyRegularFds m) {r : Ret (Fd × Fd)}
    {dg nb ce : Bool} (h : sysSocketpair m dg nb ce = .ok (r,n)) : Stable m n := by
  let id1 := tableFresh m.kernel.socks
  let s1 : SocketState := { dgram := dg, connected := true, input := { writers := 1 }, output := { readers := 1 } }
  let m₁ := m.setSock id1 s1
  let id2 := tableFresh m₁.kernel.socks
  let m₂ := m₁.setSock id2 s1
  unfold sysSocketpair at h
  simp only [Bind.bind,Except.bind,Pure.pure,Except.pure] at h
  split at h <;> try contradiction
  rename_i pair h1
  rcases pair with ⟨a,k⟩
  have p1 := allocate_frame (m := m₂) safe _ _ (fun _ no => by cases no) h1
  split at h <;> try contradiction
  rename_i pair h2
  rcases pair with ⟨b,k'⟩
  have p2 := allocate_frame p1.2 _ _ (fun _ no => by cases no) h2
  cases h
  exact ⟨p2.1.trans p1.1,p2.2⟩

private theorem advance_frame {m : Machine} (safe : ReadOnlyRegularFds m) {fd id : Nat}
    {d : OpenFileDesc} (h : m.lookup fd = .ok (id,d)) (off : Nat) (pos : Bool) :
    Stable m (m.advance id d off pos) := by
  cases pos
  · exact ⟨rfl, update_desc safe _ _ (same_rights (lookup_safe safe h) rfl rfl)⟩
  · exact ⟨rfl, safe⟩

private theorem read_frame {m n : Machine} (safe : ReadOnlyRegularFds m) {r : Ret Bytes}
    {sl : StepSlice} {fd size : Nat} {atOff : Option Nat} (h : fdRead m sl fd size atOff = .ok (r,n)) :
    Stable m n := by
  cases look : m.lookup fd with
  | error e => simp [fdRead,look,Bind.bind,Except.bind] at h
  | ok v =>
    rcases v with ⟨id,d⟩
    cases ht : d.target <;> simp [fdRead,look,ht,Bind.bind,Except.bind,Pure.pure,Except.pure,
      throw,throwThe,MonadExceptOf.throw] at h <;>
      repeat' first | (split at h) | contradiction
    all_goals cases h
    all_goals first | exact ⟨rfl,safe⟩ | exact advance_frame safe look _ _

private theorem write_frame {m n : Machine} (safe : ReadOnlyRegularFds m) {r : Ret Nat}
    {sl : StepSlice} {fd : Nat} {bs : Bytes} {atOff : Option Nat}
    (h : fdWrite m sl fd bs atOff = .ok (r,n)) : Stable m n := by
  cases look : m.lookup fd with
  | error e => simp [fdWrite,look,Bind.bind,Except.bind] at h
  | ok v =>
    rcases v with ⟨id,d⟩
    cases ht : d.target with
    | inode i =>
      cases hn : m.kernel.vfs.nodes[i]? with
      | none =>
        simp [fdWrite,look,ht,inodeWrite,InodeTable.node,hn,Bind.bind,Except.bind,
          throw,throwThe,MonadExceptOf.throw] at h
        repeat' first | (split at h) | contradiction
      | some node =>
        cases kind : node.payload <;>
          simp [fdWrite,look,ht,inodeWrite,InodeTable.node,hn,kind,Bind.bind,Except.bind,
            Pure.pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at h
        case reg bytes =>
          have no := lookup_safe safe look i node bytes ht hn kind
          simp [no] at h
        all_goals repeat' first | (split at h) | contradiction
        all_goals cases ro : node.roLayer <;> simp_all
    | pipe i wr | pty i wr | sock i | child i | inotify i =>
      simp [fdWrite,look,ht,Bind.bind,Except.bind,Pure.pure,Except.pure,
        throw,throwThe,MonadExceptOf.throw] at h
      repeat' first | (split at h) | contradiction
      all_goals cases h
      all_goals first | exact ⟨rfl,safe⟩ | (split <;> exact ⟨rfl,safe⟩)

private theorem seek_frame {m n : Machine} (safe : ReadOnlyRegularFds m) {r : Ret Nat}
    {fd : Nat} {delta : Int} {w : Whence} (h : fdSeek m fd delta w = .ok (r,n)) : Stable m n := by
  cases look : m.lookup fd with
  | error e => simp [fdSeek,look,Bind.bind,Except.bind] at h
  | ok v =>
    rcases v with ⟨id,d⟩
    simp [fdSeek,look,Bind.bind,Except.bind,Pure.pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at h
    repeat' first | (split at h) | contradiction
    all_goals cases h
    all_goals exact ⟨rfl,update_desc safe _ _ (same_rights (lookup_safe safe look) rfl rfl)⟩

private theorem dup_frame {m n : Machine} (safe : ReadOnlyRegularFds m) {r : Ret Nat}
    {src dst : Nat} (h : fdDup2 m src dst = .ok (r,n)) : Stable m n := by
  cases look : m.lookup src with
  | error e => simp [fdDup2,look,Bind.bind,Except.bind] at h
  | ok v =>
    rcases v with ⟨id,d⟩
    simp [fdDup2,look,Bind.bind,Except.bind,Pure.pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at h
    repeat' first | (split at h) | contradiction
    all_goals cases h
    all_goals first | exact ⟨rfl,safe⟩ | exact ⟨rfl,alias_fd safe _ _ _ (held_lookup look)⟩

private theorem dupMin_frame {m n : Machine} (safe : ReadOnlyRegularFds m) {r : Ret Nat}
    {src minFd : Nat} {ce : Bool} (h : fdDupMin m src minFd ce = .ok (r,n)) : Stable m n := by
  cases look : m.lookup src with
  | error e => simp [fdDupMin,look,Bind.bind,Except.bind] at h
  | ok v =>
    rcases v with ⟨id,d⟩
    simp [fdDupMin,look,Bind.bind,Except.bind,Pure.pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at h
    repeat' first | (split at h) | contradiction
    all_goals cases h
    all_goals exact ⟨rfl,alias_fd safe _ _ _ (held_lookup look)⟩

private theorem spawn_frame {m n : Machine} (safe : ReadOnlyRegularFds m) {r : Ret Nat}
    {spec : SpawnSpec} (h : sysSpawn m spec = .ok (r,n)) : Stable m n := by
  unfold sysSpawn at h
  split at h
  · simp [Bind.bind,Except.bind,throw,throwThe,MonadExceptOf.throw] at h
  · cases hpty : checkControllingPty m spec.controllingPty with
    | error e => simp [hpty,Bind.bind,Except.bind] at h
    | ok _ =>
      cases hal : aliasChildFds m (1000000 + tableFresh m.kernel.children * 64) spec.fdMap with
      | error e => simp [hpty,hal,Bind.bind,Except.bind] at h
      | ok pair =>
        rcases pair with ⟨slots, m₁⟩
        have s1 := aliasChild_frame m m₁ safe _ _ hal
        simp only [hpty,hal,Bind.bind,Except.bind,Pure.pure,Except.pure] at h
        split at h <;> try contradiction
        rename_i allocRes halloc
        rcases allocRes with ⟨cfd, m₃⟩
        cases h
        have s2 := allocate_frame (m := m₁.setChild (tableFresh m.kernel.children) { heldSlots := slots, status := none })
          s1.2 _ _ (fun _ no => by cases no) halloc
        exact ⟨s2.1.trans s1.1, s2.2⟩

private theorem poll_frame (m : Machine) (safe : ReadOnlyRegularFds m) (sl : StepSlice)
    (reqs : List PollReq) (ms : Option Nat) (signals : Bool) :
    Stable m (pollAll m sl reqs ms signals).2 := by
  unfold pollAll
  dsimp only
  split
  · exact ⟨rfl,safe⟩
  · split
    · exact ⟨rfl,safe⟩
    · cases ms <;> exact ⟨rfl,safe⟩

private theorem dispatch_frame (m : Machine) (safe : ReadOnlyRegularFds m) (sl : StepSlice)
    (op : SysOp) (nonpath : op.cap ≠ .fsPathCap) (r : Ret op.Result) (n : Machine)
    (h : dispatchSyscall m sl op = .ok (r,n)) : Stable m n := by
  cases op <;> simp only [SysOp.cap, ne_eq, not_true_eq_false] at nonpath <;> try contradiction
  case read => exact read_frame safe (packRead_source h).choose_spec
  case pread => exact read_frame safe (packRead_source h).choose_spec
  case recvfromSock => exact read_frame safe (packRecv_source h).choose_spec
  case write => exact write_frame safe h
  case pwrite => exact write_frame safe h
  case sendtoSock => exact write_frame safe h
  case sendFds fd bs fds =>
    simp only [dispatchSyscall] at h
    cases hc : checkHeldFds m fds with
    | error e => simp [hc, Bind.bind, Except.bind] at h
    | ok _ => simp only [hc, Bind.bind, Except.bind] at h; exact write_frame safe h
  case lseek => exact seek_frame safe h
  case dup2 => exact dup_frame safe h
  case dupMin => exact dupMin_frame safe h
  case pipe2 => exact pipe_frame safe h
  case openpty => exact openpty_frame safe h
  case socketpair => exact socketpair_frame safe h
  case spawn => exact spawn_frame safe h
  case closeRange first last =>
    simp only [dispatchSyscall, fdCloseRange] at h
    by_cases bad : first > last
    · simp [bad, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    · simp [bad, Pure.pure, Except.pure] at h
      obtain ⟨_, rfl⟩ := h
      exact eraseMany_frame m safe _
  case killChild cfd sig grp =>
    simp only [dispatchSyscall, sysKillChild] at h
    cases look : m.lookup cfd with
    | error e => simp [look,Bind.bind,Except.bind] at h
    | ok pair =>
      cases ht : pair.2.target <;> simp [look,ht,Bind.bind,Except.bind,throw,throwThe,MonadExceptOf.throw] at h
      rename_i cid
      cases hc : m.kernel.children[cid]? with
      | none => simp [hc] at h
      | some ch =>
        simp only [hc] at h
        split at h <;> simp [Pure.pure,Except.pure] at h <;> obtain ⟨_, rfl⟩ := h
        · exact ⟨rfl, safe⟩
        · have er := eraseMany_frame m safe ch.heldSlots
          exact ⟨er.1, er.2⟩
  case ppoll reqs ms signals =>
    change Except.ok (pollAll m sl reqs ms signals) = Except.ok (r,n) at h
    have eq : (pollAll m sl reqs ms signals).2 = n := congrArg Prod.snd (Except.ok.inj h)
    rw [← eq]
    exact poll_frame m safe sl reqs ms signals
  case close fd =>
    cases look : m.lookup fd with
    | error e => simp [dispatchSyscall,discard,Functor.mapConst,Except.map,look,Bind.bind,Except.bind] at h
    | ok pair =>
      simp [dispatchSyscall,discard,look,Bind.bind,Except.bind,Pure.pure,Except.pure] at h
      obtain ⟨_,rfl⟩ := h
      exact ⟨rfl,erase_fd safe fd⟩
  case setNonblock fd val =>
    cases look : m.lookup fd with
    | error e => simp [dispatchSyscall,look,Bind.bind,Except.bind] at h
    | ok val =>
      rcases val with ⟨id,d⟩
      simp [dispatchSyscall,look,Bind.bind,Except.bind,Pure.pure,Except.pure] at h
      obtain ⟨_,rfl⟩ := h
      exact ⟨rfl,update_desc safe _ _ (same_rights (lookup_safe safe look) rfl rfl)⟩
  case setCloexec fd val =>
    cases look : m.lookup fd with
    | error e => simp [dispatchSyscall,look,Bind.bind,Except.bind] at h
    | ok val =>
      rcases val with ⟨id,d⟩
      simp [dispatchSyscall,look,Bind.bind,Except.bind,Pure.pure,Except.pure] at h
      obtain ⟨_,rfl⟩ := h
      exact ⟨rfl,alias_fd safe _ _ _ (held_lookup look)⟩
  case socketStream nb ce =>
    simp [dispatchSyscall,Bind.bind,Except.bind,Pure.pure,Except.pure] at h
    split at h <;> try contradiction
    rename_i pair halloc
    rcases pair with ⟨fd,k⟩
    cases h
    exact allocate_frame (m := m.setSock (tableFresh m.kernel.socks) {}) safe _ _ (fun _ no => by cases no) halloc
  case socketEx ux dg nb ce =>
    simp [dispatchSyscall,sysSocketEx,Bind.bind,Except.bind,Pure.pure,Except.pure] at h
    split at h <;> try contradiction
    rename_i pair halloc
    rcases pair with ⟨fd,k⟩
    cases h
    exact allocate_frame (m := m.setSock (tableFresh m.kernel.socks) { dgram := dg, connected := dg })
      safe _ _ (fun _ no => by cases no) halloc
  case socketProto dom pr nb ce =>
    simp [dispatchSyscall,sysSocketProto,Bind.bind,Except.bind,Pure.pure,Except.pure] at h
    split at h <;> try contradiction
    rename_i pair halloc
    rcases pair with ⟨fd,k⟩
    cases h
    exact allocate_frame (m := m.setSock (tableFresh m.kernel.socks) { dgram := pr != .stream, connected := pr != .stream })
      safe _ _ (fun _ no => by cases no) halloc
  case acceptSock fd nb ce =>
    simp only [dispatchSyscall, sysAcceptSock] at h
    cases look : m.lookup fd with
    | error e => simp [look,Bind.bind,Except.bind] at h
    | ok pair =>
      cases ht : pair.2.target <;> simp [look,ht,Bind.bind,Except.bind,throw,throwThe,MonadExceptOf.throw] at h
      rename_i sid
      cases hs : m.kernel.socks[sid]? with
      | none => simp [hs] at h
      | some s =>
        simp only [hs] at h
        split at h
        · simp at h
        · cases hq : s.acceptQueue with
          | nil =>
            simp [hq,Pure.pure,Except.pure] at h
            obtain ⟨_, rfl⟩ := h
            exact ⟨rfl, safe⟩
          | cons pid rest =>
            simp only [hq,Pure.pure,Except.pure] at h
            split at h <;> try contradiction
            rename_i res halloc
            rcases res with ⟨cfd, m₂⟩
            cases h
            exact allocate_frame (m := m.setSock sid { s with acceptQueue := rest })
              safe _ _ (fun _ no => by cases no) halloc
  all_goals
    simp only [dispatchSyscall, sysTcflush, sysWaitChild, sysWaitChildUsage, sysBindSock, sysListenSock,
      sysConnectSock, sysGetSockAddr, sysSetSockOptBool, sysGetSockError, sysGetrandom, sysTakeSignals,
      Bind.bind, Except.bind, Pure.pure, Except.pure,
      throw, throwThe, MonadExceptOf.throw] at h
    repeat' first
      | (solve | cases h; exact ⟨rfl,safe⟩)
      | contradiction
      | split at h

private theorem step_frame (m : Machine) (safe : ReadOnlyRegularFds m) (sl : StepSlice)
    (op : SysOp) (noPath : op.cap ≠ .fsPathCap) :
    let next := (stepSyscall m sl op).2
    namespaceAt next.kernel.vfs = namespaceAt m.kernel.vfs ∧ ReadOnlyRegularFds next := by
  cases h : dispatchSyscall m sl op with
  | error e => simpa [stepSyscall,h] using (And.intro rfl safe :
      namespaceAt m.kernel.vfs = namespaceAt m.kernel.vfs ∧ ReadOnlyRegularFds m)
  | ok pair =>
    rcases pair with ⟨r,n⟩
    have raw := dispatch_frame m safe sl op noPath r n h
    cases links : fdLinks n.proc n.kernel.ofds <;> simp only [stepSyscall,h,links,Bool.false_eq_true,ite_false,ite_true, true_and, eq_self]
    · exact safe
    · split
      · exact ⟨congrArg namespaceAt raw.1,raw.2⟩
      · exact ⟨(liveInodes_namespace n.kernel.vfs _).trans (congrArg namespaceAt raw.1), safe_account n raw.2⟩

private theorem prefix_frame {Δ : List Cap} {A : Type} (denied : Cap.fsPathCap ∉ Δ)
    (schedule : List StepSlice) (p : Prefix Δ A) (m : Machine) (safe : ReadOnlyRegularFds m) :
    namespaceAt (runPrefix p m schedule).2.kernel.vfs = namespaceAt m.kernel.vfs := by
  induction schedule generalizing p m with
  | nil => cases p <;> rfl
  | cons sl rest ih =>
    cases p with
    | done _ | suspended => rfl
    | ask op allowed next =>
      have noPath : op.cap ≠ .fsPathCap := fun eq => denied (eq ▸ allowed)
      have frame := step_frame m safe sl op noPath
      exact (ih (next (stepSyscall m sl op).1) (stepSyscall m sl op).2 frame.2).trans frame.1

theorem capsicum_vfs_frame {Δ : List Cap} {S A : Type} (program : PosixMachine Δ S A)
    (m : Machine) (fuel : Nat) (schedule : List StepSlice)
    (denied : Cap.fsPathCap ∉ Δ) (safe : ReadOnlyRegularFds m) :
    namespaceAt (runPrefix (program.observe fuel) m schedule).2.kernel.vfs = namespaceAt m.kernel.vfs :=
  prefix_frame denied schedule (program.observe fuel) m safe

end LojitaCtx.Posix

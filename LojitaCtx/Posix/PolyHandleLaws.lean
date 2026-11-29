import LojitaCtx.Posix.PolyReadLaws

namespace LojitaCtx.Posix

/-! ### Helper Lemmas for Descriptor Allocation, Erasure & Writes -/

private theorem allocate_preserves_holds {m n : Machine} {f : OpenFlags}
    {target : KernelTarget} {fd : Nat} (h : m.allocate target f = .ok (fd, n))
    {old oid : Nat} (held : Holds m old oid) : Holds n old oid := by
  cases hf : (List.range (min m.proc.limit (m.fds.size + 1))).find? (!m.fds.contains ·) with
  | none => simp [Machine.allocate, hf] at h
  | some _ =>
    simp [Machine.allocate, hf] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨e, he, hi⟩ := held
    have miss := List.find?_some hf
    have neq : fd ≠ old := by
      intro eq; subst old
      simp [Std.TreeMap.contains_eq_isSome_getElem?, he] at miss
    exact ⟨e, by simpa [Machine.fds, Machine.setFds, Machine.setDesc,
      Std.TreeMap.getElem?_insert, neq] using he, hi⟩

private theorem eraseManyFds_vfs (m : Machine) (ks : List Nat) :
    (eraseManyFds m ks).kernel.vfs = m.kernel.vfs := by
  induction ks generalizing m with
  | nil => rfl
  | cons k rest ih => exact ih (m.setFds (m.fds.erase k))

private theorem eraseManyFds_holds {m : Machine} {ks : List Nat} {fd oid : Nat} :
    Holds (eraseManyFds m ks) fd oid → Holds m fd oid := by
  induction ks generalizing m with
  | nil => exact fun h => h
  | cons k rest ih =>
    intro h
    obtain ⟨e, he, hid⟩ := ih h
    by_cases eq : k = fd
    · subst eq; simp [Machine.fds, Machine.setFds] at he
    · exact ⟨e, by simpa [Machine.fds, Machine.setFds, Std.TreeMap.getElem?_erase, eq] using he, hid⟩

private theorem eraseManyFds_not_mem {m : Machine} {ks : List Nat} {fd oid : Nat}
    (hnot : fd ∉ ks) : Holds (eraseManyFds m ks) fd oid ↔ Holds m fd oid := by
  induction ks generalizing m with
  | nil => exact Iff.rfl
  | cons k rest ih =>
    have hk : k ≠ fd := fun eq => hnot (eq ▸ List.Mem.head _)
    have hcmp : compare k fd ≠ .eq := by simp [hk]
    have hrest : fd ∉ rest := fun hm => hnot (List.Mem.tail _ hm)
    refine (ih hrest).trans ?_
    simp only [Holds, Machine.fds, Machine.setFds, Std.TreeMap.getElem?_erase, hcmp, ↓reduceIte]

private theorem fdWrite_fds {m n : Machine} {sl : StepSlice} {fd : Fd} {bs : Bytes}
    {atOff : Option Nat} {r : Ret Nat} (h : fdWrite m sl fd bs atOff = .ok (r, n)) :
    n.fds = m.fds := by
  cases look : m.lookup fd with
  | error _ => simp [fdWrite, look, Bind.bind, Except.bind] at h
  | ok v =>
    rcases v with ⟨oid, d⟩
    cases ht : d.target <;>
      simp [fdWrite, look, ht, Bind.bind, Except.bind, Pure.pure, Except.pure,
        throw, throwThe, MonadExceptOf.throw] at h <;>
      repeat' first | split at h | contradiction
    all_goals cases h
    all_goals first | rfl | (split <;> rfl) | (cases atOff <;> rfl)

/-! ### 5. `Acquire` Laws: Monotonic Handle Allocation & Non-FS VFS Frame -/

def AcquireOp.nonOverwriting : AcquireOp → Bool
  | .dupExact _ _ => false
  | _ => true

private theorem aliasChildFds_preserves_low {m n : Machine} {base : Nat}
    {fdMap : List (Fd × Fd)} {slots : List Nat}
    (h : aliasChildFds m base fdMap = .ok (slots, n))
    {fd oid : Nat} (hlt : fd < base) (held : Holds m fd oid) : Holds n fd oid := by
  induction fdMap generalizing m base slots with
  | nil => simp [aliasChildFds] at h; obtain ⟨_, rfl⟩ := h; exact held
  | cons pair rest ih =>
    rcases pair with ⟨pfd, _⟩
    simp only [aliasChildFds, Bind.bind, Except.bind] at h
    cases hlook : m.lookup pfd with
    | error _ => simp [hlook] at h
    | ok v =>
      simp only [hlook] at h
      cases ha : aliasChildFds (m.setFds (m.fds.insert base ⟨v.1, true⟩)) (base + 1) rest with
      | error _ => simp [ha] at h
      | ok res =>
        simp [ha, Pure.pure, Except.pure] at h
        obtain ⟨_, rfl⟩ := h
        have neq : base ≠ fd := Nat.ne_of_gt hlt
        obtain ⟨e, he, hid⟩ := held
        have held₁ : Holds (m.setFds (m.fds.insert base ⟨v.1, true⟩)) fd oid :=
          ⟨e, by simpa [Machine.fds, Machine.setFds, Std.TreeMap.getElem?_insert, neq] using he, hid⟩
        exact ih ha (Nat.lt_succ_of_lt hlt) held₁

/-- Every non-overwriting `Acquire` operation monotonically preserves all existing user FD bindings. -/
theorem acquire_preserves_user_holds (m : Machine) (sl : StepSlice) (a : AcquireOp)
    (hno : a.nonOverwriting = true) {fd oid : Nat} (huser : fd < 1000000)
    (held : Holds m fd oid) : Holds (stepOp m sl (.acquire a)).2 fd oid := by
  unfold stepOp stepSyscall
  cases hd : dispatchSyscall m sl (PolyOp.acquire a).toSys with
  | error _ => exact held
  | ok pair =>
    rcases pair with ⟨r, n⟩
    have hn : Holds n fd oid := by
      cases a with
      | dupExact _ _ => cases hno
      | openFile d p fl mode =>
        simp only [PolyOp.toSys, dispatchSyscall, openPath, Bind.bind, Except.bind,
          Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hd
        repeat' first | split at hd | contradiction
        rename_i halloc; cases hd; exact allocate_preserves_holds halloc held
      | dupFrom src minFd ce =>
        simp only [PolyOp.toSys, dispatchSyscall, fdDupMin, Bind.bind, Except.bind,
          Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hd
        cases hlook : m.lookup src with
        | error _ => simp [hlook] at hd
        | ok _ =>
          simp only [hlook] at hd
          split at hd <;> try contradiction
          cases hf : (List.range (m.proc.limit - minFd)).find? (fun k => !m.fds.contains (minFd + k)) with
          | none => simp [hf] at hd
          | some dst =>
            simp [hf] at hd; obtain ⟨_, rfl⟩ := hd
            obtain ⟨e, he, hid⟩ := held
            have miss := List.find?_some hf
            have neq : minFd + dst ≠ fd := by
              intro eq; rw [eq] at miss
              simp [Std.TreeMap.contains_eq_isSome_getElem?, he] at miss
            exact ⟨e, by simpa [Machine.fds, Machine.setFds, Std.TreeMap.getElem?_insert, neq] using he, hid⟩
      | pipe nb ce =>
        simp only [PolyOp.toSys, dispatchSyscall, fdPipe, Bind.bind, Except.bind, Pure.pure, Except.pure] at hd
        split at hd <;> try contradiction
        rename_i h1
        split at hd <;> try contradiction
        rename_i h2; cases hd
        exact allocate_preserves_holds h2 (allocate_preserves_holds h1 held)
      | ptyPair nb ce =>
        simp only [PolyOp.toSys, dispatchSyscall, sysOpenpty, Bind.bind, Except.bind, Pure.pure, Except.pure] at hd
        split at hd <;> try contradiction
        rename_i h1
        split at hd <;> try contradiction
        rename_i h2; cases hd
        exact allocate_preserves_holds h2 (allocate_preserves_holds h1 held)
      | socket dom pr nb ce =>
        simp only [PolyOp.toSys, dispatchSyscall, sysSocketProto, Bind.bind, Except.bind, Pure.pure, Except.pure] at hd
        split at hd <;> try contradiction
        rename_i halloc; cases hd; exact allocate_preserves_holds halloc held
      | socketPair dg nb ce =>
        simp only [PolyOp.toSys, dispatchSyscall, sysSocketpair, Bind.bind, Except.bind, Pure.pure, Except.pure] at hd
        split at hd <;> try contradiction
        rename_i h1
        split at hd <;> try contradiction
        rename_i h2; cases hd
        exact allocate_preserves_holds h2 (allocate_preserves_holds h1 held)
      | accept sfd nb ce =>
        simp only [PolyOp.toSys, dispatchSyscall, sysAcceptSock, Bind.bind, Except.bind,
          Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hd
        repeat' first | (cases hd; exact held) | split at hd | contradiction
        rename_i halloc; cases hd; exact allocate_preserves_holds halloc held
      | spawnChild spec =>
        simp only [PolyOp.toSys, dispatchSyscall, sysSpawn, Bind.bind, Except.bind,
          Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hd
        split at hd <;> try contradiction
        cases hc : checkControllingPty m spec.controllingPty with
        | error _ => simp [hc] at hd
        | ok _ =>
          simp only [hc] at hd
          cases ha : aliasChildFds m (1000000 + tableFresh m.kernel.children * 64) spec.fdMap with
          | error _ => simp [ha] at hd
          | ok p1 =>
            simp only [ha] at hd
            split at hd <;> try contradiction
            rename_i h2; cases hd
            have hlt : fd < 1000000 + tableFresh m.kernel.children * 64 :=
              Nat.lt_of_lt_of_le huser (Nat.le_add_right _ _)
            exact allocate_preserves_holds h2 (aliasChildFds_preserves_low ha hlt held)
      | inotify nb ce =>
        simp only [PolyOp.toSys, dispatchSyscall, sysInotifyInit, Bind.bind, Except.bind, Pure.pure, Except.pure] at hd
        split at hd <;> try contradiction
        rename_i halloc; cases hd; exact allocate_preserves_holds halloc held
      | inotifyWatch ifd p mask =>
        simp only [PolyOp.toSys, dispatchSyscall, sysInotifyAdd, Bind.bind, Except.bind,
          Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw, discard, Functor.mapConst] at hd
        repeat' first | (cases hd; exact held) | split at hd | contradiction
    dsimp only
    split
    · split <;> exact hn
    · exact held

theorem acquire_nonFs_preserves_namespace (m : Machine) (safe : ReadOnlyRegularFds m)
    (sl : StepSlice) (a : PolyOp .acquire) (noFs : a.cap ≠ .fsPathCap) :
    namespaceAt (stepOp m sl a).2.kernel.vfs = namespaceAt m.kernel.vfs :=
  (step_frame m safe sl a.toSys noFs).1

/-! ### 6. `Release` Laws: Pure Handle Contraction & Unconditional Namespace Preservation -/

/-- `Release` can only remove descriptor bindings, never forge or redirect existing ones. -/
theorem release_contracts_holds (m : Machine) (sl : StepSlice) (r : PolyOp .release)
    {fd oid : Nat} (held : Holds (stepOp m sl r).2 fd oid) : Holds m fd oid := by
  unfold stepOp stepSyscall at held
  cases hd : dispatchSyscall m sl r.toSys with
  | error _ => simp [hd] at held; exact held
  | ok pair =>
    rcases pair with ⟨res, n⟩
    simp only [hd] at held
    have hn : Holds n fd oid → Holds m fd oid := by
      cases r with
      | release sub =>
        cases sub with
        | fd cfd =>
          simp only [PolyOp.toSys, dispatchSyscall, Bind.bind, Except.bind, Pure.pure, Except.pure,
            discard, Functor.mapConst] at hd
          cases hlook : m.lookup cfd with
          | error _ => simp [hlook, Except.map] at hd
          | ok _ =>
            simp [hlook, Except.map] at hd; obtain ⟨_, rfl⟩ := hd
            rintro ⟨e, he, hid⟩
            by_cases eq : cfd = fd
            · subst eq; simp [Machine.fds, Machine.setFds] at he
            · exact ⟨e, by simpa [Machine.fds, Machine.setFds, Std.TreeMap.getElem?_erase, eq] using he, hid⟩
        | fdRange a b =>
          simp only [PolyOp.toSys, dispatchSyscall, fdCloseRange, Bind.bind, Except.bind,
            Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hd
          split at hd <;> try contradiction
          obtain ⟨_, rfl⟩ := hd; exact eraseManyFds_holds
        | sockHalf sfd rd wr =>
          simp only [PolyOp.toSys, dispatchSyscall, Bind.bind, Except.bind,
            Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hd
          repeat' first | (cases hd; exact fun x => x) | split at hd | contradiction
        | inotifyWatch ifd wd =>
          simp only [PolyOp.toSys, dispatchSyscall, sysInotifyRm, Bind.bind, Except.bind,
            Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hd
          repeat' first | (cases hd; exact fun x => x) | split at hd | contradiction
    split at held
    · split at held <;> exact hn held
    · exact held

/-- Closing handles unconditionally preserves the visible VFS `namespaceAt`. -/
theorem release_preserves_namespace (m : Machine) (sl : StepSlice) (r : PolyOp .release) :
    namespaceAt (stepOp m sl r).2.kernel.vfs = namespaceAt m.kernel.vfs := by
  apply step_namespace_of_dispatch_vfs
  intro res n hd
  cases r with
  | release sub =>
    cases sub with
    | fd cfd =>
      simp only [PolyOp.toSys, dispatchSyscall, Bind.bind, Except.bind, Pure.pure, Except.pure,
        discard, Functor.mapConst] at hd
      cases hlook : m.lookup cfd with
      | error _ => simp [hlook, Except.map] at hd
      | ok _ => simp [hlook, Except.map] at hd; obtain ⟨_, rfl⟩ := hd; rfl
    | fdRange a b =>
      simp only [PolyOp.toSys, dispatchSyscall, fdCloseRange, Bind.bind, Except.bind,
        Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hd
      split at hd <;> try contradiction
      obtain ⟨_, rfl⟩ := hd; exact eraseManyFds_vfs _ _
    | sockHalf sfd rd wr =>
      simp only [PolyOp.toSys, dispatchSyscall, Bind.bind, Except.bind,
        Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hd
      repeat' first | (cases hd; rfl) | split at hd | contradiction
    | inotifyWatch ifd wd =>
      simp only [PolyOp.toSys, dispatchSyscall, sysInotifyRm, Bind.bind, Except.bind,
        Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hd
      repeat' first | (cases hd; rfl) | split at hd | contradiction

/-! ### 7. `Mutate` Laws: Descriptor Preservation & Capsicum Data/Graph Separation -/

def MutateOp.isSignalChild : MutateOp → Bool
  | .signalChild _ _ _ => true
  | _ => false

theorem mutate_preserves_holds (m : Machine) (sl : StepSlice) (u : MutateOp)
    (hns : u.isSignalChild = false) (fd oid : Nat) :
    Holds (stepOp m sl (.mutate u)).2 fd oid ↔ Holds m fd oid := by
  apply holds_iff_of_fds_eq (step_fds_of_dispatch fun r n h => ?_)
  cases u with
  | signalChild _ _ _ => cases hns
  | stream wfd bs off =>
    cases off <;> { simp only [PolyOp.toSys, dispatchSyscall] at h; exact fdWrite_fds h }
  | dgram wfd bs addr =>
    simp only [PolyOp.toSys, dispatchSyscall] at h; exact fdWrite_fds h
  | passFds sock bs fds =>
    simp only [PolyOp.toSys, dispatchSyscall, Bind.bind, Except.bind] at h
    cases hc : checkHeldFds m fds with
    | error _ => simp [hc] at h
    | ok _ => simp only [hc] at h; exact fdWrite_fds h
  | sync wfd ds =>
    simp only [PolyOp.toSys, dispatchSyscall, Bind.bind, Except.bind, Pure.pure, Except.pure,
      discard, Functor.mapConst] at h
    cases hlook : m.lookup wfd with
    | error _ => simp [hlook, Except.map] at h
    | ok _ => simp [hlook, Except.map] at h; obtain ⟨_, rfl⟩ := h; rfl
  | flushTty wfd inQ outQ =>
    simp only [PolyOp.toSys, dispatchSyscall, sysTcflush, Bind.bind, Except.bind,
      Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
    repeat' first | (cases h; rfl) | split at h | contradiction
  | graph g =>
    cases g <;> {
      simp only [PolyOp.toSys, dispatchSyscall, sysMkfifoat, Bind.bind, Except.bind,
        Pure.pure, Except.pure] at h
      repeat' first | (cases h; rfl) | split at h | contradiction
    }

theorem mutate_signalChild_preserves_user_holds (m : Machine) (sl : StepSlice)
    (cfd sig : Nat) (grp : Bool)
    (hhi : ∀ (cid : Nat) (ch : ChildProc), m.kernel.children[cid]? = some ch → ∀ s ∈ ch.heldSlots, 1000000 ≤ s)
    {fd oid : Nat} (huser : fd < 1000000) :
    Holds (stepOp m sl (.mutate (.signalChild cfd sig grp))).2 fd oid ↔ Holds m fd oid := by
  unfold stepOp stepSyscall
  cases hd : dispatchSyscall m sl (PolyOp.mutate (.signalChild cfd sig grp)).toSys with
  | error _ => exact Iff.rfl
  | ok pair =>
    rcases pair with ⟨r, n⟩
    have hn : Holds n fd oid ↔ Holds m fd oid := by
      simp only [PolyOp.toSys, dispatchSyscall, sysKillChild, Bind.bind, Except.bind,
        Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hd
      cases hlook : m.lookup cfd with
      | error _ => simp [hlook] at hd
      | ok v =>
        simp only [hlook] at hd
        cases ht : v.2.target <;> simp [ht] at hd
        rename_i cid
        cases hch : m.kernel.children[cid]? with
        | none => simp [hch] at hd
        | some ch =>
          simp only [hch] at hd
          split at hd
          · obtain ⟨_, rfl⟩ := hd; exact Iff.rfl
          · obtain ⟨_, rfl⟩ := hd
            have hnot : fd ∉ ch.heldSlots := fun hm =>
              Nat.lt_irrefl fd (Nat.lt_of_lt_of_le huser (hhi cid ch hch fd hm))
            exact eraseManyFds_not_mem hnot
    dsimp only
    split
    · split <;> exact hn
    · exact Iff.rfl

theorem mutate_nonFs_preserves_namespace (m : Machine) (safe : ReadOnlyRegularFds m)
    (sl : StepSlice) (u : PolyOp .mutate) (noFs : u.cap ≠ .fsPathCap) :
    namespaceAt (stepOp m sl u).2.kernel.vfs = namespaceAt m.kernel.vfs :=
  (step_frame m safe sl u.toSys noFs).1

end LojitaCtx.Posix

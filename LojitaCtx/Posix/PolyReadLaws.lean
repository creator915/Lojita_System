import LojitaCtx.Posix.PolyCoverage
import LojitaCtx.Posix.Kernel.Frame
import LojitaCtx.Posix.Kernel.Offsets

namespace LojitaCtx.Posix

/-! ### Generic Structural Combinators Connecting `dispatchSyscall` to `stepSyscall` -/

theorem step_fds_of_dispatch {m : Machine} {sl : StepSlice} {op : SysOp}
    (hfds : ∀ r n, dispatchSyscall m sl op = .ok (r, n) → n.fds = m.fds) :
    (stepSyscall m sl op).2.fds = m.fds := by
  unfold stepSyscall
  split
  · rfl
  · rename_i r n h
    have eq := hfds r n h
    split
    · split <;> exact eq
    · rfl

theorem holds_iff_of_fds_eq {m n : Machine} (h : n.fds = m.fds) (fd oid : Nat) :
    Holds n fd oid ↔ Holds m fd oid := by
  simp only [Holds, h]

theorem step_namespace_of_dispatch_vfs {m : Machine} {sl : StepSlice} {op : SysOp}
    (hvfs : ∀ r n, dispatchSyscall m sl op = .ok (r, n) → n.kernel.vfs = m.kernel.vfs) :
    namespaceAt (stepSyscall m sl op).2.kernel.vfs = namespaceAt m.kernel.vfs := by
  unfold stepSyscall
  split
  · rfl
  · rename_i r n h
    have eq := hvfs r n h
    split
    · split
      · exact congrArg namespaceAt eq
      · exact (liveInodes_namespace n.kernel.vfs _).trans (congrArg namespaceAt eq)
    · rfl

theorem fdRead_fds_vfs {m n : Machine} {sl : StepSlice} {fd cnt : Nat}
    {atOff : Option Nat} {r : Ret Bytes} (h : fdRead m sl fd cnt atOff = .ok (r, n)) :
    n.fds = m.fds ∧ n.kernel.vfs = m.kernel.vfs := by
  cases look : m.lookup fd with
  | error _ => simp [fdRead, look, Bind.bind, Except.bind] at h
  | ok v =>
    rcases v with ⟨oid, d⟩
    cases ht : d.target <;>
      simp [fdRead, look, ht, Bind.bind, Except.bind, Pure.pure, Except.pure,
        throw, throwThe, MonadExceptOf.throw] at h <;>
      repeat' first | split at h | contradiction
    all_goals cases h
    all_goals first
      | exact ⟨rfl, rfl⟩
      | (cases atOff <;> exact ⟨rfl, rfl⟩)

/-! ### 1. `GetAttr` Laws: Pure Coalgebraic Projection, Determinism, Commutativity & Idempotence -/

theorem getAttr_publishesRead_false (q : PolyOp .getAttr) : q.toSys.publishesRead = false := by
  cases q with
  | getAttr sub =>
    cases sub with
    | stat ref => cases ref <;> rfl
    | fsStat ref => cases ref <;> rfl
    | clock b => cases b <;> rfl
    | _ => rfl

/-- Exact Coalgebraic Purity: every `GetAttr` operation leaves the raw `Machine` state bit-identical. -/
theorem getAttr_dispatch_pure (m : Machine) (sl : StepSlice) (q : PolyOp .getAttr)
    {r : Ret q.Result} {n : Machine} (h : dispatchOp m sl q = .ok (r, n)) : n = m := by
  cases q with
  | getAttr sub =>
    cases sub with
    | stat ref =>
      cases ref <;> {
        simp only [dispatchOp, PolyOp.toSys, dispatchSyscall, Bind.bind, Except.bind,
          Pure.pure, Except.pure] at h
        repeat' first | (cases h; rfl) | split at h | contradiction
      }
    | fsStat ref =>
      cases ref <;> {
        simp only [dispatchOp, PolyOp.toSys, dispatchSyscall, Bind.bind, Except.bind,
          Pure.pure, Except.pure, discard, Functor.mapConst] at h
        repeat' first | (cases h; rfl) | split at h | contradiction
      }
    | clock b =>
      cases b <;> {
        simp only [dispatchOp, PolyOp.toSys, dispatchSyscall, Pure.pure, Except.pure] at h
        cases h; rfl
      }
    | _ =>
      simp only [dispatchOp, PolyOp.toSys, dispatchSyscall, sysGetSockAddr, sysGetxattr, sysListxattr,
        Bind.bind, Except.bind, Pure.pure, Except.pure] at h
      repeat' first | (cases h; rfl) | split at h | contradiction

/-- Scheduler & Signal Independence: `GetAttr` never depends on `StepSlice` (`intrBefore`, `maxBytes`). -/
theorem getAttr_slice_independent (m : Machine) (sl₁ sl₂ : StepSlice) (q : PolyOp .getAttr) :
    stepOp m sl₁ q = stepOp m sl₂ q := by
  have hd : dispatchSyscall m sl₁ q.toSys = dispatchSyscall m sl₂ q.toSys := by
    cases q with
    | getAttr sub =>
      cases sub with
      | stat ref => cases ref <;> rfl
      | fsStat ref => cases ref <;> rfl
      | clock b => cases b <;> rfl
      | _ => rfl
  unfold stepOp stepSyscall
  rw [hd]

theorem getAttr_preserves_holds (m : Machine) (sl : StepSlice) (q : PolyOp .getAttr) (fd oid : Nat) :
    Holds (stepOp m sl q).2 fd oid ↔ Holds m fd oid :=
  holds_iff_of_fds_eq (step_fds_of_dispatch fun _ _ h =>
    congrArg Machine.fds (getAttr_dispatch_pure m sl q h)) fd oid

theorem getAttr_preserves_namespace (m : Machine) (sl : StepSlice) (q : PolyOp .getAttr) :
    namespaceAt (stepOp m sl q).2.kernel.vfs = namespaceAt m.kernel.vfs :=
  step_namespace_of_dispatch_vfs fun _ _ h =>
    congrArg (fun x => x.kernel.vfs) (getAttr_dispatch_pure m sl q h)

theorem getAttr_accounted_state (m : Machine) (hacc : m.account = m) (sl : StepSlice)
    (q : PolyOp .getAttr) : (stepOp m sl q).2 = m := by
  unfold stepOp stepSyscall
  cases h : dispatchSyscall m sl q.toSys with
  | error _ => rfl
  | ok pair =>
    rcases pair with ⟨r, n⟩
    have eq := getAttr_dispatch_pure m sl q h
    subst eq
    simp only [getAttr_publishesRead_false, Bool.false_eq_true, ↓reduceIte, hacc]
    split <;> rfl

/-- Any two `GetAttr` projections strictly commute on accounted states. -/
theorem getAttr_commutes (m : Machine) (hacc : m.account = m) (sl₁ sl₂ : StepSlice)
    (q₁ q₂ : PolyOp .getAttr) :
    let (r₁, m₁) := stepOp m sl₁ q₁
    let (r₂, m₂) := stepOp m₁ sl₂ q₂
    let (r₂', n₁) := stepOp m sl₂ q₂
    let (r₁', n₂) := stepOp n₁ sl₁ q₁
    (r₁, r₂, m₂) = (r₁', r₂', n₂) := by
  have h1 := getAttr_accounted_state m hacc sl₁ q₁
  have h2 := getAttr_accounted_state m hacc sl₂ q₂
  simp only [h1, h2]

/-- Repeating any `GetAttr` projection is idempotent and yields the exact same observation. -/
theorem getAttr_idempotent (m : Machine) (hacc : m.account = m) (sl : StepSlice)
    (q : PolyOp .getAttr) :
    let (r₁, m₁) := stepOp m sl q
    let (r₂, m₂) := stepOp m₁ sl q
    r₁ = r₂ ∧ m₂ = m := by
  dsimp only
  have h1 := getAttr_accounted_state m hacc sl q
  rw [h1]
  exact ⟨rfl, h1⟩

/-! ### 2. `SetAttr` Laws: Atomic Control-Plane Update & Descriptor Binding Invariance -/

/-- `SetAttr` executes atomically without `StepSlice` short-counts or `EINTR`. -/
theorem setAttr_slice_independent (m : Machine) (sl₁ sl₂ : StepSlice) (u : PolyOp .setAttr) :
    stepOp m sl₁ u = stepOp m sl₂ u := by
  have hd : dispatchSyscall m sl₁ u.toSys = dispatchSyscall m sl₂ u.toSys := by
    cases u with
    | setAttr sub =>
      cases sub with
      | chmod ref _ => cases ref <;> rfl
      | chdir ref => cases ref <;> rfl
      | sockConnect _ ref => cases ref <;> rfl
      | _ => rfl
  unfold stepOp stepSyscall
  rw [hd]

private theorem setAttr_nonCloexec_fds (m : Machine) (sl : StepSlice) (sub : SetAttrOp)
    (hnc : ∀ f b, sub ≠ .cloexec f b) {r : Ret (PolyOp.setAttr sub).Result} {n : Machine}
    (h : dispatchSyscall m sl (PolyOp.setAttr sub).toSys = .ok (r, n)) : n.fds = m.fds := by
  cases sub with
  | cloexec f b => exact absurd rfl (hnc f b)
  | chmod ref mode =>
    cases ref <;> {
      simp only [PolyOp.toSys, dispatchSyscall, sysFchmod, Bind.bind, Except.bind, Pure.pure, Except.pure,
        throw, throwThe, MonadExceptOf.throw] at h
      repeat' first | (cases h; rfl) | split at h | contradiction
    }
  | chdir ref =>
    cases ref <;> {
      simp only [PolyOp.toSys, dispatchSyscall, sysFchdir, Bind.bind, Except.bind, Pure.pure, Except.pure,
        throw, throwThe, MonadExceptOf.throw, discard, Functor.mapConst] at h
      repeat' first | (cases h; rfl) | split at h | contradiction
    }
  | sockConnect sfd ref =>
    cases ref <;> {
      simp only [PolyOp.toSys, dispatchSyscall, sysConnectSock, Bind.bind, Except.bind, Pure.pure, Except.pure,
        throw, throwThe, MonadExceptOf.throw] at h
      repeat' first | (cases h; rfl) | split at h | contradiction
    }
  | _ =>
    simp only [PolyOp.toSys, dispatchSyscall, fdSeek, sysFtruncate, sysUtimensat,
      sysSetxattr, sysFlock, sysBindSock, sysListenSock, sysSetSockOptBool,
      Bind.bind, Except.bind, Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
    repeat' first | (cases h; rfl) | split at h | contradiction

/-- Descriptor Ownership Invariance: `SetAttr` never allocates, closes, or re-targets any FD. -/
theorem setAttr_preserves_holds (m : Machine) (sl : StepSlice) (u : PolyOp .setAttr) (fd oid : Nat) :
    Holds (stepOp m sl u).2 fd oid ↔ Holds m fd oid := by
  cases u with
  | setAttr sub =>
    by_cases hc : ∃ f b, sub = .cloexec f b
    · obtain ⟨tfd, on, rfl⟩ := hc
      unfold stepOp stepSyscall dispatchSyscall PolyOp.toSys
      cases look : m.lookup tfd with
      | error _ => simp [look, Bind.bind, Except.bind]
      | ok pair =>
        rcases pair with ⟨tid, _⟩
        have hheld : Holds m tfd tid := by
          unfold Holds Machine.fds
          cases he : m.proc.fds[tfd]? <;>
            simp [Machine.lookup, Machine.fds, he, throw, throwThe, MonadExceptOf.throw] at look
          rename_i entry
          cases hd : m.kernel.ofds[entry.ofd]? <;> simp [hd, Pure.pure, Except.pure] at look
          exact ⟨entry, rfl, look.1⟩
        simp only [look, Bind.bind, Except.bind, Pure.pure, Except.pure, SysOp.publishesRead,
          Bool.false_eq_true, ↓reduceIte]
        split
        · simp only [Holds, Machine.account, Machine.fds, Machine.setFds]
          by_cases eq : tfd = fd
          · subst eq
            obtain ⟨e₀, he₀, hid₀⟩ := hheld
            simp only [Std.TreeMap.getElem?_insert_self, Option.some.injEq, exists_eq_left']
            constructor
            · intro h; subst h; exact ⟨e₀, he₀, hid₀⟩
            · rintro ⟨e', he', rfl⟩
              change m.proc.fds[tfd]? = some e₀ at he₀
              rw [he₀] at he'; cases he'; exact hid₀.symm
          · have hcmp : compare tfd fd ≠ .eq := by simp [eq]
            simp only [Std.TreeMap.getElem?_insert, hcmp, ↓reduceIte]
        · exact Iff.rfl
    · apply holds_iff_of_fds_eq
      exact step_fds_of_dispatch fun r n h =>
        setAttr_nonCloexec_fds m sl sub (fun f b hsub => hc ⟨f, b, hsub⟩) h

theorem setAttr_nonFs_preserves_namespace (m : Machine) (safe : ReadOnlyRegularFds m)
    (sl : StepSlice) (u : PolyOp .setAttr) (noFs : u.cap ≠ .fsPathCap) :
    namespaceAt (stepOp m sl u).2.kernel.vfs = namespaceAt m.kernel.vfs :=
  (step_frame m safe sl u.toSys noFs).1

/-! ### 3. `Observe` Laws: Unconditional Handle & VFS Namespace Non-Mutation -/

private theorem observe_dispatch_fds_vfs (m : Machine) (sl : StepSlice) (o : PolyOp .observe)
    {r : Ret o.Result} {n : Machine} (h : dispatchOp m sl o = .ok (r, n)) :
    n.fds = m.fds ∧ n.kernel.vfs = m.kernel.vfs := by
  cases o with
  | observe sub =>
    cases sub with
    | stream sfd cnt off =>
      cases off <;> {
        simp only [dispatchOp, PolyOp.toSys, dispatchSyscall] at h
        obtain ⟨_, hr⟩ := packRead_source h
        exact fdRead_fds_vfs hr
      }
    | dgram sfd cnt =>
      simp only [dispatchOp, PolyOp.toSys, dispatchSyscall] at h
      obtain ⟨_, hr⟩ := packRecv_source h
      exact fdRead_fds_vfs hr
    | _ =>
      simp only [dispatchOp, PolyOp.toSys, dispatchSyscall, sysGetdents, sysWaitChildUsage,
        sysGetrandom, sysGetSockError, sysTakeSignals,
        Bind.bind, Except.bind, Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
      repeat' first | (cases h; exact ⟨rfl, rfl⟩) | split at h | contradiction

theorem observe_preserves_holds (m : Machine) (sl : StepSlice) (o : PolyOp .observe) (fd oid : Nat) :
    Holds (stepOp m sl o).2 fd oid ↔ Holds m fd oid :=
  holds_iff_of_fds_eq (step_fds_of_dispatch fun _ _ h =>
    (observe_dispatch_fds_vfs m sl o h).1) fd oid

/-- Every `Observe` operation unconditionally preserves the VFS namespace (even with writable FDs). -/
theorem observe_preserves_namespace (m : Machine) (sl : StepSlice) (o : PolyOp .observe) :
    namespaceAt (stepOp m sl o).2.kernel.vfs = namespaceAt m.kernel.vfs :=
  step_namespace_of_dispatch_vfs fun _ _ h => (observe_dispatch_fds_vfs m sl o h).2

/-! ### 4. `Await` Laws: Spatial Invariance & Monotonic Clock Advancement -/

private theorem await_dispatch_spatial_and_clock (m : Machine) (sl : StepSlice) (w : PolyOp .await)
    {r : Ret w.Result} {n : Machine} (h : dispatchOp m sl w = .ok (r, n)) :
    n.fds = m.fds ∧ n.kernel.vfs = m.kernel.vfs ∧ m.kernel.clock ≤ n.kernel.clock := by
  cases w with
  | await sub =>
    cases sub with
    | poll reqs ms sigs =>
      simp only [dispatchOp, PolyOp.toSys, dispatchSyscall, Pure.pure, Except.pure] at h
      injection h with hp
      have eq : (pollAll m sl reqs ms sigs).2 = n := congrArg Prod.snd hp
      rw [← eq]
      dsimp only [pollAll]
      split
      · exact ⟨rfl, rfl, Nat.le_refl _⟩
      · split
        · exact ⟨rfl, rfl, Nat.le_refl _⟩
        · cases ms with
          | none => exact ⟨rfl, rfl, Nat.le_refl _⟩
          | some _ => exact ⟨rfl, rfl, Nat.le_add_right _ _⟩
    | sleep ns =>
      simp only [dispatchOp, PolyOp.toSys, dispatchSyscall, Bind.bind, Except.bind,
        Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
      split at h <;> try contradiction
      injection h with hp; injection hp with _ h2; subst h2
      exact ⟨rfl, rfl, Nat.le_add_right _ _⟩

theorem await_preserves_holds (m : Machine) (sl : StepSlice) (w : PolyOp .await) (fd oid : Nat) :
    Holds (stepOp m sl w).2 fd oid ↔ Holds m fd oid :=
  holds_iff_of_fds_eq (step_fds_of_dispatch fun _ _ h =>
    (await_dispatch_spatial_and_clock m sl w h).1) fd oid

theorem await_preserves_namespace (m : Machine) (sl : StepSlice) (w : PolyOp .await) :
    namespaceAt (stepOp m sl w).2.kernel.vfs = namespaceAt m.kernel.vfs :=
  step_namespace_of_dispatch_vfs fun _ _ h => (await_dispatch_spatial_and_clock m sl w h).2.1

/-- Temporal Monotonicity: `Await` never turns back the monotonic kernel clock. -/
theorem await_clock_monotone (m : Machine) (sl : StepSlice) (w : PolyOp .await) :
    m.kernel.clock ≤ (stepOp m sl w).2.kernel.clock := by
  unfold stepOp stepSyscall
  cases h : dispatchSyscall m sl w.toSys with
  | error _ => exact Nat.le_refl _
  | ok pair =>
    rcases pair with ⟨r, n⟩
    have hc := (await_dispatch_spatial_and_clock m sl w h).2.2
    dsimp only
    split
    · split <;> exact hc
    · exact Nat.le_refl _

end LojitaCtx.Posix

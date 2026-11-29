import LojitaCtx.Posix.Kernel

namespace LojitaCtx.Posix

def namespaceAt (t : InodeTable) (id : Nat) : Option Inode :=
  (t.nodes[id]?).bind fun n => if n.nlink = 0 then none else some {n with openRefs := 0}

theorem liveInodes_namespace (t : InodeTable) (ds : Table OpenFileDesc) :
    namespaceAt (liveInodes t ds) = namespaceAt t := by
  funext i
  cases h : t.nodes[i]? with
  | none => simp [namespaceAt, liveInodes, h]
  | some n =>
    by_cases orphan : n.nlink = 0 <;> by_cases closed : targetCount ds (.inode i) = 0 <;>
      simp [namespaceAt, liveInodes, h, orphan, closed]

def SafeDesc (t : InodeTable) (d : OpenFileDesc) : Prop :=
  ∀ i n bytes, d.target = .inode i → t.nodes[i]? = some n →
    n.payload = .reg bytes → d.flags.access = .readOnly

def ReadOnlyRegularFds (m : Machine) : Prop :=
  ∀ (fd : Nat) (e : FdEntry) (d : OpenFileDesc), m.fds[fd]? = some e →
    m.kernel.ofds[e.ofd]? = some d → SafeDesc m.kernel.vfs d

abbrev Stable (m n : Machine) := n.kernel.vfs = m.kernel.vfs ∧ ReadOnlyRegularFds n

theorem lookup_safe {m : Machine} (safe : ReadOnlyRegularFds m)
    {fd id : Nat} {d : OpenFileDesc} (lookup : m.lookup fd = .ok (id,d)) :
    SafeDesc m.kernel.vfs d := by
  cases he : m.fds[fd]? <;> simp [Machine.lookup,he,throw,throwThe,MonadExceptOf.throw] at lookup
  rename_i e
  cases hd : m.kernel.ofds[e.ofd]? <;> simp [hd,Pure.pure,Except.pure] at lookup
  obtain ⟨rfl,rfl⟩ := lookup
  exact safe _ _ _ he hd

theorem same_rights {t : InodeTable} {a b : OpenFileDesc} (ha : SafeDesc t a)
    (target : b.target = a.target) (access : b.flags.access = a.flags.access) : SafeDesc t b := by
  intro i n bs d node reg
  exact access.trans (ha i n bs (target.symm.trans d) node reg)

theorem update_desc {m : Machine} (safe : ReadOnlyRegularFds m) (id : Nat)
    (d : OpenFileDesc) (good : SafeDesc m.kernel.vfs d) :
    ReadOnlyRegularFds (m.setDesc id d) := by
  intro fd e desc fe de
  change (m.kernel.ofds.insert id d)[e.ofd]? = some desc at de
  by_cases h : id = e.ofd
  · subst id; simp at de; subst desc; exact good
  · simp [Std.TreeMap.getElem?_insert,h] at de
    exact safe fd e desc fe de

theorem alias_fd {m : Machine} (safe : ReadOnlyRegularFds m) (fd id : Nat) (flag : Bool)
    (held : ∃ (src : Nat) (e : FdEntry), m.fds[src]? = some e ∧ e.ofd = id) :
    ReadOnlyRegularFds (m.setFds (m.fds.insert fd ⟨id,flag⟩)) := by
  intro f e d fe de
  change (m.fds.insert fd ⟨id,flag⟩)[f]? = some e at fe
  by_cases h : fd = f
  · subst f; simp at fe; subst e
    obtain ⟨src,entry,hsrc,rfl⟩ := held
    exact safe src entry d hsrc de
  · simp [Std.TreeMap.getElem?_insert,h] at fe
    exact safe f e d fe de

theorem held_lookup {m : Machine} {fd id : Nat} {d : OpenFileDesc}
    (look : m.lookup fd = .ok (id,d)) : ∃ (src : Nat) (e : FdEntry), m.fds[src]? = some e ∧ e.ofd = id := by
  cases he : m.fds[fd]? <;> simp [Machine.lookup,he,throw,throwThe,MonadExceptOf.throw] at look
  rename_i e
  cases hd : m.kernel.ofds[e.ofd]? <;> simp [hd,Pure.pure,Except.pure] at look
  exact ⟨fd,e,he,look.1⟩

theorem erase_fd {m : Machine} (safe : ReadOnlyRegularFds m) (fd : Nat) :
    ReadOnlyRegularFds (m.setFds (m.fds.erase fd)) := by
  intro f e d fe de
  change (m.fds.erase fd)[f]? = some e at fe
  by_cases h : fd = f
  · subst f; simp at fe
  · simp [Std.TreeMap.getElem?_erase,h] at fe
    exact safe f e d fe de

theorem eraseMany_frame (m : Machine) (safe : ReadOnlyRegularFds m) (xs : List Nat) :
    Stable m (eraseManyFds m xs) := by
  induction xs generalizing m with
  | nil => exact ⟨rfl, safe⟩
  | cons fd rest ih =>
    have sub := ih (m.setFds (m.fds.erase fd)) (erase_fd safe fd)
    exact ⟨sub.1, sub.2⟩

theorem aliasChild_frame (m n : Machine) (safe : ReadOnlyRegularFds m) (base : Nat)
    (pairs : List (Fd × Fd)) {slots : List Nat}
    (h : aliasChildFds m base pairs = .ok (slots, n)) : Stable m n := by
  induction pairs generalizing m n base slots with
  | nil =>
    simp [aliasChildFds] at h
    obtain ⟨_, rfl⟩ := h
    exact ⟨rfl, safe⟩
  | cons hd rest ih =>
    rcases hd with ⟨pfd, cfd⟩
    cases look : m.lookup pfd with
    | error e => simp [aliasChildFds, look, Bind.bind, Except.bind] at h
    | ok pair =>
      rcases pair with ⟨ofd, d⟩
      simp only [aliasChildFds, look, Bind.bind, Except.bind] at h
      cases hrec : aliasChildFds (m.setFds (m.fds.insert base ⟨ofd, true⟩)) (base + 1) rest with
      | error e => simp [hrec] at h
      | ok res =>
        rcases res with ⟨restSlots, m₂⟩
        simp [hrec, Pure.pure, Except.pure] at h
        obtain ⟨_, rfl⟩ := h
        exact ih (m.setFds (m.fds.insert base ⟨ofd, true⟩)) m₂
          (alias_fd safe base ofd true (held_lookup look)) (base + 1) hrec

theorem safe_account (m : Machine) (safe : ReadOnlyRegularFds m) : ReadOnlyRegularFds m.account := by
  intro fd e d fe de i n bs tgt found reg
  change (liveOfds m.proc m.kernel.ofds)[e.ofd]? = some d at de
  rw [liveOfds, Std.TreeMap.getElem?_filterMap'] at de
  obtain ⟨old,oldD,adj⟩ := Option.bind_eq_some_iff.mp de
  dsimp only at adj
  split at adj <;> simp_all only [Option.some.injEq, reduceCtorEq]
  subst d
  change (liveInodes m.kernel.vfs _).nodes[i]? = some n at found
  rw [liveInodes, Std.TreeMap.getElem?_filterMap'] at found
  obtain ⟨original,oldN,kept⟩ := Option.bind_eq_some_iff.mp found
  dsimp only at kept
  split at kept <;> simp_all only [Option.some.injEq, reduceCtorEq]
  subst n
  exact safe fd e old fe oldD i original bs tgt oldN reg

theorem allocate_frame {m n : Machine} (s : ReadOnlyRegularFds m) (target : KernelTarget)
    (flags : OpenFlags) (nonFile : ∀ i, target ≠ .inode i) {fd : Nat}
    (h : m.allocate target flags = .ok (fd,n)) : Stable m n := by
  unfold Machine.allocate at h
  split at h <;> try contradiction
  rename_i newFd _
  simp only [Pure.pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at h
  obtain ⟨rfl,rfl⟩ := h
  refine ⟨rfl, ?_⟩
  intro f e d fe de
  change (m.fds.insert _ _)[f]? = some e at fe
  change (m.kernel.ofds.insert _ _)[e.ofd]? = some d at de
  by_cases fresh : tableFresh m.kernel.ofds = e.ofd
  · simp only [Std.TreeMap.getElem?_insert,Std.compare_eq_iff_eq,fresh,ite_true,Option.some.injEq] at de
    subst d
    intro i _ _ eq
    exact False.elim (nonFile i eq)
  · simp [Std.TreeMap.getElem?_insert, fresh] at de
    by_cases same : newFd = f
    · subst f; simp at fe; subst e; exact False.elim (fresh rfl)
    · simp [Std.TreeMap.getElem?_insert,same] at fe
      exact s f e d fe de

end LojitaCtx.Posix

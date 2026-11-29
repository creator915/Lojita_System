import LojitaCtx.Posix.PolyOp
import LojitaCtx.Posix.Program

namespace LojitaCtx.Posix

@[simp] theorem Ret.map_id {α : Type} (r : Ret α) : r.map id = r := by
  cases r <;> rfl

@[simp] theorem Ret.map_comp {α β γ : Type} (f : β → γ) (g : α → β) (r : Ret α) :
    (r.map g).map f = r.map (f ∘ g) := by
  cases r <;> rfl

@[simp] theorem stepPoly_id {cls : OpClass} (m : Machine) (sl : StepSlice) (op : PolyOp cls) :
    stepPoly m sl ⟨cls, op, id⟩ = stepOp m sl op := by
  unfold stepPoly
  cases stepOp m sl op with
  | mk r m' => cases r <;> rfl

private theorem vfsRenameat2_plain (t : InodeTable) (root d₁ : InodeId) (p : Bytes)
    (d₂ : InodeId) (q : Bytes) :
    vfsRenameat2 t root d₁ p d₂ q false false = vfsRenameat t root d₁ p d₂ q := by
  unfold vfsRenameat2
  cases vfsRenameat t root d₁ p d₂ q <;> rfl

/-- Lifting any base `SysOp` into the 7-class `PolyOp` algebra preserves its exact capability. -/
@[simp] theorem liftSysOp_cap (op : SysOp) : (liftSysOp op).op.cap = op.cap := by
  cases op <;> simp [liftSysOp, PolyOp.cap, PolyOp.toSys, SysOp.cap] <;> split <;> rfl

private theorem map_id_pair {A : Type} (p : Transition A) :
    (p.1.map id, p.2) = p := by
  rcases p with ⟨r, m⟩; cases r <;> rfl

/-- Stepwise Complete Coverage Theorem:
    Every single one of the 82 base `SysOp`s is simulated with exact observational and
    post-state equality by its lifted `PolyOp` + pure Coyoneda projection, under all
    machine states `m` and all non-deterministic scheduler slices `sl`. -/
theorem stepPoly_liftSysOp (m : Machine) (sl : StepSlice) (op : SysOp) :
    stepPoly m sl (liftSysOp op) = stepSyscall m sl op := by
  cases op with
  | renameat d p e q =>
    dsimp only [liftSysOp, stepPoly, stepOp, PolyOp.toSys]
    refine (map_id_pair _).trans ?_
    simp only [stepSyscall, dispatchSyscall, SysOp.publishesRead, Bool.false_eq_true, ↓reduceIte,
      Bind.bind, Except.bind, Pure.pure, Except.pure]
    cases m.dirStart d p with
    | error _ => rfl
    | ok s1 =>
      dsimp only
      cases m.dirStart e q with
      | error _ => rfl
      | ok s2 =>
        dsimp only
        rw [vfsRenameat2_plain]
        cases vfsRenameat m.kernel.vfs m.proc.root s1 p s2 q <;> rfl
  | tcsetattr fd a =>
    dsimp only [liftSysOp, stepPoly, stepOp, PolyOp.toSys]
    refine (map_id_pair _).trans ?_
    simp only [stepSyscall, dispatchSyscall, SysOp.publishesRead, Bool.false_eq_true, ↓reduceIte,
      Bind.bind, Except.bind, Pure.pure, Except.pure]
    cases ttyOf m fd <;> rfl
  | socketStream nb ce =>
    dsimp only [liftSysOp, stepPoly, stepOp, PolyOp.toSys]
    refine (map_id_pair _).trans ?_
    have hp : (SockProto.stream != SockProto.stream) = false := by decide
    simp only [stepSyscall, dispatchSyscall, sysSocketProto, hp, SysOp.publishesRead,
      Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, Pure.pure, Except.pure]
    cases (m.setSock (tableFresh m.kernel.socks) {}).allocate (.sock (tableFresh m.kernel.socks))
      { access := .readWrite, nonblock := nb, cloexec := ce } <;> rfl
  | socketEx ux dg nb ce =>
    dsimp only [liftSysOp, stepPoly, stepOp, PolyOp.toSys]
    have hdg : ((if dg then SockProto.dgram else SockProto.stream) != SockProto.stream) = dg := by
      cases dg <;> decide
    refine (map_id_pair _).trans ?_
    simp only [stepSyscall, dispatchSyscall, sysSocketProto, sysSocketEx, hdg, SysOp.publishesRead,
      Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, Pure.pure, Except.pure]
    cases (m.setSock (tableFresh m.kernel.socks) { dgram := dg, connected := dg }).allocate
      (.sock (tableFresh m.kernel.socks)) { access := .readWrite, nonblock := nb, cloexec := ce } <;> rfl
  | lookupEnv name =>
    dsimp only [liftSysOp, stepPoly, stepOp, PolyOp.toSys]
    simp only [stepSyscall, dispatchSyscall, Pure.pure, Except.pure,
      SysOp.publishesRead, Bool.false_eq_true, ↓reduceIte]
    cases fdLinks m.proc m.kernel.ofds <;> rfl
  | waitChild cfd nh =>
    dsimp only [liftSysOp, stepPoly, stepOp, PolyOp.toSys]
    unfold stepSyscall dispatchSyscall sysWaitChild sysWaitChildUsage
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw,
      SysOp.publishesRead, Bool.false_eq_true, ↓reduceIte]
    cases m.lookup cfd with
    | error _ => rfl
    | ok pair =>
      dsimp only
      cases pair.2.target with
      | child cid =>
        dsimp only
        cases m.kernel.children[cid]? with
        | none => rfl
        | some ch =>
          dsimp only
          cases ch.status with
          | none =>
            dsimp only
            cases fdLinks m.proc m.kernel.ofds <;> cases nh <;> rfl
          | some _ =>
            dsimp only
            cases fdLinks m.proc m.kernel.ofds <;> rfl
      | _ => rfl
  | _ =>
    dsimp only [liftSysOp, stepPoly, stepOp, PolyOp.toSys]
    exact map_id_pair _

/-- Section-Retraction Law: lowering any `PolyOp` to `SysOp` and lifting back preserves semantics. -/
theorem stepPoly_lift_toSys {cls : OpClass} (m : Machine) (sl : StepSlice) (op : PolyOp cls) :
    stepPoly m sl (liftSysOp op.toSys) = stepOp m sl op :=
  stepPoly_liftSysOp m sl op.toSys

/-! ### Explicit Algebraic Subsumption Equations for Eliminated Legacy Operations -/

theorem socketStream_subsumed (m : Machine) (sl : StepSlice) (nb ce : Bool) :
    stepSyscall m sl (.socketStream nb ce) =
      stepOp m sl (.acquire (.socket .inet .stream nb ce)) := by
  rw [← stepPoly_liftSysOp]; exact map_id_pair _

theorem socketEx_subsumed (m : Machine) (sl : StepSlice) (ux dg nb ce : Bool) :
    stepSyscall m sl (.socketEx ux dg nb ce) =
      stepOp m sl (.acquire (.socket (if ux then .unix else .inet) (if dg then .dgram else .stream) nb ce)) := by
  rw [← stepPoly_liftSysOp]; exact map_id_pair _

theorem renameat_subsumed (m : Machine) (sl : StepSlice) (d : DirFd) (p : Bytes) (e : DirFd) (q : Bytes) :
    stepSyscall m sl (.renameat d p e q) =
      stepOp m sl (.mutate (.graph (.rename d p e q false false))) := by
  rw [← stepPoly_liftSysOp]; exact map_id_pair _

theorem tcsetattr_subsumed (m : Machine) (sl : StepSlice) (fd : Fd) (a : Termios) :
    stepSyscall m sl (.tcsetattr fd a) =
      stepOp m sl (.setAttr (.ttyAttr fd .now a)) := by
  rw [← stepPoly_liftSysOp]; exact map_id_pair _

theorem lookupEnv_subsumed (m : Machine) (sl : StepSlice) (name : Bytes) :
    stepSyscall m sl (.lookupEnv name) =
      let (r, m') := stepOp m sl (.getAttr .environ)
      (r.map fun es => (es.find? (fun e => e.1 == name)).map Prod.snd, m') :=
  (stepPoly_liftSysOp m sl (.lookupEnv name)).symm

theorem waitChild_subsumed (m : Machine) (sl : StepSlice) (cfd : Fd) (nh : Bool) :
    stepSyscall m sl (.waitChild cfd nh) =
      let (r, m') := stepOp m sl (.observe (.childReap cfd nh))
      (r.map (Option.map ChildReap.status), m') :=
  (stepPoly_liftSysOp m sl (.waitChild cfd nh)).symm

/-! ### Whole-Program & Stateful Machine Polymorphic Abstraction (`FreePoly` & `PolyMachine`) -/

/-- Finite interaction trees generated exclusively by the 7 polymorphic operation classes. -/
inductive FreePoly (Δ : List Cap) (A : Type) where
  | pure (value : A)
  | step {cls : OpClass} (op : PolyOp cls) (allowed : op.cap ∈ Δ)
      (next : Ret op.Result → FreePoly Δ A)

def FreePoly.ctorIdx {Δ A} : FreePoly Δ A → Nat
  | .pure _ => 0
  | .step .. => 1

def FreePoly.bind {Δ : List Cap} {A B : Type} (p : FreePoly Δ A) (f : A → FreePoly Δ B) : FreePoly Δ B :=
  match p with
  | .pure a => f a
  | .step op h next => .step op h fun r => (next r).bind f

instance {Δ : List Cap} : Monad (FreePoly Δ) where
  pure := .pure
  bind := FreePoly.bind

instance {Δ : List Cap} : LawfulMonad (FreePoly Δ) := LawfulMonad.mk' _
  (id_map := by
    intro A p
    change p.bind (fun a => .pure a) = p
    induction p with
    | pure _ => rfl
    | step op h next ih =>
      dsimp only [FreePoly.bind]
      exact congrArg (FreePoly.step op h) (funext ih))
  (pure_bind := by intros; rfl)
  (bind_assoc := by
    intro A B C p f g
    change (p.bind f).bind g = p.bind fun a => (f a).bind g
    induction p with
    | pure _ => rfl
    | step op h next ih =>
      dsimp only [FreePoly.bind]
      exact congrArg (FreePoly.step op h) (funext ih))

def FreePoly.call {Δ : List Cap} {cls : OpClass} (op : PolyOp cls) (h : op.cap ∈ Δ) :
    FreePoly Δ (Ret op.Result) :=
  .step op h .pure

/-- Finite observation prefix over the 7 polymorphic operation classes. -/
inductive PolyPrefix (Δ : List Cap) (A : Type) where
  | done (result : A)
  | ask {cls : OpClass} (op : PolyOp cls) (allowed : op.cap ∈ Δ)
      (next : Ret op.Result → PolyPrefix Δ A)
  | suspended

def PolyPrefix.ctorIdx {Δ A} : PolyPrefix Δ A → Nat
  | .done .. => 0 | .ask .. => 1 | .suspended => 2

def FreePoly.toPrefix {Δ : List Cap} {A B : Type} (p : FreePoly Δ A)
    (f : A → PolyPrefix Δ B) : PolyPrefix Δ B :=
  match p with
  | .pure a => f a
  | .step op h next => .ask op h fun r => (next r).toPrefix f

/-- Operational semantics of an abstract `PolyPrefix` directly via `stepOp`. -/
def runPolyPrefix {Δ : List Cap} {A : Type} (p : PolyPrefix Δ A) (m : Machine)
    (schedule : List StepSlice) : SimOutcome A × Machine :=
  match p with
  | .done a => (.done a, m)
  | .suspended => (.suspended, m)
  | .ask op _ next => match schedule with
    | [] => (.suspended, m)
    | sl :: rest =>
      let (r, m') := stepOp m sl op
      runPolyPrefix (next r) m' rest
termination_by structural schedule

/-- Stateful streaming machine over the 7-class polymorphic layer. -/
structure PolyMachine (Δ : List Cap) (S A : Type) where
  init : S
  step : S → FreePoly Δ (Sum S A)

def PolyMachine.observeFrom {Δ : List Cap} {S A : Type}
    (p : PolyMachine Δ S A) (budget : Nat) (s : S) : PolyPrefix Δ A :=
  match budget with
  | 0 => match p.step s with
    | .pure (.inr a) => .done a
    | _ => .suspended
  | n + 1 => (p.step s).toPrefix fun
    | .inr a => .done a
    | .inl t => p.observeFrom n t

def PolyMachine.observe {Δ : List Cap} {S A : Type}
    (p : PolyMachine Δ S A) (budget : Nat) : PolyPrefix Δ A :=
  p.observeFrom budget p.init

theorem liftSysOp_allowed {Δ : List Cap} (op : SysOp) (h : op.cap ∈ Δ) :
    (liftSysOp op).op.cap ∈ Δ :=
  (liftSysOp_cap op).symm ▸ h

/-- Total lifting of any base `FreeSys` interaction tree into `FreePoly`. -/
def FreePoly.ofFreeSys {Δ : List Cap} {A : Type} (p : FreeSys Δ A) : FreePoly Δ A :=
  match p with
  | .pure a => .pure a
  | .step op h next =>
    let s := liftSysOp op
    .step s.op (liftSysOp_allowed op h) fun r => ofFreeSys (next (r.map s.proj))
termination_by structural p

/-- Total lifting of any base `Prefix` into `PolyPrefix`. -/
def PolyPrefix.ofSysPrefix {Δ : List Cap} {A : Type} (p : Prefix Δ A) : PolyPrefix Δ A :=
  match p with
  | .done a => .done a
  | .suspended => .suspended
  | .ask op h next =>
    let s := liftSysOp op
    .ask s.op (liftSysOp_allowed op h) fun r => ofSysPrefix (next (r.map s.proj))
termination_by structural p

/-- Total lifting of any base `PosixMachine` into `PolyMachine`. -/
def PolyMachine.ofPosixMachine {Δ : List Cap} {S A : Type}
    (M : PosixMachine Δ S A) : PolyMachine Δ S A :=
  ⟨M.init, fun s => FreePoly.ofFreeSys (M.step s)⟩

/-- Lowering `PolyPrefix` back to base `Prefix`. -/
def PolyPrefix.toSysPrefix {Δ : List Cap} {A : Type} (p : PolyPrefix Δ A) : Prefix Δ A :=
  match p with
  | .done a => .done a
  | .suspended => .suspended
  | .ask op h next => .ask op.toSys h fun r => (next r).toSysPrefix
termination_by structural p

theorem runPolyPrefix_eq_toSysPrefix {Δ : List Cap} {A : Type}
    (p : PolyPrefix Δ A) (m : Machine) (schedule : List StepSlice) :
    runPolyPrefix p m schedule = runPrefix p.toSysPrefix m schedule := by
  induction schedule generalizing p m with
  | nil => cases p <;> rfl
  | cons sl rest ih =>
    cases p with
    | done _ | suspended => rfl
    | ask op h next => exact ih (next (stepOp m sl op).1) (stepOp m sl op).2

/-- Prefix Simulation Theorem: every base `Prefix Δ A` runs identically after lifting to `PolyPrefix`. -/
theorem runPolyPrefix_ofSysPrefix {Δ : List Cap} {A : Type}
    (p : Prefix Δ A) (m : Machine) (schedule : List StepSlice) :
    runPolyPrefix (.ofSysPrefix p) m schedule = runPrefix p m schedule := by
  induction schedule generalizing p m with
  | nil => cases p <;> rfl
  | cons sl rest ih =>
    cases p with
    | done _ | suspended => rfl
    | ask op h next =>
      simp only [PolyPrefix.ofSysPrefix, runPolyPrefix, runPrefix]
      have eq := stepPoly_liftSysOp m sl op
      simp only [stepPoly] at eq
      have eq1 : (stepOp m sl (liftSysOp op).op).1.map (liftSysOp op).proj = (stepSyscall m sl op).1 :=
        congrArg Prod.fst eq
      have eq2 : (stepOp m sl (liftSysOp op).op).2 = (stepSyscall m sl op).2 :=
        congrArg Prod.snd eq
      rw [eq1, eq2]
      exact ih _ _

private theorem ofFreeSys_toPrefix {Δ : List Cap} {A B : Type}
    (p : FreeSys Δ A) (f : A → Prefix Δ B) :
    (FreePoly.ofFreeSys p).toPrefix (fun a => PolyPrefix.ofSysPrefix (f a)) =
      PolyPrefix.ofSysPrefix (p.toPrefix f) := by
  induction p with
  | pure _ => rfl
  | step op h next ih =>
    simp only [FreePoly.ofFreeSys, FreePoly.toPrefix, FreeSys.toPrefix, PolyPrefix.ofSysPrefix]
    congr 1
    funext r
    exact ih (r.map (liftSysOp op).proj)

private theorem ofPosixMachine_observeFrom {Δ : List Cap} {S A : Type}
    (M : PosixMachine Δ S A) (budget : Nat) (s : S) :
    (PolyMachine.ofPosixMachine M).observeFrom budget s =
      PolyPrefix.ofSysPrefix (M.observeFrom budget s) := by
  induction budget generalizing s with
  | zero =>
    cases h : M.step s with
    | pure res =>
      cases res <;> simp [PolyMachine.observeFrom, PosixMachine.observeFrom,
        PolyMachine.ofPosixMachine, FreePoly.ofFreeSys, PolyPrefix.ofSysPrefix, h]
    | step op allowed next =>
      simp [PolyMachine.observeFrom, PosixMachine.observeFrom,
        PolyMachine.ofPosixMachine, FreePoly.ofFreeSys, PolyPrefix.ofSysPrefix, h]
  | succ n ih =>
    simp only [PolyMachine.observeFrom, PosixMachine.observeFrom, PolyMachine.ofPosixMachine]
    rw [← ofFreeSys_toPrefix]
    congr 1
    funext x
    cases x with
    | inl t => exact ih t
    | inr a => rfl

/-- Whole-Machine Complete Coverage Theorem:
    Every `PosixMachine Δ S A` over the 82-constructor base `SysOp` layer is simulated with
    exact outcome and post-state equality by its lifted `PolyMachine Δ S A` over the
    7-class polymorphic layer, for all round budgets, initial states, and schedules. -/
theorem ofPosixMachine_simulates {Δ : List Cap} {S A : Type}
    (M : PosixMachine Δ S A) (budget : Nat) (m : Machine) (schedule : List StepSlice) :
    runPolyPrefix ((PolyMachine.ofPosixMachine M).observe budget) m schedule =
      runPrefix (M.observe budget) m schedule := by
  unfold PolyMachine.observe PosixMachine.observe
  rw [ofPosixMachine_observeFrom]
  exact runPolyPrefix_ofSysPrefix _ m schedule

end LojitaCtx.Posix

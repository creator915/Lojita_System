import LojitaCtx.Posix.Types

namespace LojitaCtx.Oracle
open LojitaCtx.Posix

/-!
# Root `Driver Server` Formal Specification (`LojitaCtx.Oracle.Spec`)

Specifies what problems the root resident `Driver Server` (`lojita-kerneld`) solves and
the machine-checked mathematical invariants it satisfies:

1. **Non-Stoppable Verification & Compilation Interface (`KernelOp` / `KernelSig`)**:
   Covers all Lean 4 Kernel demands (`checkClosed`, `checkGlue`, `satisfies`, `checkRefute`,
   `buildExe`, `verifyExeSeal`). There is **NO `stop` constructor**: no operation inside
   Lojita System can shut down the root `Driver Server`.
2. **Greatest Fixed Point / Final Coalgebra (`Server Σ := νX. ∀ q, Ret q × X`)**:
   Attains the exact inverse limit in `Type` as history-indexed response trees, with proven
   universal property (`unfold_call` and uniqueness `unfold_unique`).
3. **Cache Transparency & Multi-Process Non-Interference (`multi_process_non_interference`)**:
   Proves that stateful caching / LRU eviction refining a read-only verification spec yields
   an identical point in `Server Σ`, guaranteeing that arbitrary interleaved requests from
   concurrent client processes never affect another process's verification verdicts.
4. **Monotonic Epistemic Seal Ledger & Unforgeability (`unforged_exe_seal_across_history`)**:
   Proves that across arbitrary multi-process histories starting from an empty ledger,
   `verifyExeSeal cand = .ok true` holds ONLY if `cand` was genuinely minted by a prior
   `buildExe` call on the root `Driver Server`.
-/

/-- General request-response container signature `Σ`. -/
structure Sig where
  Op  : Type
  Ret : Op → Type

/-!
## 1. Greatest Fixed Point `Server E` (`νX. ∀ q : Op, Ret q × X`) & Universal Property
-/

/-- Concrete stateful Mealy coalgebra `(S, step)` implementing a resident service. -/
structure ServerCoalg (E : Sig) (S : Type) where
  step : S → (q : E.Op) → E.Ret q × S

/-- **Final Coalgebra (`νF_E`)**: exact greatest fixed point of `X ↦ ∀ q : E.Op, E.Ret q × X`
    in Lean's `Type`, attained as the Moore / Cofree-Comonad function over finite histories. -/
@[ext]
structure Server (E : Sig) where
  replyAt : List E.Op → (q : E.Op) → E.Ret q

namespace Server

/-- Destructor (`&` external choice): process one query `q`, returning its reply and the
    evolved `Server E`. Note there is NO `stop` destructor. -/
def call {E : Sig} (srv : Server E) (q : E.Op) : E.Ret q × Server E :=
  (srv.replyAt [] q, ⟨fun hs q' => srv.replyAt (q :: hs) q'⟩)

/-- Residual `Server E` after servicing an arbitrary sequence of requests `hs` (from one or many processes). -/
def after {E : Sig} (srv : Server E) (hs : List E.Op) : Server E :=
  ⟨fun tail q => srv.replyAt (hs ++ tail) q⟩

theorem after_nil {E : Sig} (srv : Server E) : srv.after [] = srv := rfl

theorem after_cons {E : Sig} (srv : Server E) (q : E.Op) (qs : List E.Op) :
    srv.after (q :: qs) = ((srv.call q).2).after qs := rfl

theorem after_append {E : Sig} (srv : Server E) (xs ys : List E.Op) :
    srv.after (xs ++ ys) = (srv.after xs).after ys := by
  cases srv
  simp only [Server.after, List.append_assoc]

/-- Pure stateless / stationary `Server E` (`!`-idempotent read-only oracle). -/
def ofPure {E : Sig} (spec : (q : E.Op) → E.Ret q) : Server E :=
  ⟨fun _ q => spec q⟩

theorem ofPure_call {E : Sig} (spec : (q : E.Op) → E.Ret q) (q : E.Op) :
    (ofPure spec).call q = (spec q, ofPure spec) := rfl

theorem ofPure_after {E : Sig} (spec : (q : E.Op) → E.Ret q) (noise : List E.Op) :
    (ofPure spec).after noise = ofPure spec := rfl

end Server

namespace ServerCoalg

/-- Advance internal state `S` along a finite request history `hs`. -/
def runHistory {E : Sig} {S : Type} (c : ServerCoalg E S) : S → List E.Op → S
  | s, []      => s
  | s, q :: qs => runHistory c (c.step s q).2 qs
termination_by structural _ hs => hs

theorem runHistory_append {E : Sig} {S : Type} (c : ServerCoalg E S)
    (s : S) (xs ys : List E.Op) :
    c.runHistory s (xs ++ ys) = c.runHistory (c.runHistory s xs) ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => exact ih (c.step s x).2

/-- Coinductive unfolding (`anamorphism`) from any concrete stateful coalgebra into `Server E`. -/
def unfold {E : Sig} {S : Type} (c : ServerCoalg E S) (s : S) : Server E where
  replyAt hs q := (c.step (c.runHistory s hs) q).1

/-- `unfold` is a strict coalgebra homomorphism (`rfl`!). -/
theorem unfold_call {E : Sig} {S : Type} (c : ServerCoalg E S) (s : S) (q : E.Op) :
    (c.unfold s).call q = ((c.step s q).1, c.unfold (c.step s q).2) := rfl

theorem unfold_after {E : Sig} {S : Type} (c : ServerCoalg E S) (s : S) (hs : List E.Op) :
    (c.unfold s).after hs = c.unfold (c.runHistory s hs) := by
  apply Server.ext
  funext tail q
  dsimp only [Server.after, unfold]
  rw [runHistory_append]

/-- **Universal Property of the Final Coalgebra `Server E`**:
    `c.unfold` is the UNIQUE coalgebra homomorphism from `(S, c.step)` into `Server E`. -/
theorem unfold_unique {E : Sig} {S : Type} (c : ServerCoalg E S)
    (f : S → Server E)
    (hHom : ∀ (s : S) (q : E.Op), (f s).call q = ((c.step s q).1, f (c.step s q).2)) :
    f = c.unfold := by
  funext s
  apply Server.ext
  funext hs
  induction hs generalizing s with
  | nil =>
    funext q
    exact congrArg Prod.fst (hHom s q)
  | cons q₀ tail ih =>
    funext q
    have hNext : (⟨fun hs' q' => (f s).replyAt (q₀ :: hs') q'⟩ : Server E) = f (c.step s q₀).2 :=
      congrArg Prod.snd (hHom s q₀)
    have hAt : (f s).replyAt (q₀ :: tail) q = (f (c.step s q₀).2).replyAt tail q :=
      congrFun (congrFun (congrArg Server.replyAt hNext) tail) q
    rw [hAt]
    exact congrFun (ih (c.step s q₀).2) q

end ServerCoalg

/-!
## 2. Read-Only Cache Transparency & Multi-Process Non-Interference Specification
-/

/-- Stateful implementation `c` refines a pure mathematical oracle `spec` on queries satisfying `P`
    whenever `inv` is preserved across all state transitions (including cache hits & LRU evictions). -/
def RefinesSpecOn {E : Sig} {S : Type} (P : E.Op → Prop)
    (c : ServerCoalg E S) (inv : S → Prop) (spec : (q : E.Op) → E.Ret q) : Prop :=
  ∀ (s : S), inv s →
    (∀ (q : E.Op), inv (c.step s q).2) ∧
    (∀ (q : E.Op), P q → (c.step s q).1 = spec q)

theorem runHistory_preserves_inv {E : Sig} {S : Type} {P : E.Op → Prop}
    {c : ServerCoalg E S} {inv : S → Prop} {spec : (q : E.Op) → E.Ret q}
    (hRef : RefinesSpecOn P c inv spec) {s : S} (hInv : inv s) (hs : List E.Op) :
    inv (c.runHistory s hs) := by
  induction hs generalizing s with
  | nil => exact hInv
  | cons q qs ih => exact ih ((hRef s hInv).1 q)

/-- **Cache & Eviction Transparency Theorem**:
    When every query is pure (`P := True`), stateful caching/eviction unfolds to the exact
    same `Server E` point as `Server.ofPure spec`! -/
theorem unfold_eq_ofPure {E : Sig} {S : Type}
    (c : ServerCoalg E S) (inv : S → Prop) (spec : (q : E.Op) → E.Ret q)
    (hRef : RefinesSpecOn (fun _ => True) c inv spec) {s₀ : S} (hInit : inv s₀) :
    c.unfold s₀ = Server.ofPure spec := by
  apply Server.ext
  funext hs q
  exact (hRef (c.runHistory s₀ hs) (runHistory_preserves_inv hRef hInit hs)).2 q trivial

/-- **Multi-Process Non-Interference Theorem**:
    Even after arbitrary interleaved traffic `noise` from other concurrent OS processes
    (taboo crash attempts, malformed drafts, unrelated builds), any query `q` satisfying `P`
    receives the exact mathematical verdict `spec q`! -/
theorem multi_process_non_interference {E : Sig} {S : Type} {P : E.Op → Prop}
    {c : ServerCoalg E S} {inv : S → Prop} {spec : (q : E.Op) → E.Ret q}
    (hRef : RefinesSpecOn P c inv spec) {s₀ : S} (hInit : inv s₀)
    (noise : List E.Op) (ownPrefix : List E.Op) {q : E.Op} (hP : P q) :
    ((c.unfold s₀).after noise).replyAt ownPrefix q = spec q := by
  dsimp only [Server.after, ServerCoalg.unfold]
  exact (hRef _ (runHistory_preserves_inv hRef hInit (noise ++ ownPrefix))).2 q hP

/-!
## 3. Concrete `Driver Server` Signature (`KernelOp`) & Epistemic Seals
-/

/-- Module reference: either raw UTF-8 source bytes or a 64-hex `TreeCAS` SHA-256 blob digest. -/
inductive ModRef where
  | inline  (src : Bytes)
  | casBlob (sha256 : Bytes)
  deriving Repr, Inhabited

def ModRef.ctorIdx : ModRef → Nat
  | .inline _  => 0
  | .casBlob _ => 1
deriving instance DecidableEq for ModRef

/-- Unforgeable seal for `checkClosedModule` (`0` pending axioms outside trusted base). -/
structure ClosedSeal where
  snapHash : Bytes
  modName  : Bytes
  deriving Repr, DecidableEq, Inhabited

/-- Unforgeable seal for `checkConditionalGlue` (open spec or conditional glue). -/
structure OpenSeal where
  snapHash      : Bytes
  pendingAxioms : List Bytes
  deriving Repr, DecidableEq, Inhabited

/-- Unforgeable seal for `satisfies` (`spec ⊑ impl`). -/
structure SatSeal where
  specHash : Bytes
  implHash : Bytes
  subspec  : Bool
  deriving Repr, DecidableEq, Inhabited

/-- Unforgeable seal for `checkRefutation` (`: ⊥` formal obstruction). -/
structure RefuteSeal where
  specHash : Bytes
  culprits : List Bytes
  deriving Repr, DecidableEq, Inhabited

/-- Unforgeable seal for a verified static `PosixMachine` binary stored in `TreeCAS`. -/
structure ExeSeal where
  binBlobHash : Bytes
  entry       : Bytes
  deriving Repr, DecidableEq, Inhabited

/-- Atomic operations serviced by the root `Driver Server` (`lojita-kerneld`).
    Notice:
    - Covers ALL verification & verified-build demands;
    - Contains NO `stop` constructor (cannot be shut down from inside Lojita System);
    - Contains NO child process spawning (`Harness` uses `procCap` directly). -/
inductive KernelOp where
  | checkClosed   (deps : List ModRef) (mod : ModRef)
  | checkGlue     (deps stubs : List ModRef) (mod : ModRef) (checkingSpec : Bool)
  | satisfies     (deps stubs : List ModRef) (spec impl : ModRef) (subspec : Bool)
  | checkRefute   (deps : List ModRef) (spec witness : ModRef)
  | buildExe      (deps : List ModRef) (entry : Bytes)
  | verifyExeSeal (exe : ExeSeal)
  deriving Repr, Inhabited

def KernelOp.ctorIdx : KernelOp → Nat
  | .checkClosed ..   => 0
  | .checkGlue ..     => 1
  | .satisfies ..     => 2
  | .checkRefute ..   => 3
  | .buildExe ..      => 4
  | .verifyExeSeal .. => 5
deriving instance DecidableEq, BEq for KernelOp

/-- Pure mathematical verification & deterministic CAS compilation operations. -/
def KernelOp.isStateless : KernelOp → Prop
  | .verifyExeSeal _ => False
  | _                => True

inductive KernelRetKind where
  | closed | openGlue | sat | refute | exe | sealValid
  deriving Repr, Inhabited

def KernelRetKind.ctorIdx : KernelRetKind → Nat
  | .closed => 0 | .openGlue => 1 | .sat => 2 | .refute => 3 | .exe => 4 | .sealValid => 5
deriving instance DecidableEq, BEq for KernelRetKind

def KernelRetKind.Payload : KernelRetKind → Type
  | .closed    => ClosedSeal
  | .openGlue  => OpenSeal
  | .sat       => SatSeal
  | .refute    => RefuteSeal
  | .exe       => ExeSeal
  | .sealValid => Bool

def KernelOp.retKind : KernelOp → KernelRetKind
  | .checkClosed ..   => .closed
  | .checkGlue ..     => .openGlue
  | .satisfies ..     => .sat
  | .checkRefute ..   => .refute
  | .buildExe ..      => .exe
  | .verifyExeSeal .. => .sealValid

abbrev KernelReply (k : KernelRetKind) : Type :=
  Except Bytes k.Payload

/-- Container signature of the root `Driver Server`. -/
def KernelSig : Sig where
  Op  := KernelOp
  Ret := fun q => KernelReply q.retKind

/-- The Final Coalgebra type of the root `Driver Server`. -/
abbrev KernelServer : Type := Server KernelSig

/-!
## 4. Monotonic Epistemic Seal Ledger & Unforgeability Specification
-/

structure SealLedger where
  mintedClosed : List ClosedSeal := []
  mintedSat    : List SatSeal    := []
  mintedExes   : List ExeSeal    := []
  deriving Repr, DecidableEq, Inhabited

def SealLedger.Sub (L₁ L₂ : SealLedger) : Prop :=
  (∀ c ∈ L₁.mintedClosed, c ∈ L₂.mintedClosed) ∧
  (∀ s ∈ L₁.mintedSat,    s ∈ L₂.mintedSat) ∧
  (∀ e ∈ L₁.mintedExes,   e ∈ L₂.mintedExes)

theorem SealLedger.sub_refl (L : SealLedger) : L.Sub L :=
  ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩

theorem SealLedger.sub_trans {L₁ L₂ L₃ : SealLedger}
    (h₁₂ : L₁.Sub L₂) (h₂₃ : L₂.Sub L₃) : L₁.Sub L₃ :=
  ⟨fun c h => h₂₃.1 c (h₁₂.1 c h),
   fun s h => h₂₃.2.1 s (h₁₂.2.1 s h),
   fun e h => h₂₃.2.2 e (h₁₂.2.2 e h)⟩

def MintOriginPost (L L' : SealLedger) : (q : KernelOp) → KernelSig.Ret q → Prop
  | .buildExe _ _, .ok minted =>
      minted ∈ L'.mintedExes ∧ ∀ e ∈ L'.mintedExes, e ∈ L.mintedExes ∨ e = minted
  | _, _ =>
      ∀ e ∈ L'.mintedExes, e ∈ L.mintedExes

/-- Formal soundness invariant of the root `Driver Server`'s seal ledger:
    1. Ledger grows monotonically (`L.Sub L'`);
    2. `verifyExeSeal cand` returns `.ok true` iff `cand ∈ L.mintedExes`;
    3. New `ExeSeal`s enter `mintedExes` exclusively via successful `buildExe` steps. -/
def SoundKernelLedger {S : Type} (c : ServerCoalg KernelSig S)
    (ledgerOf : S → SealLedger) (inv : S → Prop) : Prop :=
  ∀ (s : S), inv s →
    (∀ (q : KernelOp), inv (c.step s q).2 ∧ (ledgerOf s).Sub (ledgerOf (c.step s q).2)) ∧
    (∀ (cand : ExeSeal),
      (c.step s (.verifyExeSeal cand)).1 = .ok ((ledgerOf s).mintedExes.contains cand)) ∧
    (∀ (q : KernelOp), MintOriginPost (ledgerOf s) (ledgerOf (c.step s q).2) q (c.step s q).1)

/-- Predicate stating that `cand` was genuinely produced by a `.buildExe` step along `hs` from `s₀`. -/
def MintedAlongHistory {S : Type} (c : ServerCoalg KernelSig S) (s₀ : S)
    (hs : List KernelOp) (cand : ExeSeal) : Prop :=
  ∃ (pre post : List KernelOp) (deps : List ModRef) (entry : Bytes),
    hs = pre ++ (.buildExe deps entry) :: post ∧
    (c.step (c.runHistory s₀ pre) (.buildExe deps entry)).1 = .ok cand

private theorem ledger_mem_origin {S : Type} {c : ServerCoalg KernelSig S}
    {ledgerOf : S → SealLedger} {inv : S → Prop}
    (hSound : SoundKernelLedger c ledgerOf inv) :
    ∀ (hs : List KernelOp) {s₀ : S}, inv s₀ →
      inv (c.runHistory s₀ hs) ∧
      ∀ cand ∈ (ledgerOf (c.runHistory s₀ hs)).mintedExes,
        cand ∈ (ledgerOf s₀).mintedExes ∨ MintedAlongHistory c s₀ hs cand
  | [], s₀, hInv => ⟨hInv, fun _ h => Or.inl h⟩
  | q :: qs, s₀, hInv => by
    rcases hSound s₀ hInv with ⟨hStepInv, _, hMint⟩
    have hInv1 : inv (c.step s₀ q).2 := (hStepInv q).1
    rcases ledger_mem_origin hSound qs hInv1 with ⟨hInvEnd, hOriginTail⟩
    refine ⟨hInvEnd, fun cand hMemEnd => ?_⟩
    rcases hOriginTail cand hMemEnd with hInStep1 | ⟨pre, post, deps, entry, hEq, hOk⟩
    · cases q with
      | buildExe d e =>
        cases hRep : (c.step s₀ (.buildExe d e)).1 with
        | error err =>
          have hM := hMint (.buildExe d e)
          rw [hRep] at hM
          exact Or.inl (hM cand hInStep1)
        | ok m =>
          have hM := hMint (.buildExe d e)
          rw [hRep] at hM
          rcases hM.2 cand hInStep1 with hOld | rfl
          · exact Or.inl hOld
          · exact Or.inr ⟨[], qs, d, e, rfl, hRep⟩
      | checkClosed a b         => exact Or.inl ((hMint (.checkClosed a b)) cand hInStep1)
      | checkGlue a b d e       => exact Or.inl ((hMint (.checkGlue a b d e)) cand hInStep1)
      | satisfies a b d e g     => exact Or.inl ((hMint (.satisfies a b d e g)) cand hInStep1)
      | checkRefute a b d       => exact Or.inl ((hMint (.checkRefute a b d)) cand hInStep1)
      | verifyExeSeal a         => exact Or.inl ((hMint (.verifyExeSeal a)) cand hInStep1)
    · exact Or.inr ⟨q :: pre, post, deps, entry, by rw [hEq]; rfl, hOk⟩

/-- **Unforgeable `ExeSeal` Theorem**:
    Starting from an empty initial ledger, across ANY multi-process request history `hs`,
    if `verifyExeSeal cand` returns `.ok true`, then `cand` was genuinely compiled and
    minted by a prior `buildExe` invocation on the root `Driver Server`! -/
theorem unforged_exe_seal_across_history {S : Type}
    {c : ServerCoalg KernelSig S} {ledgerOf : S → SealLedger} {inv : S → Prop}
    (hSound : SoundKernelLedger c ledgerOf inv)
    {s₀ : S} (hInit : inv s₀) (hEmpty : (ledgerOf s₀).mintedExes = [])
    (hs : List KernelOp) (cand : ExeSeal)
    (hAccepted : (c.unfold s₀).replyAt hs (.verifyExeSeal cand) = .ok true) :
    MintedAlongHistory c s₀ hs cand := by
  rcases ledger_mem_origin hSound hs hInit with ⟨hInvHs, hOrigin⟩
  have hVerifyEq := (hSound (c.runHistory s₀ hs) hInvHs).2.1 cand
  dsimp only [ServerCoalg.unfold] at hAccepted
  rw [hVerifyEq] at hAccepted
  injection hAccepted with hBool
  have hMem : cand ∈ (ledgerOf (c.runHistory s₀ hs)).mintedExes :=
    List.contains_iff_mem.mp hBool
  rcases hOrigin cand hMem with hInInit | hMinted
  · rw [hEmpty] at hInInit
    exact False.elim (List.not_mem_nil hInInit)
  · exact hMinted

end LojitaCtx.Oracle

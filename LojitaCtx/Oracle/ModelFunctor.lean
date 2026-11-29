import LojitaCtx.Oracle.PolyCat

namespace LojitaCtx.Oracle

universe u

/-!
# Functor 1: Pure Denotational PolyFunctor (`ModelFunctor`)

Maps the syntactic multi-port system polycategory `OraclePolyCat` into the semantic
`TypePolyCat`, sending:
- `.srv ↦ KernelServer` (the exact Final Coalgebra `Server KernelSig = νX. ∀ q, Ret q × X`);
- `.val s ↦ s.Denote` (Cartesian values & epistemic seals).

Proves Szabo right/left identity cut laws on `TypePolyCat` and provides pure model
pairing `evalWithKernelServer` (`Prog ⊢⊣ Server` cut without `fuel`).
-/

/-- Right-nested product of port types over an ordered port list. -/
abbrev PortTuple {C : Type u} (interp : C → Type) : List C → Type
  | []      => PUnit
  | c :: cs => interp c × PortTuple interp cs

def castTuple {C : Type u} {interp : C → Type} {xs ys : List C}
    (h : xs = ys) (v : PortTuple interp xs) : PortTuple interp ys :=
  h ▸ v

def splitTuple {C : Type u} {interp : C → Type} :
    (xs ys : List C) → PortTuple interp (xs ++ ys) → PortTuple interp xs × PortTuple interp ys
  | [],      _,  v       => (PUnit.unit, v)
  | _ :: xs, ys, (x, vs) =>
    let (l, r) := splitTuple xs ys vs
    ((x, l), r)

def joinTuple {C : Type u} {interp : C → Type} :
    (xs ys : List C) → PortTuple interp xs → PortTuple interp ys → PortTuple interp (xs ++ ys)
  | [],      _,  _,      vy => vy
  | _ :: xs, ys, (x, l), vy => (x, joinTuple xs ys l vy)

theorem joinTuple_splitTuple {C : Type u} {interp : C → Type} :
    ∀ (xs ys : List C) (v : PortTuple interp (xs ++ ys)),
      joinTuple xs ys (splitTuple xs ys v).1 (splitTuple xs ys v).2 = v
  | [],      _,  _       => rfl
  | _ :: xs, ys, (x, vs) => by
    dsimp only [splitTuple, joinTuple]
    exact congrArg (x, ·) (joinTuple_splitTuple xs ys vs)

def splitAtPort {C : Type u} {interp : C → Type}
    (ys₁ : List C) (a : C) (ys₂ : List C)
    (v : PortTuple interp (ys₁ ++ a :: ys₂)) :
    PortTuple interp ys₁ × interp a × PortTuple interp ys₂ :=
  let (l, (va, r)) := splitTuple ys₁ (a :: ys₂) v
  (l, va, r)

def plugAtPort {C : Type u} {interp : C → Type}
    (us₁ : List C) (a : C) (us₂ : List C)
    (l : PortTuple interp us₁) (va : interp a) (r : PortTuple interp us₂) :
    PortTuple interp (us₁ ++ a :: us₂) :=
  joinTuple us₁ (a :: us₂) l (va, r)

def spliceAtPort {C : Type u} {interp : C → Type}
    (ys₁ zs ys₂ : List C)
    (l : PortTuple interp ys₁) (mid : PortTuple interp zs) (r : PortTuple interp ys₂) :
    PortTuple interp (ys₁ ++ zs ++ ys₂) :=
  joinTuple (ys₁ ++ zs) ys₂ (joinTuple ys₁ zs l mid) r

/-- Semantic Colored Polycategory `TypePolyCat`: colors are types `Type`, and polyarrows
    `xs ⟶ ys` are pure functions `PortTuple id xs → PortTuple id ys`. -/
abbrev TypePolyCat : ColoredPolycat.{1, 0} where
  Color := Type
  Hom xs ys := PortTuple id xs → PortTuple id ys
  idHom _ := fun v => v
  cut {xs _ _ zs ys₁ ys₂ us₁ us₂ _ _ a} p q hOut hIn hSrc hTgt := fun vSrc =>
    let vInAll := castTuple hSrc vSrc
    let (vUs1Xs, vUs2) := splitTuple (us₁ ++ xs) us₂ vInAll
    let (vUs1, vXs)    := splitTuple us₁ xs vUs1Xs
    let vYs            := castTuple hOut (p vXs)
    let (vYs1, vA, vYs2) := splitAtPort ys₁ a ys₂ vYs
    let vUs            := castTuple hIn.symm (plugAtPort us₁ a us₂ vUs1 vA vUs2)
    let vZs            := q vUs
    castTuple hTgt.symm (spliceAtPort ys₁ zs ys₂ vYs1 vZs vYs2)

/-- Right identity law of Szabo `cut` in `TypePolyCat`. -/
theorem TypePolyCat.cut_id_right {A B : Type} (p : TypePolyCat.Hom [A] [B]) :
    TypePolyCat.cut (ys₁ := []) (ys₂ := []) (us₁ := []) (us₂ := []) (a := B)
      p (TypePolyCat.idHom B) rfl rfl rfl rfl = p := by
  funext (va, u0)
  cases u0
  dsimp only [TypePolyCat, castTuple, List.nil_append, List.cons_append,
              splitTuple, splitAtPort, plugAtPort, spliceAtPort, joinTuple]
  rcases p (va, PUnit.unit) with ⟨vb, ⟨⟩⟩
  rfl

/-- Left identity law of Szabo `cut` in `TypePolyCat`. -/
theorem TypePolyCat.cut_id_left {A B : Type} (q : TypePolyCat.Hom [A] [B]) :
    TypePolyCat.cut (ys₁ := []) (ys₂ := []) (us₁ := []) (us₂ := []) (a := A)
      (TypePolyCat.idHom A) q rfl rfl rfl rfl = q := by
  funext (va, u0)
  cases u0
  dsimp only [TypePolyCat, castTuple, List.nil_append, List.cons_append,
              splitTuple, splitAtPort, plugAtPort, spliceAtPort, joinTuple]
  rcases q (va, PUnit.unit) with ⟨vb, ⟨⟩⟩
  rfl

/-- Port color map for the pure model: `.srv` maps to the Final Coalgebra `KernelServer`! -/
def ModelPortType : OraclePort → Type
  | .srv   => KernelServer
  | .val s => s.Denote

/-- Action of the pure model on each atomic `OraclePrim` generator. -/
def modelEvalPrim {xs ys : List OraclePort} (g : OraclePrim xs ys) :
    TypePolyCat.Hom (xs.map ModelPortType) (ys.map ModelPortType) :=
  match g with
  | .checkClosed => fun (srv, deps, mod, PUnit.unit) =>
      let (rep, srv') := srv.call (.checkClosed deps mod)
      (srv', rep, PUnit.unit)
  | .checkGlue spec => fun (srv, deps, stubs, mod, PUnit.unit) =>
      let (rep, srv') := srv.call (.checkGlue deps stubs mod spec)
      (srv', rep, PUnit.unit)
  | .satisfies sub => fun (srv, deps, stubs, spec, impl, PUnit.unit) =>
      let (rep, srv') := srv.call (.satisfies deps stubs spec impl sub)
      (srv', rep, PUnit.unit)
  | .checkRefute => fun (srv, deps, spec, wit, PUnit.unit) =>
      let (rep, srv') := srv.call (.checkRefute deps spec wit)
      (srv', rep, PUnit.unit)
  | .buildExe => fun (srv, deps, entry, PUnit.unit) =>
      let (rep, srv') := srv.call (.buildExe deps entry)
      (srv', rep, PUnit.unit)
  | .verifyExeSeal => fun (srv, cand, PUnit.unit) =>
      let (rep, srv') := srv.call (.verifyExeSeal cand)
      (srv', rep, PUnit.unit)
  | .constVal v => fun _ =>
      (v, PUnit.unit)
  | .mapVal f => fun (x, PUnit.unit) =>
      (f x, PUnit.unit)
  | .zipVal f => fun (x, y, PUnit.unit) =>
      (f x y, PUnit.unit)
  | .forkVal _ => fun (x, PUnit.unit) =>
      (x, x, PUnit.unit)
  | .dropVal _ => fun (_, PUnit.unit) =>
      PUnit.unit

/-- **Functor 1 (`modelPolyFunctor`)**:
    Strict structure-preserving polyfunctor `OraclePolyCat ⥤ TypePolyCat` (`map_id`, `map_cut`). -/
abbrev modelPolyFunctor : PolyFunctor OraclePolyCat TypePolyCat :=
  liftOraclePolyFunctor ModelPortType modelEvalPrim

/-- Zero-`fuel` categorical `cut` pairing a client workflow `[.srv] ⟶ [.srv, .val s]`
    against the coinductive Final Coalgebra `KernelServer` (`νF`). -/
def evalWithKernelServer {s : DataSort}
    (w : OraclePolyHom [.srv] [.srv, .val s]) (srv : KernelServer) :
    KernelServer × s.Denote :=
  let (srv', out, PUnit.unit) := (modelPolyFunctor.mapHom w) (srv, PUnit.unit)
  (srv', out)

theorem TypePolyCat.cut_thread {S A B : Type}
    (f₁ : TypePolyCat.Hom [S] [S, A]) (f₂ : TypePolyCat.Hom [S] [S, B]) (s : S) :
    (TypePolyCat.cut (ys₁ := []) (ys₂ := [A]) (us₁ := []) (us₂ := []) (a := S)
      f₁ f₂ rfl rfl rfl rfl) (s, PUnit.unit) =
      let (s₁, a, _) := f₁ (s, PUnit.unit)
      let (s₂, b, _) := f₂ (s₁, PUnit.unit)
      (s₂, b, a, PUnit.unit) := rfl

/-- Multi-session sequential composition law: threading `.srv` through `w₁` then `w₂` via
    Szabo `cut` (`threadSrv w₁ w₂`) evaluates `w₁` on `srv`, passes the evolved `srv₁` to `w₂`,
    and preserves both independent outputs `(out₂, out₁)`! -/
theorem evalWithKernelServer_threadSrv {s₁ s₂ : DataSort}
    (w₁ : OraclePolyHom [.srv] [.srv, .val s₁])
    (w₂ : OraclePolyHom [.srv] [.srv, .val s₂])
    (srv : KernelServer) :
    (modelPolyFunctor.mapHom (OraclePolyCat.threadSrv w₁ w₂)) (srv, PUnit.unit) =
      let (srv₁, out₁) := evalWithKernelServer w₁ srv
      let (srv₂, out₂) := evalWithKernelServer w₂ srv₁
      (srv₂, out₂, out₁, PUnit.unit) :=
  TypePolyCat.cut_thread (modelPolyFunctor.mapHom w₁) (modelPolyFunctor.mapHom w₂) srv

end LojitaCtx.Oracle

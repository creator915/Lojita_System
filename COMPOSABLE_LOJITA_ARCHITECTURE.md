# Composable & Self-Bootstrapping Lojita System: Master Architecture, Categorical Semantics, and Engineering Specification

> **Document Role**: Primary architectural specification and implementation runbook for developing the complete, composable, scope-isolated, and self-bootstrapping **Lojita System** (`LojitaSys/*` and `LojitaAssembler/*`) from scratch inside `/root/Documents/Codex/handoffs/CodeTransport-730010e3/lojita-slim-exp`.
>
> **Target Reader**: Autonomous formal verification and systems engineering AI agents operating under the strict **Zero-Bash / Full-`Ownership` + Resident `lojita-kerneld`** discipline.
>
> **Non-Interference Mandate**: All frozen foundations (`LojitaCtx/*`, `Lojita/*`, `LojitaDaemonNext/*`, `Ownership/*`, `LojitaKernel/*`) are **read-only (`Keep`)**. The first-generation monolithic prototype (`LojitaOrch/*`) must **not** be deleted or modified in place; the new system is built cleanly from scratch in dedicated sibling directories (`LojitaSys/` and `LojitaAssembler/`).

---

## Table of Contents

1. [Executive Context, Problem Statement, and Architectural Mandate](#1-executive-context-problem-statement-and-architectural-mandate)
2. [Inventory of Frozen Upstream Foundations & Anti-Reinvention Map](#2-inventory-of-frozen-upstream-foundations--anti-reinvention-map)
3. [Categorical Theory of Mathematical Systems, Proof as Point-Finding, and Countermodel Refutation](#3-categorical-theory-of-mathematical-systems-proof-as-point-finding-and-countermodel-refutation)
4. [Relativistic IO & Tool Scoping: Separating Meta-Layer Execution from Object-Layer Deliverables](#4-relativistic-io--tool-scoping-separating-meta-layer-execution-from-object-layer-deliverables)
5. [Zero-`Lean.*` Declarative Component & Configuration Calculus (`LojitaSys/Component/*`)](#5-zero-lean-declarative-component--configuration-calculus-lojitasyscomponent)
6. [The Downstream `Lean.*` Reflection Assembler (`LojitaAssembler/*`) & Minimal-Kernel Gate](#6-the-downstream-lean-reflection-assembler-lojitaassembler--minimal-kernel-gate)
7. [NixOS-Style Content-Addressed Derivations & `TreeCAS` `SystemClosure`](#7-nixos-style-content-addressed-derivations--treecas-systemclosure)
8. [Fractal Self-Bootstrapping, Dynamic Subsystem Derivation, and Runtime Orchestration](#8-fractal-self-bootstrapping-dynamic-subsystem-derivation-and-runtime-orchestration)
9. [Complete Module Tree, Dependency DAG, and Blueprint/Witness Separation Plan](#9-complete-module-tree-dependency-dag-and-blueprintwitness-separation-plan)
10. [Engineering Boundaries, `lojita-kerneld` Taboo Survival Guide, and Hard Constraints](#10-engineering-boundaries-lojita-kerneld-taboo-survival-guide-and-hard-constraints)
11. [Phased Implementation Roadmap & Mandatory Acceptance Gate Suites](#11-phased-implementation-roadmap--mandatory-acceptance-gate-suites)

---

## 1. Executive Context, Problem Statement, and Architectural Mandate

### 1.1 Current State of the Lojita Codebase

Prior engineering stages established and machine-verified four foundational pillars inside `/root/Documents/Codex/handoffs/CodeTransport-730010e3/lojita-slim-exp`:

1. **Canonical Categorical Calculus (`LojitaCtx.ColoredPolycategory`)**: A quotient-free, `cast`-free unification of universe-polymorphic `n → m` Colored Polycategories (`Core.lean`), iterated Displayed Fibrations (`ColorTree`, `LiftSpec`, `ColoredPolycategory.lift`, `flattenOnceAt`), tight fibered functors (`Functor.lean`), and Cruttwell–Shulman Virtual Equipments (`Equipment.lean`: `Proarrow`, `companion`, `conjoint`, `restrict`, `ProChain`, `evalChain`, `VirtualCell`, `SquareCommutes`).
2. **Formalized POSIX Narrow Waist (`LojitaCtx.Posix` & `LojitaCtx.Io`)**: All 82 Linux system calls factored into 7 categorical operation classes (`PolyOp`: `acquire | release | observe | mutate | getAttr | setAttr | await`), capability-indexed interaction trees (`FreeSys Δ A`), zero-`fuel` coalgebraic state machines (`PosixMachine Δ S A`), buffered stream machines (`LojitaCtx.Io.Buf`, `FsLib`), and machine-checked Capsicum frame invariance theorems (`PolyMeta.lean`).
3. **Resident Minimal-Kernel Compiler Daemon (`lojita-kerneld` / `LojitaDaemonNext`)**: An always-on `AF_UNIX` compiler service (`.lojita/kerneld.sock`) implementing a 4-instruction protocol (`checkModule`, `buildExe`, `verifyExeSeal`, `evalFast` — physically lacking any `stop` instruction) backed by AST syntax triage, kernel heartbeat/memory/recursion guards, transitive axiom and effect auditing (`AxiomGuard`), static Linux ELF compilation (`~7 MB` slim binaries when free of `Lean.*`), monotonic `SealLedger`, and the `LJT1` Merkle content-addressed store (`Lojita.Store.TreeCAS` at `.lojita/cas`).
4. **Ownership & Process/Service Calculus (`Ownership/*`)**: A 4-quadrant polycategorical fibration (`OwnBase.lift` over `QuadColor := { dat, res, ctrl, sharedSrv }`) modeling single-owned directory trees (`ResSt`), finite concurrent scripts (`Prog Ψ Θ s₁ s₂ A`), self-looping local stateful services (`LoopServer s sig` : $s \to s$ mounted lexically via `withLocalServer`), externalized POSIX Socket Activation (`alwaysOn` / `lazy:<ms>`), and `ppoll` worker racing with process-group `-SIGKILL` preemption (`posixPollAny`, `posixAbortMany`) proven orphan-free in `Ownership.PosixLaws`.

On top of these four pillars, a first-generation prototype orchestrator (`LojitaOrch/*`) and development sequent kernel (`LojitaKernel/*`) were built and used to solve real multi-node formal verification and systems programming tasks (including 8-node cleanroom compilation of 21 pure Lean 4 modules / 6,489 lines with 0% bash/shell).

### 1.2 The Five Architectural Gaps Blocking a Complete, Composable Lojita System

While `LojitaOrch` proved end-to-end viability, it is a **monolithic, hardcoded prototype** that falls short of a true composable, scope-safe, self-bootstrapping Lojita System in five fundamental ways:

#### Gap 1: Flat, Unscoped IO & Tool Surface (Conflating Meta-Layer Execution with Object-Layer Data)
`LojitaOrch/PsiMcpMain.lean` (1,275 lines) exposes a flat 14-tool surface (`psi_wake`, `psi_race`, `psi_ownership_run`, `psi_build_exe`, `psi_run_exe`, `psi_write_src`, `psi_verify`, etc.) identically to every node:
- **Privilege escalation across fractal levels**: Pure leaf solver nodes receive fractal orchestration tools (`psi_wake`, `psi_race`) that belong exclusively to meta-orchestrator roles.
- **Meta/Object confusion and sandbox escape**: `psi_ownership_run` and `psi_build_exe` allow any node to compile an arbitrary `PosixMachine CoreCaps S UInt32` and execute it immediately in `Lojita.Runtime.WorldRunner`. Because `LojitaCtx.Posix.PolyOp` is openly importable and accepts raw paths (`openFile none "../../spec/Goal.lean"` or `spawnChild "/usr/bin/..."`), an unverified node script can mutate files outside its `Ownership` slice (such as tampering with its own parent-assigned `spec/`) or execute unverified object-layer deliverables on the live host before proving their frame specifications.
- **Unnecessary execution surface on closed-world nodes**: Nodes operating purely inside the closed formal world of Lean 4 only edit `src/*.lean` and query `lojita-kerneld`; they require **zero** `buildExe` or `WorldRunner` binary execution capabilities.

#### Gap 2: Hardcoded Refutation Semantics (`mkRefuteGateSrc` String-Splicing)
In `LojitaOrch/PosixFunctor.lean` (`lines 378–388`), refutation checking concatenates raw ASCII strings into a 4-line scratch module (`"def _gate : (" ++ specType ++ ") → False := " ++ witnessDecl`) and ships it to `lojita-kerneld`.
- This string-splicing breaks on universe polymorphism, implicit binders, dependent indices, and local context imports.
- More fundamentally, different mathematical systems have distinct notions of statement syntax, proof construction, and refutation (e.g., LCCC computable subcategories using Rice's theorem/continuity vs. linear polycategories using port-multiplicity invariants vs. equational algebras like Group Theory using finite non-abelian countermodels like $S_3$). Hardcoding refutation rules or baking `ComputableRefute` instructions into a single global `SYSTEM_PROMPT.md` violates modularity.

#### Gap 3: Three-Way Manual Drift Across Tool Code, Formal Models, and Prompts
Adding or modifying a tool currently requires hand-editing JSON parsing branches in `PsiMcpMain.lean`, formal invariants in `Spec.lean`, and natural-language instructions in `SKILL.md` / `SYSTEM_PROMPT.md`. Configuration inevitably grows complex enough to require full abstraction; inventing an ad-hoc YAML/DSL parser or a custom mini-typechecker is an anti-pattern when Lean 4 itself is already a dependent programming language.

#### Gap 4: Missing Downstream `Lean.*` Reflection Assembler Guarded by the Minimal Kernel
To use Lean 4 code directly as the declarative system configuration language (`SystemProfile.lean`) without hand-rolling a fragile mini-compiler, the assembly stage must use genuine `Lean.*` compiler reflection (`Lean.Environment`, `Lean.Meta`, `getStructureInfo`, `Meta.isDefEq`, `Lean.findDocString?`, `PrettyPrinter`). However:
- If `Lean.*` were imported by core libraries, components, or assembled runtime binaries, compilation latency would degrade across the entire import DAG, `AxiomGuard` purity would be violated by `Lean.Meta`'s internal `partial`/`EIO` footprint, and runtime static ELFs would balloon from `~7 MB` to `>120 MB`.
- Therefore, **`Lean.*` must act strictly as an isolated downstream "high-IQ assembly worker" (`LojitaAssembler`)**: components and profiles never `import Lean`, and every specialized system module synthesized by `LojitaAssembler` must pass back through the frozen minimal `lojita-kerneld` gate (`SyntaxTriage` + `Kernel.addDecl` + `AxiomGuard` + `buildExe`) to mint slim, `Lean.*`-free static ELFs (`ExeSeal`).

#### Gap 5: Missing NixOS-Style Content-Addressed System Closures & Runtime Self-Bootstrapping
`Lojita.Store.TreeCAS` already implements `LJT1` content-addressed Merkle trees (`blob`, `tree`, `symlink`), yet `LojitaOrch` only stores isolated ELF blobs and hardcodes binary paths (`.lojita/lojita-mcp-psi`) inside `CodexAdapterMain.lean`.
- Assembling the same `SystemProfile` twice must never re-run `Lean.*` reflection or C compilation; like NixOS (`/nix/store/<hash>-system`), an input-addressed derivation key `drvKey` computed over component `ModSeal`/`ExeSeal` hashes must resolve in `O(1)` (`~0 ms`, `0 MB` `Lean.*` RAM) to an immutable `SystemClosure` `TreeHash` in `.lojita/cas`.
- Furthermore, authorized meta-layer nodes must be able to **self-bootstrap new subsystems mid-run**: delegating the formalization of a new `ColoredPolycategory` mathematical system or verified domain tool to Child A, sealing it via `lojita-kerneld`, invoking `LojitaAssembler` to derive an extended `SystemClosure'` in `.lojita/cas`, and mounting `SystemClosure'` onto Child B and C—all with **zero hot-swapping** of `lojita-kerneld`.

### 1.3 Clean-Slate Engineering Mandate

1. **Workspace Root**: `/root/Documents/Codex/handoffs/CodeTransport-730010e3/lojita-slim-exp`.
2. **Preserve `LojitaOrch/*` Untouched**: Do not delete, rename, or edit any file in `LojitaOrch/`. Keep it as a working historical baseline and fallback toolset (`.lojita/lojita-agy-mcp`, `.lojita/lojita-prog-runner`).
3. **Two New Top-Level Directories**:
   - `LojitaSys/`: **100% pure closed-world Lean 4** (`0` `import Lean`, `0` `IO.*`, `0` `sorry`, `0` `partial`, `0` `unsafe`, `0` unapproved `extern`). Every `.lean` file in `LojitaSys/` is verified directly by resident `lojita-kerneld` (`checkModule`) and obeys strict physical separation between **Blueprint files (`*Base.lean` / `*Spec.lean`, ~80–180 lines)** and **Witness/Implementation files (`*Proofs.lean` / `*Impl.lean`)**.
   - `LojitaAssembler/`: **Isolated downstream meta-layer builder** (`import Lean`, `import Lojita.Store.TreeCAS`). Never imported by `LojitaSys/*` or any object-layer code. Compiled into `.lojita/lojita-assembler` via a `lojita-kerneld`-verified `Ownership` bootstrap binary (`LojitaSys/Bootstrap/BuildAssemblerMain.lean`) using `PolyOp.acquire (.spawnChild ...)` (0% bash/shell).

---

## 2. Inventory of Frozen Upstream Foundations & Anti-Reinvention Map

Before designing any new module in `LojitaSys/` or `LojitaAssembler/`, the implementation engineer must internalize the exact signatures already frozen in `lojita-slim-exp`. **Reinventing any of these types, state machines, codecs, or categorical structures is strictly prohibited.**

### 2.1 Categorical & Virtual Equipment Foundation (`LojitaCtx.ColoredPolycategory`)

Import via `import LojitaCtx.ColoredPolycategory` (re-exports `Core`, `Functor`, and `Equipment`).

| Module | Canonical Types & Combinators | Exact Signature / Semantics & Reuse Role |
| :--- | :--- | :--- |
| `Core.lean` | `Boundary.{v, t} X` | `(I : Type v) × (I → X)`. Constructors: `Boundary.empty`, `Boundary.unit x`, `Boundary.pair x y`, `Boundary.ofList xs`, `Boundary.omega f`, `Boundary.map g b`. |
| `Core.lean` | `Hyperedge.{v, t₁, t₂} Src Tgt` | `Boundary.{v, t₁} Src × Boundary.{v, t₂} Tgt`. Constructors: `Hyperedge.unary`, `Hyperedge.binary`, `Hyperedge.ofLists`, `Hyperedge.map f g e`. |
| `Core.lean` | `ColorTree.{u, w}` | `.point {α : Type u} (val : α)` \| `.color (O : Type w) (sub : O → ColorTree)`. Helpers: `ColorTree.mono O pt`, `.Obj`, `.subColor`, `.isColor`, `.color_inj`. |
| `Core.lean` | `PolyArrow inC outC`<br>`PolyProfunctor inC outC` | Mutually inductive: `.base edge` \| `.lifted edge prof`; `PolyProfunctor.mk (K : Type w) (het : K → PolyArrow inC outC)`. Helpers: `.edge`, `.isLifted`, `.lifted_inj`, `pushArrow`, `pushProf`. |
| `Core.lean` | `ColoredPolycategory.{u, w} c` | Single canonical polycategory type across Lojita. Constructors: `.point val`, `.color fibers A arrow`; 1-layer helpers: `ColoredPolycategory.mono O pt A arrow`, `ColoredPolycategory.ofType α A arrow`. |
| `Core.lean` | `LiftSpec.{u, w} B`<br>`B.lift spec`<br>`E.baseProjection` | Iterated Displayed Fibration: `spec : LiftSpec B` specifies `subColor`, vertical `objCat`, horizontal lift index `L : B.ArrowIdx → Type w`, and cross-fiber `arrowProf`. `(B.lift spec).arrowEdge ⟨a, l⟩` is **definitionally equal** (`rfl`) to `B.arrowEdge a`. |
| `Core.lean` | `ColorPath c`<br>`E.flattenOnceAt path`<br>`E.flattenAllAt path` | Local Grothendieck total-category construction ($\int_B \mathcal{E}$) at an arbitrary `ColorTree` subtree path, merging vertical fiber arrows (`Sum.inl`) and horizontal cross-fiber arrows (`Sum.inr`) while synchronizing sibling depths via `DelayChain`. |
| `Functor.lean` | `ColorMap c₁ c₂`<br>`PolyArrowMap`<br>`PolyProfunctorMap`<br>`ColorFunctor cm E₁ E₂`<br>`BundledColorFunctor E₁ E₂` | Tight fiber-preserving functors. `PolyArrowMap.edge_eq` extracts boundary conservation `Hyperedge.map f g a₁.edge = a₂.edge`. **Never** invent dummy arrow maps; use `PolyArrowMap.baseOfEq` / `.lifted`. |
| `Equipment.lean` | `Proarrow c₁ c₂` | `PolyProfunctor c₁.subColor c₂.subColor`. Embeddings: `companion cm : Proarrow c₁ c₂` ($f_*$), `conjoint cm : Proarrow c₂ c₁` ($f^*$). |
| `Equipment.lean` | `restrict cm_f cm_g Q`<br>`restrictCartCell` | Cartesian pullback $Q(f, g) : c_A \nrightarrow c_B$ along tight `ColorMap`s and canonical 2-cell $Q(f, g) \Rightarrow Q$. Used for poly-adjunctions and Morita transport. |
| `Equipment.lean` | `vcompProf P₁ P₂`<br>`ProChain c₁ c₂`<br>`evalChain ch` | Quotient-free virtual composition pairing intermediate boundaries via `Composable a₁ a₂` (`a₁.isLifted = a₂.isLifted ∧ a₁.edge.2 = a₂.edge.1`). Zero-`fuel` multi-step cut-elimination. |
| `Equipment.lean` | `VirtualCell cm_f cm_g top Q`<br>`ProEquiv P Q`<br>`FunctorSquareCommutes`<br>`ProarrowSquareCommutes` | Directed multi-ary 2-cell `PolyProfunctorMap cm_f.sub cm_g.sub (evalChain top) Q` (abstract interpretation soundness & countermodel refutation!) and 2D commuting squares. |

### 2.2 Port Isomorphism & Wiring Primitives (`LojitaCtx.Oracle.Base`)

`LojitaCtx/Oracle/Base.lean` already provides zero-Mathlib, `-DgenCtorIdx=false`-safe port wiring helpers:
- `Bij.{u, v} α β` (`refl`, `symm`, `trans`, `injective`, `sumCongr`): lightweight constructive bijection type (avoids pulling `Mathlib` into runtime binaries).
- `parallelBoundary b₁ b₂`: `⟨b₁.1 ⊕ b₂.1, Sum.elim b₁.2 b₂.2⟩` (disjoint juxtaposition of boundaries without `List` encoding).
- `ServicePort` (`ctrl | srv | req | resp`), `ServiceBase`, `NoCtrl`, and `ServiceBase.lift_arrow_noCtrl`.
- In `LojitaCtx/Oracle/Coalg.lean`: `Sig`, `ServerCoalg sig S`, `Server sig` (terminal coalgebra `replyAt : List sig.Op → (q : sig.Op) → sig.Ret q`), `coalgCat`, `serverCat`, `serverCat_terminal`, `multi_process_non_interference`.

### 2.3 Frozen POSIX IO, Buffered Streams, and Resident `lojita-kerneld` Client

| Module | Canonical Primitives | Notes & Invariants |
| :--- | :--- | :--- |
| `LojitaCtx/Posix/Types.lean`<br>`Syscall.lean`<br>`PolyOp.lean` | `Bytes := List UInt8`, `Fd := Nat`, `DirFd := Option Fd` (`none` = `AT_FDCWD`, `some fd` = pinned directory descriptor!), `Ret α` (`.ok v \| .err errno \| .wouldBlock w`), `Cap`, `CoreCaps`, `OpClass`, `PolyOp cls`, `SpawnSpec`, `ChildReap`. | All 7 classes (`acquire`, `release`, `observe`, `mutate`, `getAttr`, `setAttr`, `await`) map cleanly to `SysOp` via `.toSys`. |
| `LojitaCtx/Posix/Program.lean`<br>`LojitaCtx/Oracle/PosixFunctor.lean` | `FreeSys Δ A` (`LawfulMonad`), `FreeSys.call op hCap`, `PosixMachine Δ S A` (`init`, `step : S → FreeSys Δ (Sum S A)`), `PosixMachine.ofFree`, `PosixMachine.loop`, `PosixMachine.bind`, `PosixMachine.map`, `PosixMachine.doneOr`. | For joining two machines with distinct state spaces $S_1 \neq S_2$, combine into `S₁ ⊕ S₂` (`eitherMachine`). Never annotate `PosixMachine CoreCaps _ A` with an underscore `_` in a top-level declaration header; let Lean infer `S` or name the state type abbreviation explicitly. |
| `LojitaCtx/Posix/PolyMeta.lean` | `PolyPrefix.InClasses`, `poly_capsicum_step_frame`, `nonMutatingClasses_preserve_namespace`, `getAttr_preserves_machine`, `controlPlane_slice_independent`. | Directly reuse `nonMutatingClasses_preserve_namespace` to certify read-only perception & audit tools! |
| `LojitaCtx/Io/Buf.lean`<br>`LojitaCtx/Io/FsLib.lean` | `BufReader`, `WriteProgress`, `readExact`, `readAll`, `readLines`, `writeAll`, `FsLib.readFileAll`, `FsLib.writeFileTrunc`, `FsLib.writeFileAtomic`, `FsLib.readDir`. | Handles short reads/writes, `EINTR` retries, and `withFd` descriptor cleanup automatically. |
| `LojitaCtx/Oracle/Spec.lean`<br>`WireFunctor.lean`<br>`PosixFunctor.lean` | `ModRef` (`.inline src \| .casBlob sha256`), `ModSeal` (`snapHash`, `modName`), `ExeSeal` (`binBlobHash`, `entry`), `FastEvalResult` (`engine`, `value`), `KernelOp` (`checkModule`, `buildExe`, `verifyExeSeal`, `evalFast`), `SealLedger`, `recvWireFrameMachine`, `sendWireFrameMachine`, `runOverUnixOracle`. | Connects directly to `.lojita/kerneld.sock` from any `PosixMachine` with `.fdIoCap` and `.netCap`. |

### 2.4 Ownership Calculus & Process/Service Runtime (`Ownership/*`)

- `Ownership/Base.lean`: `QuadColor` (`dat | res | ctrl | sharedSrv`), `OwnBase`, `LinPorts`, `AuthPorts`, `OwnBase.lift_arrow_laws`.
- `Ownership/Spec.lean`:
  - `ValTy` (`unit | bool | uint32 | bytes | closedSeal | exeSeal | prod | sum | opt`, plus `ValTy.res`, `ValTy.credReq`), `encodeVal`, `decodeVal`, and round-trip theorem `decodeVal_encodeVal`.
  - `ResSt` (`.file ty | .dir entries`), `EndFam`, `WireSig` (`req : ValTy`, `rep : ValTy`), `LoopServerCoalg s sig`, `LoopServer s sig`, `ActivationPolicy` (`.alwaysOn | .lazySocket (idleTimeoutMs : Option Nat)`), `lazyEagerBisimCell`.
- `Ownership/Prog.lean`: `SlotSt`, `DirCtx`, `SplitCtx`, `lookupKey`, `freshKey`, `setKey`, `delKey`, `SubSrvCtx`, `Cmd Θ s₁ s₂ A`, `Prog Ψ Θ s₁ s₂ A` (`done`, `step`, `focus`, `par`, `withLocalServer`, `spawnWorker`, `awaitWorker`, `awaitAnyP`, `abortManyP`), `Prog.weaken`, `Prog.bind`.
- `Ownership/PosixFunctor.lean`:
  - Activation config: `parseActivationConfig`, `loadActivationConfigMachine`, `lookupActivationPolicy`.
  - Local `Server` ($s \to s$): `mountLocalServerFree`, `lazyActivateOnIncomingMachine`, `callUnixSharedEndpoint`, `serveOneWithIdleTimeoutMachine`, `waitServerSleepFree`, `unmountLocalServerFree`.
  - Workers & batch preemption: `spawnIslandFree`, `posixPollAny`, `awaitWorkerMachine`, `posixAbortMany` (sends process-group `-SIGKILL` (`9`) and `childReap`s in 1 step, backed by `Ownership.PosixLaws` Gate Theorem 1).

### 2.5 Development Sequent Kernel (`LojitaKernel/*`) & Content-Addressed Store (`Lojita.Store.TreeCAS`)

- `LojitaKernel/Kernel.lean`: `Task.{v}` (`Carrier`, `Adm`, `Spec`), `Sol P`, `Task.bot`, `TaskTree.{v}`, `Frontier.{v}`, `Val Γ`, `SeqPro.{v}`, `seqPro`, `realizes_vcomp`, `soundness`, `solvePro`, `refutePro`, `transportPro`, `Coupled`, `coupledPro`, `liftTask`.
- `LojitaKernel/ComputableRefute.lean`: `ComputableFun α β`, `DiscreteOut β`, `IsComputableFunctor F`, `RefuteComputable`, `refute_halting`, `refute_rice`, `refute_all_false`.
- `Lojita/Store/TreeCAS.lean` (available inside meta-layer `LojitaAssembler`):
  - `LJT1` binary format in `.lojita/cas/{blob,symlink,tree}/<64-hex-sha256>`.
  - `captureDir (store source : FilePath) : IO TreeHash` — atomically captures an entire staged directory tree into content-addressed blobs/trees and fsyncs the store.
  - `verifyTree (store : FilePath) (root : TreeHash) : IO Unit` — cryptographically verifies the entire Merkle DAG against corruption or cycles.
  - `materialize (store : FilePath) (root : TreeHash) (dest : FilePath) : IO Unit` — atomically stages and publishes an immutable `TreeHash` snapshot to `dest` via `Native.newStage` + `Native.publish`.

---

## 3. Categorical Theory of Mathematical Systems, Proof as Point-Finding, and Countermodel Refutation

A central requirement of the composable Lojita System is that **mathematical worlds and their proof/refutation disciplines are pluggable components**, rather than hardcoded into the orchestrator. To avoid ad-hoc predicate hacks, we ground every mathematical system (and every computational system) in a single categorical principle:

> **A mathematical system (or computer system) IS a `ColoredPolycategory` equipped with an explicit wiring discipline. Writing down a proposition is selecting a syntactic boundary point; proving that proposition is finding a witness point in the generated derivation fiber over that boundary; refuting that proposition is proving in the meta-theory that the witness fiber over that boundary is empty (`Points q → False`), canonically via a structure-preserving countermodel functor or `VirtualCell`.**

### 3.1 The Crucial Distinction: Syntactic Points ("Writing a Statement") vs. Witness Points ("Proving a Statement")

The most common pitfall when encoding logic inside dependent type theory is conflating **the existence of a syntactic representation of a proposition** with **the existence of a proof of that proposition**.

In every non-trivial formal system $\mathcal{M}$:
1. **Syntactic Point Space $\mathrm{Stmt}(\mathcal{M})$ ("Can Write Down the Statement")**:
   - An element $q \in \mathrm{Stmt}(\mathcal{M})$ specifies a well-formed question or boundary (for instance, an object in a proposition block, or a source-target port boundary `b : Hyperedge O O`).
   - False statements (`0 = 1`, `P ∧ ¬P`), independent statements (`x * y = y * x` in Group Theory, `P ∨ ¬P` in Intuitionistic Logic), conservation-violating transitions (`([.ctrl], [])` in `ServiceBase`), and uncomputable program specifications (`HaltingSpec`) **all exist unconditionally as points in $\mathrm{Stmt}(\mathcal{M})$**.
2. **Witness / Proof Fiber $\mathrm{Points}_{\mathcal{M}}(q)$ ("Can Prove the Statement = Finding a Point")**:
   - Once a syntactic point $q \in \mathrm{Stmt}(\mathcal{M})$ is fixed, the generator multi-arrows and legal wiring combinators of $\mathcal{M}$ induce a fiber type $\mathrm{Points}_{\mathcal{M}}(q)$ of all valid derivations/constructions whose boundary equals $q$.
   - **"Proof is finding a point"** means constructing an inhabitant $w : \mathrm{Points}_{\mathcal{M}}(q)$ in the vertical fiber **above** $q$ — *never* merely exhibiting $q \in \mathrm{Stmt}(\mathcal{M})$!
   - **Cardinality / Inclusion Law**: The set of inhabited fibers $\{ q \in \mathrm{Stmt}(\mathcal{M}) \mid \mathrm{Nonempty}(\mathrm{Points}_{\mathcal{M}}(q)) \}$ is strictly smaller than $\mathrm{Stmt}(\mathcal{M})$. There are always strictly more propositions one can *write down* than propositions one can *prove*.

`ColoredPolycategory.lift` (`Core.lean`) makes this geometry explicit as a 2-layer Displayed Fibration:

```text
  Vertical Fibers:  Points_M(2+2=4) = { π₀, ... }   Points_M(0=1) = ∅    Points_M(xy=yx) = ∅
                           │                              │                     │
                           ▼                              ▼                     ▼
  Base Floor B:       • (2 + 2 = 4)                  • (0 = 1)             • (x * y = y * x)
                    [All well-formed syntactic statements q : B.Obj live on the base floor]
```

- Every well-formed conjecture $q$ is a genuine point on the horizontal floor $B.\mathrm{Obj}$.
- Proving $q$ means constructing a point inside the vertical sub-fiber `(sub q).Obj` above $q$.
- An unprovable statement is a point on the floor whose vertical sub-fiber `(sub q).Obj` is `PEmpty`.

### 3.2 Unifying Encodings via $\mathbb{N}$-Color Grading, `flattenOnceAt`, and Internal Hom

In practice, mathematicians present formal systems in two seemingly different styles:
- **Style A**: *"Objects are mathematical objects (numbers, spaces, resources); multi-arrow boundaries are propositions (relations, reachability); inference rules are multi-arrow wiring laws (identity, composition, parallel framing)."*
- **Style B**: *"Objects are propositions/formulas; multi-arrows are inference rules (axioms `0 → 1`, deduction rules `n → m`); proofs are composed derivation trees."*

Within `LojitaCtx.ColoredPolycategory`, **Style A and Style B are not competing frameworks — they are simply adjacent color blocks (`k = 0` vs. `k = 1`) of an $\mathbb{N}$-graded `ColorTree` (`.color Nat C`), and collapse onto one another whenever the system admits Internal Homs!**

We verify this across three concrete mathematical systems:

#### Concrete System 1: Thin Relational / Reachability Systems (Level-`0` Encoding — Style A)
Consider the divisibility system $(\mathbb{N}, \mid)$ (or resource state reachability `ServiceBase`):
- **Objects (`0`-cells)**: `Nat` (mathematical objects: `2`, `5`, `6`, `12`, ...).
- **Syntactic Statements**: Unary hyperedge boundaries `([a], [b]) : Hyperedge Nat Nat`, read as the proposition *"$a$ divides $b$"*. Both `([2], [12])` and the false proposition `([5], [12])` exist as valid terms of type `Hyperedge Nat Nat`.
- **Generator Multi-Arrows**: Elementary multiplication steps `scale(a, k) : ([a], [a * k])` for $k \ge 1$.
- **Inference Rules = Polycategorical Wiring Laws**:
  - Reflexivity ($a \mid a$) IS the identity proarrow `companion (ColorMap.id _)`;
  - Transitivity ($a \mid b \land b \mid c \implies a \mid c$) IS virtual composition `vcompProf` (`evalChain`).
- **Proof Point**: Proving $2 \mid 12$ is finding a point `(ch, k)` in the wiring closure of `scale` whose evaluated boundary is `([2], [12])`. Because no higher-dimensional equational axioms between proofs are needed, **staying inside a single `0`-block suffices**.

#### Concrete System 2: Equational Group Theory $\mathcal{M}_{\text{Group}}$ & First-Order Logic ($\mathbb{N}$-Colored Tower — Bridging Style A & Style B)
Why cannot Group Theory stop at a free `0`-block of group elements? Because in the free term polycategory $B_{\text{GrpTerm}}$ over single sort `*` with generators `e : () → (*)`, `inv : (*) → (*)`, `mul : (*, *) → (*)`, the composite 1-cells `mul(x, e)` and `x` are **distinct syntactic trees**. Free 1-cell wiring alone does not equate them; we need **2-cell generators** (equational axioms and congruence rules).

`ColoredPolycategory` intentionally leaves 2-cells **semantically uncommitted**—a 2-cell is pure syntax represented as an ordinary multi-arrow inside Color Block `1` of a graded color tree `.color (Fin 2) C` (or `.color Nat C` for $\omega$-dimensional homotopy/rewriting towers):
- **Color Block `0` ($\mathcal{C}_0$: Terms / 1-Cells)**:
  - `Obj₀ := PUnit` (group carrier `*`);
  - `Gen₀ := { e : 0 → 1, inv : 1 → 1, mul : 2 → 1 }`.
  - Its wiring closure generates $n$-variable group terms `GrpTerm n` (the 1-cells).
- **Color Block `1` ($\mathcal{C}_1$: Equations & Proofs / 2-Cells — Style B!)**:
  - `Obj₁` (syntactic propositions): formal equations `GrpEq := Σ n : Nat, GrpTerm n × GrpTerm n` (written `t₁ ≡ₙ t₂`). Note that `(x * y)⁻¹ ≡₂ y⁻¹ * x⁻¹`, **`x * y ≡₂ y * x`**, and **`e ≡₁ x`** are all valid objects in `Obj₁`!
  - `Gen₁` (2-cell syntax = axioms & inference rules):
    - Group axioms (`0 → 1` multi-arrows): `mul_assoc`, `one_mul`, `mul_one`, `inv_mul`, `mul_inv` (e.g. `() → (mul x e ≡₁ x)`);
    - Equivalence & congruence rules:
      - `eq_refl (t) : () → (t ≡ₙ t)` (`0 → 1`)
      - `eq_symm : (t₁ ≡ₙ t₂) → (t₂ ≡ₙ t₁)` (`1 → 1`)
      - `eq_trans : (t₁ ≡ₙ t₂, t₂ ≡ₙ t₃) → (t₁ ≡ₙ t₃)` (`2 → 1`)
      - `congr_mul : (a₁ ≡ₙ a₂, b₁ ≡ₙ b₂) → (mul a₁ b₁ ≡ₙ mul a₂ b₂)` (`2 → 1`)
      - `subst_eq` (variable substitution).
  -*(Alternative globular presentation inside $\mathcal{C}_1$)*: Take `Obj₁ := Σ n, GrpTerm n` (objects of block 1 are literally 1-cells!) and `Gen₁` as oriented rewrite steps `([t₁], [t₂])`; then `eq_refl` and `eq_trans` come for free from $\mathcal{C}_1$'s wiring closure, and syntactic propositions are boundaries `([t₁], [t₂]) : Hyperedge Obj₁ Obj₁`!
- **Cross-Dimensional Rules via `flattenOnceAt`**:
  In First-Order Logic or Dependent Type Theory, rules like **$\forall$-Elimination** take **mixed-dimension inputs**: a `0`-block individual term point `() → ⟨0, τ⟩` AND a `1`-block universal proof `() → ⟨1, ∀x:τ, φ(x)⟩`, producing `⟨1, φ(t)⟩`. Calling `E.flattenOnceAt .here` (`Core.lean:272`) constructs $\bigsqcup_{k} \mathcal{C}_k$ whose objects are dependent pairs `⟨k, x⟩`, allowing cross-color multi-arrows `([⟨0, τ⟩, ⟨1, ∀x:τ, φ(x)⟩], [⟨1, φ(t)⟩])` with zero `cast` pollution!

#### Concrete System 3: Propositional / Linear Sequent Systems & Internal Hom Flattening
What happens when a system possesses an **Internal Hom** (implication `A ⇒ B` in Intuitionistic Logic $\mathcal{M}_{\text{IPC}}$, linear implication `A ⊸ B` in Multiplicative Linear Logic $\mathcal{M}_{\text{MILL}}$, or function types `X → Y` and identity types `Id_X(a, b)` in Lean 4's LCCC)?
1. **Horizontal Internalization (Currying)**:
   By the poly-adjunction `Points(([A₁, ..., Aₙ], [B])) ≃ Points((∅, [A₁ ⊸ ... ⊸ B]))`, finding a multi-arrow derivation across an `n → 1` boundary reduces to finding a **global point** `() → (P)` of a single internalized object $P$.
2. **Vertical Internalization (Colimit / Universe Collapse)**:
   In a closed category with universes (such as MLTT / Lean 4), the 1-cell space between `0`-objects $X, Y$ is internalized as a `0`-object $X \to Y$, and the 2-cell equality space between $f, g$ is internalized as an object `f = g`, collapsing the entire $\mathbb{N}$-graded tower along internal-hom inclusions into a single layer where every construction and every theorem proof is uniformly a global point `() → (Q)`.
3. **Design Rule — Never Presuppose Internal Hom**:
   Many crucial systems in Lojita **lack** internal homs (equational algebras lack `⇒`; linear resource bases `ServiceBase` and `OwnBase` intentionally lack `⊸` so `.ctrl` cannot be curried into `.dat`!). Therefore, our foundational `MathSystem` representation defines syntactic goals as general **boundaries** (or base indices of a 2-layer fibered polycategory), automatically subsuming global points `() → (P)` as the `0 → 1` special case.

### 3.3 The General Theory of Refutation: Why `Refute` Must Be Meta-Level Fiber Emptiness (`Points q → False`)

Consider asking an agent to solve a faulty or over-constrained conjecture $q$ in an arbitrary mathematical system $\mathcal{M}$:
- Example A: In Group Theory $\mathcal{M}_{\text{Group}}$, prove `q₁ := (x * y ≡₂ y * x)` (commutativity of all groups).
- Example B: In Multiplicative Linear Implicational Logic $\mathcal{M}_{\text{MILL}}$ (which omits contraction `A → (A, A)`), prove `q₂ := ((p ⊸ p ⊸ r) ⊸ (p ⊸ r))`.
- Example C: In `ServiceBase`, synthesize a valid transition chain with boundary `q₃ := ([.ctrl], [])`.

**Crucial Observation**: None of `q₁`, `q₂`, `q₃` can be refuted by "proving $\neg q$ inside the object system $\mathcal{M}$"!
- $\mathcal{M}_{\text{Group}}$ and `ServiceBase` do not even have a negation connective $\neg$; even in First-Order Group Theory, $\neg(\forall x y, x y = y x)$ is **also unprovable** because abelian groups (such as the trivial group $\{e\}$) exist! `q₁` is **independent** of the group axioms.
- In $\mathcal{M}_{\text{MILL}}$, `q₂` is a classical tautology; `(q₂) → (⊥)` is unprovable in linear logic as well!

If Lojita defined refutation narrowly as "finding an internal derivation `q ⊢_M ⊥_M`", then on every independent, contingent, or conservation-violating goal, **both the `solve` worker and the `refute` worker would have empty target spaces and spin forever!**

Instead, in Lojita's meta-theory (Lean 4's kernel), the exact complementary obligation to finding a point `w : Points_M(q)` is **proving that `Points_M(q)` has no points**:

$$\mathrm{Refute}_{\mathcal{M}}(q) \;:=\; \big(\mathrm{Points}_{\mathcal{M}}(q) \longrightarrow \mathrm{False}\big)$$

Look at the four mathematical consequences of this definition:

1. **Zero-Axiom Soundness (`cut`)**: A task $q$ can never simultaneously admit a proof `w : Points_M(q)` and a refutation `r : Points_M(q) → False`, because function application `r w : False` derives `False` in 1 kernel step (`LojitaKernel.Kernel.soundness`).
2. **Countermodel Refutation via `ColorFunctor` & `VirtualCell` (Covers All Independent & Unreachable Statements!)**:
   To prove `Points_M(q) → False` for an independent statement, the refutation worker constructs a **semantic model** (a `ColorMap` / `ColorFunctor` / `LiftSpec` from $\mathcal{M}$ into a concrete domain $\mathcal{D}$ inside Lean 4, such as `BoolTree`, `Int`, or a finite algebra) together with a `VirtualCell` proving every generator and wiring step of $\mathcal{M}$ preserves a model invariant $I_{\mathcal{D}}$, while $q$ maps outside $I_{\mathcal{D}}$:
   - *Group Theory `x * y ≡₂ y * x`*: Interpret `GrpTerm` in the 6-element symmetric group $S_3$ (`Fin 3` permutations). Every group axiom and congruence rule maps to true equality on $S_3$ (inducing a `VirtualCell` to `BoolTree` restricted to `true`), whereas swap $(0\ 1)$ and $(1\ 2)$ evaluate to distinct permutations (`false`), yielding `Points_Group(xy ≡₂ yx) → False`!
   - *Linear Logic `q₂`*: Project formulas along a `ColorMap` counting net polarity occurrences of atom `p` (`Int`). Every linear rule in $\mathcal{M}_{\text{MILL}}$ conserves `p`-count (`0`), whereas `q₂` has net `p`-count `+1 ≠ 0`, yielding `Points_MILL(q₂) → False`!
   - *Resource Systems `ServiceBase` / `OwnBase`*: Project ports via `projCtrl : ServiceTree → BoolTree` (`Oracle/Base.lean:560`), yielding `cannot_drop_ctrl` (`→ False`).
3. **Internal Contradiction (`q ⊢_M ⊥_M`) as a Derived Convenience Lemma**:
   Whenever $\mathcal{M}$ has an internal absurdity object $\bot_{\mathcal{M}}$ and the system author proves consistency once (`consistent : Points_M(∅, [⊥_M]) → False`), any internal refutation derivation `d : Points_M([q], [⊥_M])` composes with `w : Points_M(∅, [q])` via `vcompProf` (`evalChain`) to produce a point of `Points_M(∅, [⊥_M])`, immediately discharging `Points_M(∅, [q]) → False`!
4. **Shallow Subcategories of Lean 4 (`ComputableSys`, `ConstructiveSys`, `PosixOwnershipSys`) Unify Seamlessly**:
   When a mathematical system is a subcategory of Lean 4's ambient LCCC defined by an admissibility predicate `Adm` on Lean carriers/functors (e.g., `IsComputableFunctor F` in `LojitaKernel/ComputableRefute.lean`), a syntactic statement is `P : Task` and its witness fiber is `Points(P) := Sol P = { x : P.Carrier // P.Adm x ∧ P.Spec x }`. Proving is inhabiting `Sol P`; refuting is proving `Sol P → False` (via Rice's theorem, finite-prefix continuity modulus, or a concrete input counterexample evaluated via `evalFast`).

### 3.4 Exact Lean 4 Blueprint for Pluggable Mathematical Systems (`LojitaSys/MathSystem/*`)

Every mathematical system in `LojitaSys` lowers into a **single canonical 2-layer `ColoredPolycategory` interface** (`MathSysCore`), with lossless constructors for both **deeply-embedded syntactic polycategories** and **shallowly-embedded Lean 4 subcategories**:

```lean
import LojitaCtx.ColoredPolycategory
import LojitaCtx.Oracle.Base
import LojitaKernel.Kernel

namespace LojitaSys.MathSystem.Base
open LojitaCtx.ColoredPolycategory LojitaCtx.Oracle LojitaKernel.Kernel

/-- Canonical presentation of ANY mathematical or computational system as a 2-layer fibration:
    - `Stmt`: Syntactic points ("propositions/boundaries that can be written down");
    - `Points s`: Witness fiber above `s` ("proofs/constructions that inhabit `s`"). -/
structure MathSystem.{u, v} : Type (max (u + 1) (v + 1)) where
  Stmt   : Type u
  Points : Stmt → Type v

/-- Every `MathSystem` induces a canonical 2-layer `ColorTree` (floor = `Stmt`, fibers = `Points s`)
    and embeds directly into `LojitaKernel.Kernel.Task` so `evalChain` cut-elimination applies uniformly! -/
def MathSystem.toTask.{v} (M : MathSystem.{v, v}) (s : M.Stmt) : Task.{v} where
  Carrier := M.Points s
  Adm     := fun _ => True
  Spec    := fun _ => True

abbrev MathSystem.Prove.{u, v} (M : MathSystem.{u, v}) (s : M.Stmt) : Type v :=
  M.Points s

abbrev MathSystem.Refute.{u, v} (M : MathSystem.{u, v}) (s : M.Stmt) : Prop :=
  M.Points s → False

theorem MathSystem.no_contradiction.{u, v} (M : MathSystem.{u, v}) (s : M.Stmt)
    (w : M.Prove s) (r : M.Refute s) : False :=
  r w

/- ### Source 1: Deeply-Embedded General `ColoredPolycategory` Systems (Non-LCCC / Custom Logics / Algebras) -/

/-- Explicit wiring discipline over a generator `ColoredPolycategory E`:
    Selects which `ProChain` steps (e.g. strictly planar, symmetric `PortIso` + `frame`, or Cartesian)
    are legal inference derivations in this mathematical system. -/
structure PolyDeductionSystem.{u, w} where
  tree        : ColorTree.{u, w}
  generators  : ColoredPolycategory.{u, w} tree
  ValidWiring : ProChain.{u, w} tree tree → Prop
  valid_nil   : ValidWiring (.nil tree)
  valid_append : ∀ {c₁ c₂}, ValidWiring c₁ → ValidWiring c₂ → ValidWiring (c₁.append c₂)

/-- Syntactic statements of a `PolyDeductionSystem` are target multi-arrow boundaries `(Γ, Δ)`.
    (Systems with Internal Hom use the global-point specialization `(Boundary.empty, Boundary.unit P)`.) -/
abbrev PolyStmt.{u, w} (D : PolyDeductionSystem.{u, w}) : Type (w + 1) :=
  Hyperedge.{w, w, w} D.tree.Obj D.tree.Obj

/-- Witness points over boundary `b`: valid `ProChain` derivations whose cut-eliminated `evalChain`
    exhibits an arrow with exact boundary `b`. -/
def PolyChainReaches.{u, w} {c : ColorTree.{u, w}}
    (P : Proarrow.{u, w} c c) (b : Hyperedge.{w, w, w} c.Obj c.Obj) : Type w :=
  match P with
  | .mk K het => { k : K // (het k).edge = b }

structure PolyDerivation.{u, w} (D : PolyDeductionSystem.{u, w}) (b : PolyStmt D) :
    Type (max (u + 1) (w + 1)) where
  chain   : ProChain.{u, w} D.tree D.tree
  isValid : D.ValidWiring chain
  hit     : PolyChainReaches (evalChain chain) b

def PolyDeductionSystem.toMathSystem.{u, w} (D : PolyDeductionSystem.{u, w}) :
    MathSystem.{w + 1, max (u + 1) (w + 1)} where
  Stmt   := PolyStmt D
  Points := PolyDerivation D

/-- **Universal Countermodel Refutation Theorem (`VirtualCell` Semantic Elimination)**:
    Given ANY projection `cm : ColorMap D.tree modelTree` and model invariant `safeModel : Proarrow modelTree modelTree`
    such that every `ValidWiring` chain admits a `VirtualCell cm cm ch safeModel`,
    if the projected target boundary `Hyperedge.map cm.mapObj cm.mapObj b` cannot appear in `safeModel`,
    then `D.toMathSystem.Refute b` holds automatically! -/
theorem refute_by_virtual_countermodel.{u, w} {D : PolyDeductionSystem.{u, w}}
    {modelTree : ColorTree.{u, w}}
    (cm : ColorMap D.tree modelTree)
    (safeModel : Proarrow modelTree modelTree)
    (hSound : ∀ {ch}, D.ValidWiring ch → Nonempty (VirtualCell cm cm ch safeModel))
    (b : PolyStmt D)
    (hImpossible : match safeModel with
      | .mk Km hetM => ∀ km : Km, (hetM km).edge ≠ Hyperedge.map cm.mapObj cm.mapObj b) :
    D.toMathSystem.Refute b := by
  intro ⟨ch, hValid, hit⟩
  rcases hSound hValid with ⟨cell⟩
  dsimp only [VirtualCell] at cell
  cases hEv : evalChain ch with
  | mk K het =>
    rw [hEv] at hit cell
    rcases hit with ⟨k, hEdge⟩
    cases safeModel with
    | mk Km hetM =>
      cases cell with
      | mk mapK hetMap =>
        have hMapped := PolyArrowMap.edge_eq (hetMap k)
        have hEq : Hyperedge.map cm.mapObj cm.mapObj b = (hetM (mapK k)).edge := by
          rw [← hEdge]; exact hMapped
        exact hImpossible (mapK k) hEq.symm

/- ### Source 2: Shallowly-Embedded Subcategories of Lean 4 (`Task` / `ComputableRefute` / `Ownership`) -/

def taskMathSystem.{v} : MathSystem.{v + 1, v} where
  Stmt   := Task.{v}
  Points := Sol.{v}

end LojitaSys.MathSystem.Base
```

Notice how `refute_by_virtual_countermodel` turns **countermodel construction into a 1-step reusable theorem** across *every* deeply-embedded polycategorical mathematical system (Group Theory, Linear Logic, Modal Systems, Resource Nets), while `taskMathSystem` preserves zero-overhead direct coding for Lean 4 constructive, computable, and POSIX `Ownership` tasks!

---

## 4. Relativistic IO & Tool Scoping: Separating Meta-Layer Execution from Object-Layer Deliverables

### 4.1 The Relativistic Split in a Fractal Node Tree

Every active problem-solving node $N$ in Lojita occupies a clean relativistic boundary between two strictly disjoint worlds of code and IO:

1. **The Node's Meta-Layer (Executable Tools = $N$'s Own "Hands and Feet")**:
   - Operations that **physically execute via `Lojita.Runtime.WorldRunner`** on the Linux host *during* node $N$'s problem-solving session.
   - Examples: reading `spec/*.lean` and ambient library sources, editing `$LOJITA_NODE_DIR/src/*.lean`, invoking `lojita-kerneld` verification RPCs, running an ad-hoc node-local refactoring script, or (for non-leaf orchestrator nodes) waking/racing child nodes.
2. **The Node's Object-Layer (Deliverables & Object-Level Service Contracts = Passive Formal Data)**:
   - The Lean 4 code written inside `$LOJITA_NODE_DIR/src/*.lean` to satisfy the parent's `$LOJITA_NODE_DIR/spec/*.lean`, together with any formal tool/service interfaces ($\Psi_{\text{obj}}, \Theta_{\text{obj}}$) that the target deliverable is specified to call.
   - **Crucial Invariant**: Because POSIX (`LojitaCtx.Posix.FreeSys` / `PosixMachine`) and `Ownership` (`Prog` / `LoopServer`) are 100% purely constructive inductive/coinductive mathematical objects, **an object-layer program that performs heavy real-world IO (sockets, child processes, filesystem mutations) is still 100% pure passive mathematical data (`ModRef`) during development and verification at node $N$!**
   - Node $N$ validates object-layer code via:
     1. `KernelOp.checkModule` — proving its $w \times i \to w \times o$ behavioral specification and frame theorem over the formal POSIX `Machine` (`LojitaCtx/Posix/Kernel.lean`);
     2. `KernelOp.evalFast` — simulating finite execution traces deterministically in pure memory via `LojitaCtx.Posix.runPrefix` or `Ownership.ModelFunctor` (`0` host syscalls!).
   - **Node $N$ NEVER executes its own unsealed object-layer deliverables in `WorldRunner`.** Only after $N$ delivers a `ModSeal` proving the parent's `spec/*.lean` does the **parent node** (which holds ownership of the enclosing world slice) compile and mount that deliverable as a live executable or service at the parent's meta-layer.

### 4.2 Why Meta-Workbench Scripts and Object Deliverables Require Dual Security Mechanisms

Understanding why we cannot use the exact same protection mechanism for both layers resolves a deep paradox:

| Dimension | Object-Layer Deliverable (`src/*.lean`) | Meta-Layer Workbench Script (`Prog` / `ScopedFs` Tool) |
| :--- | :--- | :--- |
| **Purpose** | Target verified software / `Server` / theorem delivered upward to parent | Node's ad-hoc local helper (batch code refactoring, AST generation, local indexing `Server`), replacing untyped `bash`/`python`/`sed` |
| **When Physically Executed** | **Deferred**: Never executed on live host until sealed with full `spec/*.lean` proof, and only by authorized parent/integration role | **Immediate**: Compiled via `buildExe` and executed via `execve` mid-session *without* proving business-level specs |
| **Why Business Proofs Cannot Gate It** | Business & frame theorems (`w_frame` unchanged) ARE the deliverable | Requiring a business theorem before running a text-editing script triggers **infinite regress** (to edit the proof of the edit script, one would need another edit script...) |
| **Over-Provisioning Risk** | **Safe**: Even if `Δ = CoreCaps` is visible in `src/*.lean`, abusing an unauthorized syscall falsifies the frame theorem in `spec/*.lean`, blocking `ModSeal` | **Catastrophic if Unscoped**: Because no frame theorem is required before immediate execution, raw `CoreCaps` access lets a buggy script `unlink "../../spec/Goal.lean"` or spawn rogue processes! |
| **Mandatory Enforcement** | **$w \times i \to w \times o$ Specification + Frame Theorems** verified by `checkModule` | **Physical Binary Pruning + Import View Hiding + Trusted `DirFd`-Scoped Entry Envelope** (zero OS container needed!) |

### 4.3 Language-Based Capability Security: Three Role Tiers with Zero OS Container Overhead

Because `lojita-kerneld` is the **sole** compiler capable of minting executable seals (`ExeSeal`) in Lojita, and `SyntaxTriage` + `AxiomGuard` block all FFI/metaprogramming escapes (`@[extern]`, `@[implemented_by]`, `@[csimp]`, `#eval`, `unsafe`, `IO.*`), **compiler scope rules act as a zero-overhead user-space capability kernel (Capsicum-in-Lean)**:

#### Tier 1: Pure Closed-World Nodes (`leaf_closed`, `architect_closed`)
- **Target**: Mathematical proof/refutation nodes, algorithm verification nodes, and even nodes writing/proving formal `PosixMachine` or `Ownership.Prog` deliverables in `src/*.lean` that only need formal verification and pure in-memory `runPrefix` simulation (`evalFast`).
- **Physical Binary Pruning**: The assembled MCP binary for `leaf_closed` **does not contain** `buildExe`, `execve`, `workbench_run`, `node_wake`, or `node_race`.
- **Complete Minimal Atomic Toolset (8 tools)**:
  1. **Read-Only Perception (3 tools, `OpClass ⊆ [.acquire(O_RDONLY), .getAttr, .observe, .release]`)**:
     - `read_file`: Read `$LOJITA_NODE_DIR/{spec,src}` and read-only `$LOJITA_WORKSPACE` ambient libraries (`LojitaCtx/`, `Ownership/`, `LojitaKernel/`, `LojitaSys/`, `.lake/packages/mathlib/`).
     - `list_dir`: List directory entries within the same read-only scope.
     - `search_text`: Pure frozen-IO substring search (replaces banned `#check` / `#print` / `rg`).
  2. **Pinned Source Editing (2–3 tools, strictly locked to `$LOJITA_NODE_DIR/src/`)**:
     - `write_src`: Atomic create/overwrite strictly under `$LOJITA_NODE_DIR/src/<rel_path>`.
     - `edit_src`: Exact target-replacement edit strictly under `$LOJITA_NODE_DIR/src/<rel_path>`.
     - `delete_src`: Unlink file strictly under `$LOJITA_NODE_DIR/src/<rel_path>`.
  3. **Formal Kernel Referee (3 tools, pure `AF_UNIX` RPC to `lojita-kerneld`, 0 `WorldRunner`)**:
     - `verify_mod`: Runs `KernelOp.checkModule` (+ world-specific typed `Prove` target gate when checking final goal).
     - `verify_refute`: Runs `KernelOp.checkModule` + world-specific typed `Refute` (`Points q → False`) gate synthesized by `LojitaAssembler`.
     - `eval_closed`: Runs `KernelOp.evalFast` (64 MiB stack + heartbeat guard) as a pure closed-world debugger (replaces banned `#eval` and runs formal `runPrefix` state-machine test vectors in memory!).
- *(For `architect_closed`: adds declarative `node_wake` / `node_race` / `ledger_show` so an intermediate formal architect can decompose theorems across child nodes while still holding zero arbitrary host `execve` capability.)*

#### Tier 2: Scoped Workbench Nodes (`leaf_workbench`)
When an engineering node genuinely needs to write custom Lean 4 scripts or mount a temporary local `LoopServer` (e.g., code generation, bulk AST transformations, differential testing against a pre-staged reference binary inside its own `.node/scratch/`), it mounts the **`ScopedWorkbench`** tool package under two simultaneous compiler-enforced locks:

1. **Lock A — Workbench Import View Pruning (`WorkbenchTriage`)**:
   Before `workbench_run` forwards a workbench script `.lean` source to `lojita-kerneld`, its pure frozen-IO header scanner rejects any direct or transitive import of raw ambient syscall modules:
   - **Forbidden in Workbench Scripts**: `LojitaCtx.Posix.*` (except pure byte/error types `LojitaCtx.Posix.Types` if re-exported), `LojitaCtx.Io.*`, `LojitaCtx.Oracle.PosixFunctor`, `Ownership.PosixFunctor`.
   - **Allowed in Workbench Scripts**: `Init.*`, `Std.*`, `Batteries.*`, `Mathlib.<Sub>.*`, `LojitaCtx.ColoredPolycategory.*`, `Ownership.{Base,Spec,Prog}`, and the opaque capability-safe module **`LojitaSys.Scope.ScopedFs`**!
   - Why this is airtight: `DriverNext.verifyContextImports` (`DriverNext.lean:361–370`) enforces `UNDECLARED_IMPORT` at the kernel constant level! Even if `LojitaSys.Scope.ScopedFs` internally imports `LojitaCtx.Posix.PolyOp`, a workbench script that only imports `LojitaSys.Scope.ScopedFs` **cannot reference any constant from `LojitaCtx.Posix.PolyOp`** without explicitly writing `import LojitaCtx.Posix.PolyOp` in its own header—which `WorkbenchTriage` immediately blocks!

2. **Lock B — Pinned-`DirFd` Entry Envelope (`ScopedWorkspace → WorkbenchM UInt32`)**:
   - The user's workbench script **cannot** define `app : PosixMachine CoreCaps S UInt32`. Instead, it defines:
     ```lean
     def tool (ws : ScopedWorkspace) : WorkbenchM S UInt32
     ```
   - `ScopedWorkspace` is a `private mk ::` opaque capability structure constructed **solely** by `LojitaSys.Scope.HostWrapper` (which is likewise blocked from workbench `import`s!). At runtime, `HostWrapper.runScopedWorkbench` opens three pinned Linux directory descriptors (`O_RDONLY | O_DIRECTORY | O_CLOEXEC`):
     - `srcDirFd : Fd` pinned to `$LOJITA_NODE_DIR/src` (read/write file operations allowed);
     - `scratchDirFd : Fd` pinned to `$LOJITA_NODE_DIR/.node/scratch` (read/write + local `LoopServer` / pre-approved sealed test binary execution allowed);
     - `specDirFd : Fd` pinned to `$LOJITA_NODE_DIR/spec` (**read-only** operations only; no write/unlink constructor accepts `ReadOnlyDirCap`!).
   - Every operation in `ScopedFs` takes a validated `ScopedRelPath` (an algebraic list of non-empty path segments guaranteed free of `'/'`, `'\x00'`, `"."`, and `".."`) and traverses segment-by-segment using `PolyOp.acquire (.openFile (some curDirFd) seg { ..., nofollow := true } ...)`!
   - **Result**: A workbench script is mathematically incapable of addressing `../spec/Goal.lean`, `/etc/...`, or sibling node directories, and cannot follow a planted symlink outside its owned directory subtree—**achieving Capsicum-grade sandboxing purely through Lean 4 lexical & type scoping**.

#### Tier 3: Fractal Meta-Orchestrator & Integration Nodes (`root_meta`, `sys_integrator`)
- Holds `FractalOrch` (`node_wake`, `node_race`, `node_audit`, `ledger_show`), optional `SubsystemBootstrap` (`assemble_subsystem` calling `.lojita/lojita-assembler`), and optional `DeliverableGate` (compiling and integration-testing an *already `ModSeal`-verified* child deliverable inside an isolated `.node/testbed/` `ResSt` slot).

### 4.4 Separating Meta-Layer Tools from Object-Layer Imported Tools ($\Psi_{\text{meta}}$ vs. $\Psi_{\text{obj}}$)

A subtle requirement from `@scope&IO` is distinguishing:
- **"Adding a tool to the Meta-Layer"** (giving the AI agent a new MCP tool during development) vs.
- **"Adding a tool/service to the Object-Layer"** (specifying that the *program being developed* in `src/*.lean` interacts with an external tool, database `LoopServer`, or POSIX subsystem).

In `LojitaSys`, these two axes are **completely orthogonal fields** in `RoleSpec`:

1. `metaTools : List ToolPkgRef` — Compiled by `LojitaAssembler` into the role's `mcp.elf` binary and documented in the role's `SKILL.md` (Operational Tools section).
2. `objContext : ObjectWorldSpec` — Specifies:
   - `allowedAmbientRoots` / `extraPreludeDeps : List ModPath` (formal service `WireSig`s, `Ownership` `SpecCtx Ψ_obj` / `SharedCtx Θ_obj` signatures, or mathematical axiom modules that `src/*.lean` may `import`);
   - Object-layer prompt section (`PROMPT.md` §Target Environment & Service Signatures) rendered automatically by `LojitaAssembler` from the docstrings and pretty-printed Lean types of those formal interface modules!

Thus, a `leaf_closed` node can develop and formally verify a client `Prog Ψ_obj Θ_obj` for a high-privilege payment or hardware `LoopServer` (importing its formal `WireSig` and laws in `src/*.lean`) while the node's own meta-layer holds **zero** network or process capabilities!

### 4.5 Formal Polycategorical Blueprint for Scope Isolation (`LojitaSys/Scope/Base.lean`)

Following our 5-step categorical workflow, `LojitaSys/Scope/Base.lean` establishes the 1-layer base blueprint `ScopeBase` and proves three `: False` refutation gates before lifting to POSIX execution:

```lean
import LojitaCtx.ColoredPolycategory
import LojitaCtx.Oracle.Base

namespace LojitaSys.Scope.Base
open LojitaCtx.ColoredPolycategory LojitaCtx.Oracle

/-- Five fundamental capability colors in a single fractal node's execution boundary. -/
inductive ScopeColor where
  | specRo      -- Read-only parent-assigned specification (`spec/*.lean`)
  | objSrc      -- Mutable object-layer source files (`src/*.lean`, passive `ModRef` data)
  | objSealed   -- Kernel-verified object deliverable (`ModSeal`, proven against `specRo`)
  | metaWb      -- Scoped meta-workbench handle (`src/` + `.node/scratch/`, isolated from `specRo`)
  | parentExec  -- Parent-owned `WorldRunner` deployment authority
  deriving Repr, DecidableEq, Inhabited

/-- Legal intra-node and parent-handoff generator hyperedges.
    Notice what is physically absent:
    1. No arrow mutates/consumes `specRo` without returning `specRo` intact, and no workbench arrow produces a modified `specRo`;
    2. No arrow takes `objSrc` (unsealed object code) directly into `parentExec` / `WorldRunner`;
    3. Only `checkAgainstSpec : (specRo, objSrc) → (specRo, objSealed)` mints `objSealed`,
       and only `parentDeploy : (parentExec, objSealed) → (parentExec)` executes an object deliverable! -/
inductive ScopeOp where
  | inspectSpec      -- (specRo)               → (specRo)
  | editObjSrc       -- (objSrc)               → (objSrc)
  | runWorkbench     -- (metaWb, objSrc)       → (metaWb, objSrc)
  | checkAgainstSpec -- (specRo, objSrc)       → (specRo, objSealed)
  | forkSealed       -- (objSealed)            → (objSealed, objSealed)
  | dropSealed       -- (objSealed)            → ()
  | parentDeploy     -- (parentExec, objSealed) → (parentExec)
  deriving Repr, DecidableEq, Inhabited

def ScopeOp.edge : ScopeOp → Hyperedge.{0, 0, 0} ScopeColor ScopeColor
  | .inspectSpec      => (Boundary.unit .specRo,                  Boundary.unit .specRo)
  | .editObjSrc       => (Boundary.unit .objSrc,                  Boundary.unit .objSrc)
  | .runWorkbench     => (Boundary.pair .metaWb .objSrc,          Boundary.pair .metaWb .objSrc)
  | .checkAgainstSpec => (Boundary.pair .specRo .objSrc,          Boundary.pair .specRo .objSealed)
  | .forkSealed       => (Boundary.unit .objSealed,               Boundary.pair .objSealed .objSealed)
  | .dropSealed       => (Boundary.unit .objSealed,               Boundary.empty)
  | .parentDeploy     => (Boundary.pair .parentExec .objSealed,   Boundary.unit .parentExec)

abbrev ScopeTree : ColorTree.{0, 0} := ColorTree.mono ScopeColor _root_.id

def ScopeBase : ColoredPolycategory.{0, 0} ScopeTree :=
  ColoredPolycategory.ofType ScopeColor ScopeOp ScopeOp.edge

end LojitaSys.Scope.Base
```

In `LojitaSys/Scope/Proofs.lean`, projecting `ScopeBase` via `VirtualCell` onto `BoolTree` establishes:
1. **`specRo` Conservation (`cannot_drop_or_forge_spec : ... → False`)**: Every valid chain bijectively preserves `.specRo` ports; no sequence of `editObjSrc` or `runWorkbench` steps can erase or forge `.specRo`.
2. **Unsealed Object Non-Execution (`cannot_mint_sealed_without_spec : ... → False`)**: From inputs containing only `{ .metaWb, .objSrc }` (without `.specRo` verification), `.objSealed` can never be minted.
3. **Child Node Cannot Self-Deploy Object Deliverables (`child_cannot_deploy_without_parentExec : ... → False`)**: Without holding `.parentExec`, no valid chain can consume `.objSealed` into host deployment.

---

## 5. Zero-`Lean.*` Declarative Component & Configuration Calculus (`LojitaSys/Component/*`)

### 5.1 Dependency-Order Inversion Principle

Why did historical configuration systems slowly mutate into buggy ad-hoc programming languages? Because flat JSON/TOML lists cannot express parametric composition, role inheritance, conditional capability policies, or formal invariants. Conversely, if configuration files imported `Lean.*` compiler internals directly, every component change would pull 100+ MB of metaprogramming libraries into the build graph.

We achieve the best of both worlds via **strict dependency-order inversion**:

```text
  [Upstream: Frozen Core]        LojitaCtx.* ──▶ Ownership.* ──▶ LojitaKernel.Kernel
                                                       │
  [Midstream: Pure Schema]                             ▼
  (0 `import Lean`!)               LojitaSys.{MathSystem, Scope, Component}
                                       │               │               │
  [Leaf Catalog: Orthogonal]           ▼               ▼               ▼
  (0 `import Lean`!)             MathSysPkgs      ToolPkgs      RoleTemplates
                                       └───────────────┼───────────────┘
  [Declarative Config]                                 ▼
  (Pure Lean 4 code, 0 `import Lean`!)        MySystemProfile.lean
                                                       │
  ═══════════════════════════ (Read via Lean.Environment / MetaM) ═══════════════════════════
                                                       ▼
  [Downstream Builder ONLY]            LojitaAssembler (imports `Lean.*`)
                                                       │
                                       Emits pure zero-`Lean.*` .lean glue
                                                       ▼
                                       lojita-kerneld (4-op minimal TCB)
                                                       ▼
                                    .lojita/cas/<TreeHash> (~7 MB static ELFs)
```

- **Component authors** write ordinary, idiomatic Lean 4 structures, `PosixMachine` handlers, `ColoredPolycategory` theorems, and `/-- docstrings -/` — **zero `import Lean`, zero `MetaM`, zero JSON Schema boilerplate**.
- **System architects** write `MySystemProfile.lean` as pure total Lean 4 values (using functions, list comprehensions, record updates `{ baseRole with ... }`, and compile-time type safety) — **zero `import Lean`**.
- **Only `LojitaAssembler`** sits downstream of everything, reflects over the compiled `Environment` of `MySystemProfile.lean`, extracts docstrings and field types, checks contracts, and synthesizes pure runtime modules.

### 5.2 Exact Component Contracts (`LojitaSys/Component/Spec.lean`)

```lean
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Posix.PolyMeta
import LojitaCtx.Oracle.Spec
import Ownership.Base
import Ownership.Spec
import LojitaSys.MathSystem.Base
import LojitaSys.Scope.Base

namespace LojitaSys.Component.Spec
open LojitaCtx.Posix LojitaCtx.Oracle Ownership.Spec

/-- Runtime environment context bound once at MCP process startup for a specific node instance. -/
structure NodeRuntimeCtx where
  nodeDir          : Bytes
  workspaceDir     : Bytes
  kernelSock       : Bytes
  casDir           : Bytes
  closureTreeHash  : Bytes
  currentRole      : Bytes
  orchBinPath      : Bytes
  assemblerBinPath : Bytes
  deriving Repr, DecidableEq, Inhabited

/-- Structured MCP tool outcome (`isError = true` surfaces domain error text cleanly to the LLM). -/
structure ToolOutcome where
  isError : Bool
  text    : Bytes
  deriving Repr, DecidableEq, Inhabited

/-- Lexical scope classification of a pluggable `ToolPkg`. -/
inductive ToolScopeKind where
  | metaPerception   -- Read-only inspection (`OpClass ⊆ [.acquire(RO), .getAttr, .observe, .release]`)
  | metaSrcEdit      -- Mutations strictly confined to `$LOJITA_NODE_DIR/src/`
  | metaReferee      -- Pure closed-world `lojita-kerneld` queries (`checkModule`, `evalFast`)
  | metaWorkbench    -- `ScopedWorkspace`-enveloped local script compilation & execution
  | metaDeliverable  -- Sealed child deliverable integration & binary testbed (`parentExec`)
  | metaOrch         -- Fractal child delegation (`wake`, `race`, `audit`, `assemble_subsystem`)
  deriving Repr, DecidableEq, Inhabited

/-- Formal POSIX / Ownership behavioral contract declared by every tool component. -/
structure ToolFormalFootprint where
  opClasses          : List OpClass
  mutatesOutsideSrc  : Bool := false
  spawnsProcesses    : Bool := false
  requiresParentAuth : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- First-class native Lean 4 frozen-IO tool component parameterized by a natural Lean `structure Args`.
    `LojitaAssembler` introspects `Args` via `Lean.Meta.getStructureInfo` + `Lean.findDocString?`
    to synthesize the MCP JSON Schema, total JSON decoder, and `SKILL.md` parameter table! -/
structure NativeToolDef (Args : Type) (S : Type) where
  /-- Unique MCP tool identifier (e.g. `"sys_read_file"`, `"sys_verify_refute"`). -/
  toolName  : String
  scopeKind : ToolScopeKind
  footprint : ToolFormalFootprint
  /-- Pure zero-`fuel` coalgebraic execution machine over `CoreCaps`. -/
  run       : NodeRuntimeCtx → Args → PosixMachine CoreCaps S ToolOutcome

/-- First-class wrapper for an external CLI binary (e.g. `git` read-only inspector or external SAT checker):
    - Binary is pinned by path or `TreeCAS` `ExeSeal` SHA-256;
    - Invoked strictly via `PolyOp.acquire (.spawnChild ...)` (`execve`, zero shell!);
    - Accompanied by a formal behavioral footprint and pure output parser. -/
structure ExternalCliToolDef (Args : Type) where
  toolName     : String
  scopeKind    : ToolScopeKind
  footprint    : ToolFormalFootprint
  pinnedBin    : Bytes              -- Absolute path or `"cas:<64-hex-sha256>"`
  expectedSeal : Option ExeSeal     -- Verified via `lojita-kerneld verifyExeSeal` when `some`
  buildArgv    : NodeRuntimeCtx → Args → Except Bytes (List Bytes × Option Bytes) -- `(argv, stdin?)`
  formatOutput : UInt32 → Bytes → ToolOutcome

end LojitaSys.Component.Spec
```

#### How a Tool Author Writes a Tool Component (Concrete 25-Line Example, Zero `import Lean`)
Observe how concise and natural adding a new tool is when `LojitaAssembler` handles reflection:

```lean
import LojitaCtx.Io.FsLib
import LojitaSys.Component.Spec
import LojitaSys.Scope.ScopedFs

namespace LojitaSys.Catalog.ReadFileTool
open LojitaCtx.Posix LojitaCtx.Io LojitaSys.Component.Spec LojitaSys.Scope.ScopedFs

/-- Arguments for reading a UTF-8 source or specification file inside the allowed node view. -/
structure ReadFileArgs where
  /-- Relative path under the node (`spec/...`, `src/...`) or workspace root (`LojitaCtx/...`). -/
  path      : String
  /-- Optional 1-based inclusive starting line number (`0` means start of file). -/
  startLine : Nat := 1
  /-- Optional 1-based inclusive ending line number (`0` means read up to 800 lines). -/
  endLine   : Nat := 0
  deriving Repr, DecidableEq, Inhabited

/-- Read lines from a file inside `$LOJITA_NODE_DIR` or read-only `$LOJITA_WORKSPACE` ambient libraries.
    Never mutates filesystem state (`nonMutatingClasses_preserve_namespace`). -/
def readFileTool : NativeToolDef ReadFileArgs (ReadAllowedState) where
  toolName  := "lojita_read_file"
  scopeKind := .metaPerception
  footprint := { opClasses := [.acquire, .observe, .getAttr, .release] }
  run       := fun ctx args => readAllowedLinesMachine ctx args.path args.startLine args.endLine

end LojitaSys.Catalog.ReadFileTool
```

`LojitaAssembler` inspects `LojitaSys.Catalog.ReadFileTool.readFileTool`:
1. Reads the declaration docstring on `readFileTool` via `Lean.findDocString?`;
2. Sees `Args = ReadFileArgs`, calls `getStructureInfo`, extracts fields `path : String` (required!), `startLine : Nat` (optional, default `1`), `endLine : Nat` (optional, default `0`), and each field's `/-- ... -/` docstring;
3. Automatically generates the exact MCP `inputSchema` JSON object, the total JSON-to-`ReadFileArgs` decoder, the dispatch branch in `<Role>McpMain.lean`, and the `SKILL.md` Markdown documentation entry!

### 5.3 Declarative Mathematical System Packages & `SystemProfile` (`LojitaSys/Component/Profile.lean`)

To allow `SystemProfile.lean` to assemble heterogeneous lists of tools (whose `Args` and `S` types vary per tool!) without universe blowups or existential type erasure headaches in object code, `Profile.lean` references components by their **canonical Lean declaration names (`DeclRef`)**, which `LojitaAssembler` resolves and typechecks inside `Lean.Environment` via `MetaM`:

```lean
import LojitaCtx.Posix.Types
import Ownership.Base
import Ownership.Spec
import LojitaSys.Component.Spec

namespace LojitaSys.Component.Profile
open LojitaCtx.Posix Ownership.Spec LojitaSys.Component.Spec

/-- Strongly-structured fully qualified Lean declaration reference (`moduleName`, `declName`).
    Verified for existence and exact type signature by `LojitaAssembler` in `MetaM`! -/
structure DeclRef where
  moduleName : String   -- e.g. `"LojitaSys.Catalog.ReadFileTool"`
  declName   : String   -- e.g. `"LojitaSys.Catalog.ReadFileTool.readFileTool"`
  deriving Repr, DecidableEq, Inhabited

/-- Pluggable Mathematical System Package (`MathSysPkg`):
    Connects a categorical `MathSystem` (`Stmt` + `Points`) to compiler verification gates
    and object-layer ambient context imports. -/
structure MathSysPkg where
  /-- Short identifier (e.g. `"constructive"`, `"computable"`, `"equational_group"`, `"linear_poly"`). -/
  sysId              : String
  /-- Reference to a `MathSystem.{u, v}` constant defining `Stmt` and `Points : Stmt → Type v`. -/
  mathSystemDecl     : DeclRef
  /-- Allowed ambient module prefixes for object-layer `src/*.lean` files in this world
      (e.g. `["LojitaCtx.ColoredPolycategory", "LojitaKernel", "Mathlib.Computability"]`). -/
  allowedObjImports  : List String
  /-- Pre-verified world prelude modules automatically passed as `--dep` during `verify_mod` / `verify_refute`
      (e.g. `["LojitaSys/MathSystem/Base.lean", "LojitaKernel/ComputableRefute.lean"]`). -/
  worldPreludeFiles  : List String
  /-- Optional list of key world combinators/theorems whose real Lean type signatures + docstrings
      `LojitaAssembler` pretty-prints directly into the role's `SYSTEM_PROMPT.md`! -/
  highlightedDecls   : List DeclRef := []
  /-- Whether `eval_closed` (`KernelOp.evalFast`) counterexample checks are enabled in this world. -/
  enableEvalFast     : Bool := true
  deriving Repr, DecidableEq, Inhabited

/-- Object-layer environment & formal service context (`Ψ_obj / Θ_obj`) visible inside `src/*.lean`. -/
structure ObjectLayerEnv where
  mathSys            : MathSysPkg
  /-- Extra formal service interface `.lean` files (e.g. `WireSig` / `SpecCtx` blueprints)
      exposed for object-layer `import` without granting meta-layer execution rights. -/
  objServiceSpecs    : List String := []
  /-- Whether final deliverables in `src/` are pure proofs/functors or static ELF `PosixMachine`s. -/
  deliverableHasMain : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- Scope-checked Role Specification within a `SystemProfile`. -/
structure RoleSpec where
  roleId             : String              -- e.g. `"root_meta"`, `"architect_closed"`, `"leaf_closed"`, `"leaf_workbench"`
  allowedScopeKinds  : List ToolScopeKind  -- Hard ceiling checked by `LojitaAssembler` against every tool in `metaTools`!
  metaTools          : List DeclRef        -- Exact list of `NativeToolDef` or `ExternalCliToolDef` declarations
  objectEnv          : ObjectLayerEnv      -- Mathematical system & object-layer import context
  /-- Child role IDs that this role is permitted to spawn via `node_wake` / `node_race` (`[]` for leaf roles!). -/
  allowedChildRoles  : List String := []
  defaultBackend     : String := "codex"
  defaultTimeoutMs   : Nat    := 600000
  deriving Repr, DecidableEq, Inhabited

/-- Local `Ownership` `LoopServer` activation policy entry emitted into the closure's `activation.conf`. -/
structure ServiceActivationEntry where
  serviceId : String
  policy    : ActivationPolicy   -- `.alwaysOn` | `.lazySocket (some 200)` | `.lazySocket none`
  deriving Repr, DecidableEq, Inhabited

/-- Top-level Declarative System Configuration (`SystemProfile` — Lojita's `configuration.nix` in pure Lean 4). -/
structure SystemProfile where
  profileName        : String
  roles              : List RoleSpec
  rootRole           : String
  defaultLeafRole    : String
  serviceActivations : List ServiceActivationEntry := [
    { serviceId := "checkpoint_srv", policy := .lazySocket (some 200) }
  ]
  maxConcurrency     : Nat := 4
  /-- Extra custom architectural notes appended deterministically to the prompt monoid. -/
  customGlobalPrompt : String := ""
  deriving Repr, DecidableEq, Inhabited

end LojitaSys.Component.Profile
```

### 5.4 Compositional Prompt Monoid (Eliminating Prompt-Code Drift Forever)

Prompts are no longer hand-maintained static Markdown files. For each `RoleSpec` $R$ in a `SystemProfile`, `LojitaAssembler` computes $R$'s `SYSTEM_PROMPT.md` and `SKILL.md` as a **deterministic monoid homomorphism** over the assembled components:

$$\mathrm{Prompt}(R) \;=\; \mathcal{P}_{\text{CoreCalculus}} \;\oplus\; \mathcal{P}_{\text{Scope}}(R) \;\oplus\; \mathcal{P}_{\text{MathSys}}(R.\text{objectEnv.mathSys}) \;\oplus\; \bigoplus_{t \in R.\text{metaTools}} \mathcal{P}_{\text{Tool}}(t) \;\oplus\; \mathcal{P}_{\text{Receipt}}(R)$$

Where:
1. $\mathcal{P}_{\text{CoreCalculus}}$: Concise reference to `LojitaCtx.ColoredPolycategory` (`Core` / `Functor` / `Equipment`) and module envelope rules (plus `LojitaCtx.Posix` / `Ownership` cheat sheet **if and only if** `LojitaCtx.Posix` or `Ownership` is in `R.objectEnv.mathSys.allowedObjImports` or `.metaWorkbench ∈ R.allowedScopeKinds`!).
2. $\mathcal{P}_{\text{Scope}}(R)$: Explicit statement of $R$'s role boundaries (e.g., *"You are a pure closed-world solver/refuter node (`leaf_closed`). Write modules strictly under `src/` and verify with `lojita_verify_mod` / `lojita_verify_refute` / `lojita_eval_closed`."*).
3. $\mathcal{P}_{\text{MathSys}}(M)$: Harvested directly via `Lean.findDocString?` on `M.mathSystemDecl` + `PrettyPrinter.ppExpr` of exact Lean type signatures for every declaration in `M.highlightedDecls`! (Thus `ComputableRefute` appears **only** in profiles mounting `ComputableSys`, and custom `PolyDeductionSystem` rules appear automatically with exact machine-checked types in profiles mounting that world!).
4. $\bigoplus \mathcal{P}_{\text{Tool}}(t)$: Harvested directly from each mounted `ToolPkg`'s docstring and reflected `Args` structure fields. Unmounted tools (`wake`, `race`, `workbench_run`) **never appear anywhere in the prompt**.
5. $\mathcal{P}_{\text{Receipt}}(R)$: Standardized structured receipt protocol (`LOJITA_RESULT_BEGIN ... LOJITA_RESULT_END`).

---

## 6. The Downstream `Lean.*` Reflection Assembler (`LojitaAssembler/*`) & Minimal-Kernel Gate

### 6.1 The De Bruijn Architecture: "High-IQ Untrusted Worker, Tiny Trusted Gate"

A core constraint of this design is:

> **`Lean.*` is solely a high-IQ "assembly worker." Its output must still pass the minimal `lojita-kerneld` hard gate, and `Lean.*` must never be transitively imported by runtime or object-layer modules.**

Why is `LojitaAssembler` kept as a **physically separate executable** (`.lojita/lojita-assembler`) outside `lojita-kerneld`?

1. **Zero TCB Bloat in `lojita-kerneld`**: `lojita-kerneld` (`LojitaDaemonNext`) remains 100% frozen at its 4-instruction protocol (`checkModule`, `buildExe`, `verifyExeSeal`, `evalFast`). Not a single line of `lojita-kerneld` is modified.
2. **De Bruijn Re-Verification Guarantee**: `LojitaAssembler` uses full `Lean.Meta` / `Lean.Elab` / `PrettyPrinter` (`>200k` lines of compiler machinery, including `partial` unification and `EIO`). Even if a bug existed in `LojitaAssembler`, **it has zero authority to mint `ModSeal`s or `ExeSeal`s**. Every line of code `LojitaAssembler` synthesizes is pure closed-world Lean 4 submitted over `.lojita/kerneld.sock` to `lojita-kerneld`, where it undergoes full `SyntaxTriage` $\to$ bounded `Kernel.addDecl` $\to$ `AxiomGuard` (`0 sorry`, `0 partial`, `0 unsafe`, `0 IO.*`) $\to$ `CompileGuard` (`canSlimLink = true`).
3. **Zero Steady-State RAM & Slim `~7 MB` Runtime Binaries**:
   - On a `TreeCAS` derivation cache hit, `lojita-assembler` is **not even spawned** (`0 MB` `Lean.*` RAM, `<10 ms` startup).
   - On a cache miss, `lojita-assembler` runs once, writes the sealed `SystemClosure` into `.lojita/cas`, and **exits immediately**, returning 100% of `Lean.*` memory to the OS while leaving behind slim `~7 MB` static ELFs that cold-start in `~5 ms`!

### 6.2 Zero-Bash Bootstrap Compilation of `lojita-assembler`

Why cannot `lojita-assembler` itself be compiled via `lojita-kerneld buildExe`?
Because `Lojita/Kernel/AxiomGuard.lean` (`lines 79–82`) rightly rejects any object-layer module whose transitive constant closure touches `isPartial`, `isUnsafe`, or `[IO, EIO, BaseIO]` — and Lean 4's own `Lean.Meta.MetaM` / `Lean.Parser` internally rely on `EIO` and `partial` unifiers.

Under our strict **Zero-Bash / Zero-Shell** rule, we compile `LojitaAssembler/*` into `.lojita/lojita-assembler` using a **`lojita-kerneld`-verified `Ownership` bootstrap builder static ELF** (`LojitaSys/Bootstrap/BuildAssemblerMain.lean`, run via `ownership_run` / `exe_run`):
- `BuildAssemblerMain.lean` is 100% pure `PosixMachine CoreCaps` (`0` `import Lean`, `0` `IO.*`, verified and sealed by `lojita-kerneld`).
- For each module in topological order (`LojitaSys` `.olean`s + `LojitaAssembler/{EnvLoader,ReflectMeta,CodeSynth,CasDerivation,Main}.lean`), `BuildAssemblerMain` invokes the toolchain binaries directly via `PolyOp.acquire (.spawnChild ...)` + `PolyOp.observe (.childReap ...)` (`execve`, zero shell parsing, bound `fdMap`, clean temp staging):
  1. `<elan_toolchain>/bin/lean -R <workspace> -o <build_dir>/<Mod>.olean -c <build_dir>/<Mod>.c <Mod>.lean` (with `LEAN_PATH` pointing to `<build_dir>:.lake/build/lib/lean:.lake/packages/*/.lake/build/lib/lean`);
  2. `/usr/bin/cc -O2 -I <elan_toolchain>/include -ffp-contract=off -fPIC -c <build_dir>/<Mod>.c -o <build_dir>/<Mod>.o`;
  3. `<elan_toolchain>/bin/leanc -o .lojita/lojita-assembler.tmp <objs...> -L .lake/build/lib -L .lake/build/lib/lean -Wl,--start-group -llojita_Lojita -llojita_LojitaCtx -lposix_host -leval_guard -ltree_cas -Wl,--end-group -lcrypto -rdynamic`, followed by atomic `PolyOp.mutate (.graph (.rename ...))` to `.lojita/lojita-assembler`!

### 6.3 Pipeline Inside `LojitaAssembler` (Exact `Lean.*` Reflection Mechanics)

```mermaid
flowchart LR
  Prof["ProfileModule.lean<br/>(Pure Lean 4, 0 Lean.*)"] --> Load["1. EnvLoader<br/>importModules + elab<br/>evalConst SystemProfile"]
  Load --> Refl["2. ReflectMeta (MetaM)<br/>getStructureInfo + isDefEq<br/>findDocString? + ppExpr<br/>Scope & Footprint Audit"]
  Refl --> Hash["3. CasDerivation<br/>CheckModSeals via kerneld<br/>Compute SHA-256 drvKey"]
  Hash -->|"Cache HIT in .lojita/cas/drv-index"| Out["Return Cached TreeHash<br/>(0 C builds, 0s)"]
  Hash -->|"Cache MISS"| Synth["4. CodeSynth<br/>Emit RoleMcpMain.lean<br/>+ WorldGate.lean<br/>+ SYSTEM_PROMPT.md / SKILL.md"]
  Synth --> Gate["5. lojita-kerneld Gate<br/>checkModule + buildExe<br/>(canSlimLink ~7MB ELFs)"]
  Gate --> Cap["6. TreeCAS.captureDir<br/>Commit LJT1 SystemClosure<br/>Write drvKey -> TreeHash"]
```

#### Stage 1: Loading `SystemProfile.lean` & Extracting the Value (`LojitaAssembler/EnvLoader.lean`)
Because `LojitaAssembler` directly `import LojitaSys.Component.Profile` (compiled into `.olean` during bootstrap), it shares the exact in-memory memory representation of `SystemProfile`!
1. Initialize 64 MiB worker thread stack and memory ceiling (`Lojita.Kernel.initKernelLimits`).
2. Configure `Lean.searchPathRef` with `[buildLibDir, lojitaBuildDir] ++ packageSearchPaths ++ (← Lean.getBuiltinSearchPath toolchainRoot)`.
3. Call `unsafe Lean.enableInitializersExecution` and load the target profile module (either from prebuilt `.olean` via `Lean.importModules` or from source via `Lean.Elab.runFrontend` with `trustLevel := 0`).
4. Extract the `SystemProfile` term in 3 lines via Lean's native typed evaluator inside the offline assembler:
   ```lean
   let prof ← IO.ofExcept <|
     unsafe env.evalConstCheck SystemProfile Options.empty ``LojitaSys.Component.Profile.SystemProfile profileDeclName
   ```
   This handles arbitrary Lean 4 abstraction inside `ProfileModule.lean` — helper functions, list combinators (`List.map`, `List.filter`), record overrides `{ defaultLeaf with ... }`, and modular imports — with **zero** custom parser code!

#### Stage 2: `MetaM` Deep Introspection & Contract Verification (`LojitaAssembler/ReflectMeta.lean`)
Running inside `MetaM` over `env`:

1. **Tool Component Verification & Structure Reflection**:
   For each `DeclRef` in `role.metaTools`:
   - Look up `info ← getConstInfo declName` and harvest top-level documentation `(← Lean.findDocString? env declName).getD ""`.
   - Unify `info.type` using `Meta.isDefEq` against:
     - `mkApp2 (mkConst ``NativeToolDef) ?argsMVar ?stateMVar`, OR
     - `mkApp (mkConst ``ExternalCliToolDef) ?argsMVar`.
   - Evaluate or WHNF-project `toolName : String`, `scopeKind : ToolScopeKind`, and `footprint : ToolFormalFootprint`.
   - **Hard Scope Audit**:
     - Verify `scopeKind ∈ role.allowedScopeKinds`; if violated (e.g., someone accidentally added `node_wake` of kind `.metaOrch` to `leaf_closed`), abort assembly with `SCOPE_ESCALATION_ERROR`.
     - If `scopeKind == .metaPerception`, verify `footprint.opClasses.all (· ∈ [.acquire, .observe, .getAttr, .release, .await])` and `footprint.mutatesOutsideSrc == false ∧ footprint.spawnsProcesses == false`.
   - **Recursive `Args` Structure Introspection**:
     Instantiate `?argsMVar` to concrete `argsTy : Expr`. Resolve `structName` via `argsTy.getAppFn.constName?` and call `some sInfo := Lean.getStructureInfo? env structName`:
     - Iterate over `fi : StructureFieldInfo` in `sInfo.fieldInfo`:
       - Field identifier: `fi.fieldName.toString`.
       - Field docstring: `(← Lean.findDocString? env fi.projFn).getD ""`.
       - Field type: open `(← getConstInfo fi.projFn).type` via `Meta.forallTelescopeReducing` (taking the body after the structure `self` parameter) to obtain the exact `fieldTy : Expr`.
       - Default value detection: check `Lean.getStructureDefaultValue?` / constant `(structName ++ fi.fieldName ++ `_default)` in `env`:
         - If a default exists, the field is **optional** in MCP `inputSchema.required` and falls back to `<StructName>.<fieldName>._default` (or `{}` default projection) when omitted from JSON!
         - If no default exists (and `fieldTy` is not `Option α`), the field is added to `inputSchema.required`.
     - **Supported `ReflectedFieldType` Grammar** (recursively decoded via `Meta.whnf`):
       - Primitives: `String`, `Bytes` (`List UInt8`), `Nat`, `UInt32`, `Int`, `Bool`;
       - Containers: `Option T`, `List T`;
       - Nested records: any nested Lean `structure SubArgs` (recursively reflected into a nested JSON `"type": "object"`!);
       - Finite enums: any C-style `inductive E` whose constructors are all 0-argument (reflected into JSON `"type": "string", "enum": [...]`!).

2. **Mathematical System Verification & Signature Harvesting**:
   For `ms := role.objectEnv.mathSys`:
   - Look up `msInfo ← getConstInfo ms.mathSystemDecl.toName`.
   - Create two fresh universe level metavariables `u ← Meta.mkFreshLevelMVar`, `v ← Meta.mkFreshLevelMVar` and verify `Meta.isDefEq msInfo.type (mkConst ``LojitaSys.MathSystem.Base.MathSystem [u, v])`.
   - Unfold `.Stmt` and `.Points` projections via `Meta.whnf`, pretty-print them via `Meta.ppExpr`, and harvest docstrings + pretty-printed types for all declarations in `ms.highlightedDecls`.

#### Stage 3: Taboo-Safe Pure Code Synthesis (`LojitaAssembler/CodeSynth.lean`)
Every `.lean` module emitted by `CodeSynth` **must** pass `lojita-kerneld`'s `SyntaxTriageNext` and `DriverNext.verifyContextImports` on the first try. To guarantee zero compiler rejections:

1. **Header & Direct-Import Closure Rule (`UNDECLARED_IMPORT` Compliance)**:
   - Every emitted file begins immediately with `import ...` lines (deduplicated, sorted) followed by `namespace Assembled.<Profile>.<Role>Mcp ... end Assembled.<Profile>.<Role>Mcp`.
   - Zero doc comments before `namespace`, zero `/-! ... -/` module docs inside.
   - Any ambient module whose constructors appear in generated terms (`LojitaCtx.Posix.Types`, `LojitaCtx.Posix.Program`, `LojitaCtx.Posix.PolyOp`, `LojitaCtx.Oracle.PosixFunctor`, `LojitaSys.Chassis.JsonRpc`, `LojitaSys.Chassis.McpLoop`) plus every concrete `ToolPkg` module in `role.metaTools` is explicitly imported in the header.
   - **Zero `import Lean` and zero `import Mathlib`** in generated MCP server files — guaranteeing `DriverNext.canSlimLink == true` (`~7 MB` static ELF!).

2. **Balanced Dispatch Without Exceeding `maxMatchArms = 64` or `maxSyntaxExprDepth = 1024`**:
   - Never emit a giant flat `match` over 70+ string literals or deeply right-nested `eitherMachine (.inr (eitherMachine (.inr ...)))` chains of depth > 64.
   - Instead, `CodeSynth` emits per-tool wrapper functions `private def dispatch_<idx> (ctx : NodeRuntimeCtx) (argsJson : JVal) := ...` and joins their state machines via a **balanced binary tree** of `eitherMachine` ($\lceil \log_2 N \rceil \le 6$ levels deep even for 64 tools!), keeping state-type `S` expression depth $O(\log N)$ and compilation time `< 1.5 seconds`!

3. **Eliminating String-Spliced `mkRefuteGateSrc` via Typed `MathSystem` Gate Templates**:
   When a solver or refuter node invokes `lojita_verify_mod` or `lojita_verify_refute` against a goal declaration (e.g. `SpecMod.targetGoal : MyWorld.Stmt`) with candidate declaration `CandMod.myWitness`:
   - `LojitaAssembler` bakes the exact `MathSystem` constant reference `<MathSysConst>` (e.g. `LojitaSys.MathSystem.GroupSys.groupMathSys` or `LojitaSys.MathSystem.Base.taskMathSystem`) and its `worldPreludeFiles` directly into the role's referee configuration.
   - The referee tool constructs a well-typed 6-line closed-world check module importing `<MathSysMod>`, `<SpecMod>`, and `<CandMod>`:
     ```lean
     import <MathSysMod>
     import <SpecMod>
     import <CandMod>
     namespace LojitaGateCheck
     def _gate_check : (<MathSysConst>).Prove (<SpecGoalConst>) := <CandWitnessConst>
     end LojitaGateCheck
     ```
     and for refutation:
     ```lean
     import <MathSysMod>
     import <SpecMod>
     import <CandMod>
     namespace LojitaRefuteCheck
     def _refute_check : (<MathSysConst>).Refute (<SpecGoalConst>) := <CandWitnessConst>
     end LojitaRefuteCheck
     ```
   - `lojita-kerneld` elaborates and kernel-typechecks `_gate_check` / `_refute_check` directly using Lean's full dependent kernel (`Kernel.addDecl`), automatically handling universe polymorphism, implicit arguments, `PolyDeductionSystem` hyperedge boundaries, `VirtualCell` countermodels, and `Task` specifications with **100% soundness and zero raw type-string splicing**!

---

## 7. NixOS-Style Content-Addressed Derivations & `TreeCAS` `SystemClosure`

### 7.1 Architectural Isomorphism Between NixOS and Composable Lojita

| NixOS Concept | Composable Lojita System Equivalent |
| :--- | :--- |
| NixOS Module (`services.foo.enable`, options + implementation) | Pure Lean 4 Component (`ToolPkg`, `MathSysPkg`, `RoleSpec` — `0 import Lean`) |
| `configuration.nix` / `flake.nix` | `SystemProfile.lean` (pure Lean 4 value of type `SystemProfile`) |
| `nix-instantiate` + `nix-build` | `.lojita/lojita-assembler` (`Lean.Meta` reflection + `lojita-kerneld` `checkModule`/`buildExe`) |
| Input-addressed `.drv` store hash | `drvKey` (`64-hex SHA-256` over `ModSeal`s + `ExeSeal`s + assembler hash) |
| `/nix/store/<hash>-nixos-system` immutable closure | `.lojita/cas` `LJT1` `TreeHash` (`SystemClosure` Merkle directory tree) |
| `nix-shell -p newPkg` dynamic sub-environment | Runtime `lojita_assemble_subsystem` minting a child `SystemClosure'` mid-task |

### 7.2 Deterministic Input-Addressed Derivation Key (`drvKey`)

To guarantee **zero redundant assembly** whenever an identical system configuration is requested (across restarts, sibling nodes, or benchmark runs), we compute a canonical 64-hex SHA-256 `drvKey` **before** running code generation or C compilation:

1. **Pure Total SHA-256 in Closed-World Lean 4 (`LojitaSys/Closure/Sha256.lean`)**:
   Implement standard FIPS 180-4 SHA-256 in ~110 lines of total, structural/bounded Lean 4 (`UInt32` words, 64-round schedule, zero `partial`, zero `extern`, verified by `evalFast` / theorem against `"abc"` $\mapsto$ `ba7816bf...`). This lets both `LojitaSys` runtime ELFs and `LojitaAssembler` compute SHA-256 digests in pure Lean without spawning external commands.
2. **Canonical Input Preimage for `drvKey`**:
   First, query `lojita-kerneld` (`checkModule`) for the `ModSeal` (`snapHash`, 64-hex SHA-256 of canonical module snapshot + dependencies!) of `ProfileModule.lean` and all referenced component `.lean` files (a sub-millisecond in-memory cache hit inside `DriverNext.modules` when unchanged!). Then hash the length-prefixed canonical byte stream:
   ```text
   LOJITA_DRV_V1
   || packChunk(assemblerBinSha256)
   || packChunk(profileDeclName)
   || packChunk(profileModSeal.snapHash)
   || sortedByModName([ packChunk(modName) ++ packChunk(modSeal.snapHash) | mod ← transitiveComponentMods ])
   || sortedByToolName([ packChunk(toolName) ++ packChunk(extBinSha256)   | ext ← externalCliTools ])
   ```
   Because `ModSeal.snapHash` in `lojita-kerneld` already transitively commits to every imported source declaration, changing **any** docstring, field type, theorem, or tool implementation deterministically changes `drvKey`, while formatting/comment edits outside normalized ASTs or repeated runs of the exact same profile produce the **identical** `drvKey`!

### 7.3 Exact `LJT1` `SystemClosure` Directory Layout in `.lojita/cas`

When `LojitaAssembler` builds a `SystemClosure`, it stages the following immutable directory structure into a temporary directory, captures it into `.lojita/cas` via `Lojita.Store.TreeCAS.captureDir` (`TreeCAS.lean:106`) producing a 64-hex `closureTreeHash`, and atomically writes `closureTreeHash` to `.lojita/cas/drv-index/<drvKey>`:

```text
<SystemClosure Root>  (LJT1 TreeHash: <64-hex-sha256> in .lojita/cas/tree/)
├── closure.manifest              # Canonical KV + ValTy binary manifest (drvKey, profileName, rootRole, defaultLeafRole)
├── activation.conf               # Ownership ActivationPolicy table (e.g. checkpoint_srv=lazy:200)
├── bin/
│   ├── lojita-sys-orch           # Assembled closure-aware orchestrator static ELF (~7 MB)
│   ├── lojita-sys-orch.seal      # ExeSeal (binBlobHash + entry)
│   ├── adapter-codex             # Closure-aware pure Lean 4 Codex adapter static ELF (~7 MB)
│   ├── adapter-codex.seal        # ExeSeal
│   └── adapter-mock              # Deterministic mock adapter static ELF for fast E2E gate tests
└── roles/
    ├── root_meta/
    │   ├── role.manifest         # Allowed child roles, mathSysId, worldPreludeFiles, timeout/concurrency
    │   ├── mcp-server            # Role-specialized MCP static ELF (~7 MB; contains ONLY root_meta tools)
    │   ├── mcp-server.seal       # ExeSeal
    │   ├── SYSTEM_PROMPT.md      # Deterministically assembled prompt for root_meta
    │   └── SKILL.md              # Exact tool schemas & docstrings for root_meta
    ├── architect_closed/
    │   ├── role.manifest
    │   ├── mcp-server            # Contains perception + src edit + referee + wake/race (NO workbench/exec!)
    │   ├── mcp-server.seal
    │   ├── SYSTEM_PROMPT.md
    │   └── SKILL.md
    ├── leaf_closed/
    │   ├── role.manifest         # allowedChildRoles = []
    │   ├── mcp-server            # 8 atomic closed-world tools ONLY (0 wake/race, 0 buildExe/WorldRunner!)
    │   ├── mcp-server.seal
    │   ├── SYSTEM_PROMPT.md
    │   └── SKILL.md
    └── leaf_workbench/
        ├── role.manifest         # allowedChildRoles = []
        ├── mcp-server            # Closed-world tools + DirFd-pinned ScopedWorkbench runner
        ├── mcp-server.seal
        ├── SYSTEM_PROMPT.md
        └── SKILL.md
```

### 7.4 Zero-Rebuild Cache Hit Path & Daemon-Restart Seal Resilience

1. **Fast Cache Lookup (`< 10 ms`, `0` `Lean.*` Processes)**:
   - Given a `drvKey` (or an explicit `closureTreeHash` passed directly to `lojita-sys-orch`), check `.lojita/cas/drv-index/<drvKey>`.
   - If found, verify Merkle integrity of `closureTreeHash` in `.lojita/cas` and materialize/link `.lojita/active-closures/<closureTreeHash>/` once (read-only `0o555` binaries and prompts; if `.lojita/active-closures/<closureTreeHash>/READY` already exists, even materialization is skipped in `0.1 ms`!).
2. **Handling `lojita-kerneld` In-Memory `SealLedger` Lifetimes**:
   - Note an important engineering detail in `LojitaDaemonNext/ServerDaemonNext.lean` (`line 93`): `lojita-kerneld` holds `SealLedger` (`mintedMods`, `mintedExes`) in an in-memory `Std.Mutex` per daemon boot, while `.o` compilation artifacts persist on disk in `.lake/build/obj-cache/` and blobs persist in `.lojita/cas/blob/`.
   - Therefore, on a `TreeCAS` `SystemClosure` cache hit:
     - Every binary inside `.lojita/active-closures/<closureTreeHash>/` is already cryptographically authenticated by `TreeCAS.verifyTree` (every single byte hashes to the exact SHA-256 recorded in the `LJT1` Merkle root `closureTreeHash`!).
     - If `KernelOp.verifyExeSeal` returns `true`, the seal is also live in the current daemon's RAM ledger. If `lojita-kerneld` was restarted since the closure was built (`verifyExeSeal == false`), `TreeCAS.verifyTree` over `closureTreeHash` + matching `binBlobHash` in `.lojita/cas/blob/<binBlobHash>` provides cryptographic content-addressed authenticity without forcing an expensive rebuild—or, when strict live-ledger registration is requested, `LojitaAssembler` re-registers from `.lake/build/obj-cache/` in `< 1 second`!

---

## 8. Fractal Self-Bootstrapping, Dynamic Subsystem Derivation, and Runtime Orchestration

### 8.1 Closure-Aware Node Lifecycle & Monotonic Ledger (`LojitaSys/Chassis/*`)

Each persistent node directory `$LOJITA_NODE_DIR` conforms to an `Ownership.Spec.ResSt` static directory tree:

```text
$LOJITA_NODE_DIR/
├── spec/                  # Parent-owned read-only task & interface specifications (.lean + prompt)
├── src/                   # Node-owned mutable object-layer source tree (.lean deliverables)
├── nodes/                 # Child persistent nodes partitioned via SplitEntries (for non-leaf roles)
└── .node/                 # Host-managed metadata (hidden from leaf `write_src`)
    ├── ledger             # Monotonic SealLedger (`solved` & `refuted` ModSeals)
    ├── session            # Backend session continuity handle (`backend`, `session_id`, `closureHash`, `role`)
    ├── scratch/           # Mutable scratchpad for `ScopedWorkbench` & ephemeral `audit` probes
    └── profiles/          # Sub-profiles synthesized by meta-nodes for `lojita_assemble_subsystem`
```

The node state transition coalgebra (`LojitaSys/Chassis/LedgerSpec.lean` & `LedgerProofs.lean`) directly lifts `LojitaCtx.Oracle.ServiceBase` (`coalgCat`) and proves three non-bypassable `VirtualCell` invariants:
1. **Monotonic Growth (`ledgerStepSound : VirtualCell`)**: Neither `solved` nor `refuted` entries can ever be deleted or overwritten across arbitrary `List NodeOp` histories.
2. **Permanent Refutation Short-Circuit (`refuted_short_circuit_permanent`)**: Once any task key $k$ (or any premise $p \in \Gamma$ of a downstream task) is recorded in `refuted`, `checkDispatchGate` permanently returns `.blockedByRefutation p seal`, preventing wasted LLM wakeups on dead branches.
3. **Mutual Exclusion (`cannot_solve_after_refute` & `cannot_refute_after_solve`)**: Enforced both in the ledger state machine and mathematically by `MathSystem.no_contradiction` (`w : M.Prove s` and `r : M.Refute s` cannot coexist in a sound `lojita-kerneld` environment).

### 8.2 Role-Scoped Delegation, Concurrent `solve`/`refute` Racing, and Host-Side Re-Verification

When a non-leaf node invokes `lojita_node_wake` or `lojita_node_race`:

1. **Confused-Deputy Prevention (`allowedChildRoles` Check)**:
   - Every invocation specifies `childRole : String` (defaulting to the closure's `defaultLeafRole`, typically `"leaf_closed"`).
   - The host orchestrator checks `childRole ∈ parentRoleManifest.allowedChildRoles`. A `"leaf_closed"` node has `allowedChildRoles = []` (and physically lacks the `lojita_node_wake` tool in its MCP binary); an `"architect_closed"` node has `allowedChildRoles = ["architect_closed", "leaf_closed"]` (it cannot spawn a `"leaf_workbench"` or `"root_meta"` child to escalate privileges!).
2. **Closure-Bound Adapter Spawn (`LojitaSys/Chassis/CodexAdapterMain.lean`)**:
   - Reads `.lojita/active-closures/<closureTreeHash>/roles/<childRole>/` and mounts:
     - `model_instructions_file = <roleDir>/SYSTEM_PROMPT.md` (`0` bytes truncated);
     - `mcp_servers.lojita_sys.command = <roleDir>/mcp-server` (verified against `<roleDir>/mcp-server.seal`);
     - `tool_output_token_limit = 200000`, `startup_timeout_sec = 60`, `tool_timeout_sec = 1800`;
     - `LOJITA_CLOSURE_HASH = <closureTreeHash>`, `LOJITA_ROLE = <childRole>`, `LOJITA_NODE_DIR = <childNodeDir>`.
   - Spawns `codex exec` (or `codex exec resume <session_id>` for `Transport` iterative evolution!) with `newProcessGroup := false` inside the adapter's own isolated process group (`newProcessGroup := true` on the adapter itself), guaranteeing that a single group `-SIGKILL` (`PolyOp.mutate (.signalChild cfd 9 true)`) atomically terminates the adapter, `codex`, its MCP server, and any workbench subprocesses (`Ownership.PosixLaws` Gate Theorem 1).
3. **Host-Side Independent Gate Verification (Never Trusting Child Receipts)**:
   - When a child finishes and writes its structured `AdapterReceipt` to `fd = 3` (`ROLE=solve` or `ROLE=refute`, `FILE=src/...`, `WITNESS=...`), the parent host **never** trusts `STATUS=OK` at face value.
   - Instead, the parent host reads the **parent's own immutable copy** of `spec/Goal.lean` and the child's `src/<File>.lean`, constructs the typed `MathSystem.Prove` or `MathSystem.Refute` check module (§6.3 Stage 3.3), and submits it directly to `.lojita/kerneld.sock`!
   - In `lojita_node_race`, the first branch whose witness passes the host's independent `lojita-kerneld` check wins, seals into `.node/ledger`, immediately triggers `posixAbortMany` (`-SIGKILL` + `childReap`) on all losing racers, and recursively cleans up ephemeral racer directories via `rmTreeMachine`.

### 8.3 Non-Intrusive Long-Running Node Observability (`lazy` `LoopServer` + `.dat` Audit Key)

For deep proofs or large multi-module constructions running > 30–90 minutes, blindly killing a silent child destroys 95%-complete work while directly reading a live child's mutable directory violates `.res` single-ownership. `LojitaSys` implements the exact `Ownership` pattern from `SYSTEM_PROMPT.md` §7.2:

1. **Lazy Checkpoint `LoopServer` (`LojitaSys/Chassis/CheckpointServer.lean`)**:
   - Mounted via `Ownership.PosixFunctor.mountLocalServerFree` under policy `checkpoint_srv=lazy:200` from `activation.conf` (**`0` child processes and `0 MB` RAM** except during sub-millisecond checkpoint writes or audit reads!).
   - Wire protocol `WireSig` uses `ValTy.credReq .bytes ...` with two 128-bit cryptographic `.dat` keys minted via `PolyOp.observe (.entropy 16)`:
     - `reportKey`: passed exclusively to the worker node (allows appending intermediate sealed `ModSeal`s and compiler diagnostics);
     - `auditKey`: withheld from all worker racers and retained solely by the parent orchestrator.
2. **Timeout Audit Probe (`lojita_node_audit`)**:
   - When `posixPollAny hIo activeWorkers (some pollSliceMs)` times out (`.ok none`), all active worker `.ctrl` handles remain **alive and undisturbed**.
   - The parent may spawn a lightweight `"leaf_closed"` `audit` probe in a disjoint `.node/scratch/audit_<ts>/` directory, handing it `(checkpointSockPath, auditKey)` to inspect progress and advise whether to keep waiting, harvest intermediate `ModSeal`s early, spawn a parallel `refute` racer on a stuck lemma, or preempt via `posixAbortMany`.

### 8.4 Runtime Fractal Self-Bootstrapping (`lojita_assemble_subsystem`)

Because `LojitaAssembler` is a standalone pure derivation builder (`ProfileModule.lean → closureTreeHash`) and `lojita-sys-orch` accepts `(closureTreeHash, role)` per child wakeup, **the Lojita System can dynamically extend its own mathematical worlds and verified tools mid-task without ever restarting or mutating `lojita-kerneld`**:

```mermaid
sequenceDiagram
  participant Root as Root Meta Node (Closure C₀, root_meta)
  participant ChildA as Child A (Closure C₀, leaf_closed)
  participant KD as Resident lojita-kerneld (.lojita/kerneld.sock)
  participant Asm as .lojita/lojita-assembler (Ephemeral Lean.*)
  participant CAS as .lojita/cas (TreeCAS LJT1)
  participant ChildB as Child B (New Closure C₁, leaf_closed)

  Root->>ChildA: 1. node_wake: "Formalize Modal/Group PolyDeductionSystem M₁ + VirtualCell lemma"
  ChildA->>KD: 2. verify_mod(src/ModalWorld.lean)
  KD-->>ChildA: ModSeal(snapHash_M₁)
  ChildA-->>Root: Verified src/ModalWorld.lean + ModSeal
  Root->>Root: 3. Write .node/profiles/ModalSubProfile.lean (mounts M₁ + closed leaf tools)
  Root->>Asm: 4. lojita_assemble_subsystem(ModalSubProfile.lean)
  Asm->>KD: 5. MetaM introspect M₁ -> synthesize RoleMcp + WorldGate -> checkModule + buildExe
  KD-->>Asm: ExeSeal (~7MB static ELFs, 0 Lean.*)
  Asm->>CAS: 6. TreeCAS.captureDir -> closureTreeHash C₁ (cached under drvKey₁)
  Asm-->>Root: Return closureTreeHash C₁
  Root->>ChildB: 7. node_wake / node_race with closure = C₁, role = "leaf_closed"
  ChildB->>KD: 8. Prove or Countermodel-Refute domain conjectures natively inside M₁!
```

**Privilege Non-Escalation Law During Dynamic Sub-Assembly**:
When a node with role $R_{\text{parent}}$ calls `lojita_assemble_subsystem`:
1. Every `RoleSpec` in the requested sub-profile must satisfy `role.allowedScopeKinds ⊆ parentCeilingScopes` (a closed-world architect can assemble new mathematical worlds `MathSysPkg` and pure closed-world roles, **never** minting raw host execution scopes it does not itself possess!).
2. Any `ExternalCliToolDef` referenced in a sub-profile with `some exeSeal` must pass `lojita-kerneld` `KernelOp.verifyExeSeal exeSeal == .ok true` (guaranteeing that any newly built domain helper binary was genuinely compiled and audited by `lojita-kerneld`!).

---

## 9. Complete Module Tree, Dependency DAG, and Blueprint/Witness Separation Plan

### 9.1 Architectural File Separation Discipline

Every subsystem in `LojitaSys/` strictly obeys **Blueprint (`Base` / `Spec`) vs. Witness (`Proofs` / `Impl`) physical file isolation**:
- `*Base.lean` / `*Spec.lean`: 80–180 lines max. Contains only `T0` polycategories, data structures, functor types, and main theorem statements. Readable in one screen by the human architect.
- `*Proofs.lean` / `*Impl.lean`: Contains inductive proofs, byte/JSON codecs, POSIX state-machine loops, and plumbing. Never alters `Spec` definitions without a formal `: False` refutation.

### 9.2 Full Clean-Slate Directory Layout (Under `lojita-slim-exp/`)

```text
lojita-slim-exp/
├── COMPOSABLE_LOJITA_ARCHITECTURE.md       # This master specification
├── LojitaOrch/                             # [UNTOUCHED] First-gen prototype (do NOT edit or delete)
│
├── LojitaSys/                              # [NEW] 100% Pure Closed-World Lean 4 (0 `import Lean`, 0 `IO.*`)
│   ├── MathSystem/
│   │   ├── Base.lean                       # Blueprint: `MathSystem`, `PolyDeductionSystem`, `Prove`, `Refute`
│   │   ├── Proofs.lean                     # Witness: `refute_by_virtual_countermodel`, internal-⊥ cut, `Task` bridge
│   │   ├── ConstructiveSys.lean            # World 1: Standard Lean 4 constructive `Task` world
│   │   ├── ComputableSys.lean              # World 2: Computable subcategory world (wraps `LojitaKernel.ComputableRefute`)
│   │   ├── LinearPolySys.lean              # World 3: Deep non-Cartesian linear sequent polycategory + Int-weight countermodel
│   │   └── EquationalGroupSys.lean         # World 4: Deep {0,1}-colored Group Theory polycategory + S₃ non-abelian countermodel
│   │
│   ├── Scope/
│   │   ├── Base.lean                       # Blueprint: 5-color `ScopeBase` polycategory & conservation statements
│   │   ├── Proofs.lean                     # Witness: `VirtualCell` projections & 3 `: False` scope refutation theorems
│   │   ├── ScopedPath.lean                 # Algebraic `ScopedRelPath` (no `/`, `..`, NUL) + normalization theorems
│   │   ├── ScopedFs.lean                   # Pinned-`DirFd` (`O_NOFOLLOW`) filesystem & `WorkbenchM` state machines
│   │   └── HostWrapper.lean                # Trusted host `DirFd` opener & `WorkbenchTriage` import-view filter
│   │
│   ├── Component/
│   │   ├── Spec.lean                       # Blueprint: `NodeRuntimeCtx`, `ToolOutcome`, `ToolScopeKind`, `NativeToolDef`, `ExternalCliToolDef`
│   │   ├── Profile.lean                    # Blueprint: `DeclRef`, `MathSysPkg`, `RoleSpec`, `SystemProfile`
│   │   └── PromptMonoid.lean               # Compositional prompt algebra (`PromptSection`, deterministic assembly laws)
│   │
│   ├── Closure/
│   │   ├── Sha256.lean                     # Pure total FIPS 180-4 SHA-256 (0 `extern`, 0 `partial`, test-vector theorem)
│   │   ├── Spec.lean                       # Blueprint: `DrvInputManifest`, `ClosureManifest`, `RoleManifest`, `drvKey` spec
│   │   └── CodecImpl.lean                  # Canonical deterministic encoding/decoding & round-trip proofs
│   │
│   ├── Chassis/
│   │   ├── LedgerSpec.lean                 # Blueprint: `NodeLedger`, `NodeState`, `ServiceBase.lift` coalgebra & gate theorems
│   │   ├── LedgerProofs.lean               # Witness: `VirtualCell` monotonicity, permanent refutation short-circuit proofs
│   │   ├── JsonRpc.lean                    # Total UTF-8 JSON parser, serializer, and JSON-RPC 2.0 frame codec
│   │   ├── McpLoop.lean                    # Generic `PosixMachine` stdio MCP server loop parameterized by tool dispatchers
│   │   ├── CheckpointServer.lean           # `Ownership` `lazy:200` `LoopServer` with `.dat` `reportKey` / `auditKey`
│   │   ├── OrchEngine.lean                 # Closure-aware `wake`, `race`, `audit`, `verifyGate`, `posixAbortMany` engine
│   │   ├── OrchMain.lean                   # `PosixMachine CoreCaps _ UInt32` entry for `.lojita/sys/bin/lojita-sys-orch`
│   │   ├── CodexAdapterMain.lean           # Closure-role-aware pure Lean 4 Codex CLI adapter entry
│   │   └── MockAdapterMain.lean            # Deterministic pure Lean 4 mock adapter entry for fast E2E gate verification
│   │
│   ├── Catalog/
│   │   ├── PerceptionTools.lean            # `lojita_read_file`, `lojita_list_dir`, `lojita_search_text`
│   │   ├── SrcEditTools.lean               # `lojita_write_src`, `lojita_edit_src`, `lojita_delete_src` (pinned to `src/`)
│   │   ├── RefereeTools.lean               # `lojita_verify_mod`, `lojita_verify_refute`, `lojita_eval_closed`, `lojita_ledger_show`
│   │   ├── WorkbenchTools.lean             # `lojita_workbench_run` (enforcing `WorkbenchTriage` + `HostWrapper` `DirFd` envelope)
│   │   ├── DeliverableTools.lean           # `lojita_seal_deliverable`, `lojita_test_sealed_exe` (parent/integrator scope only)
│   │   ├── FractalOrchTools.lean           # `lojita_node_wake`, `lojita_node_race`, `lojita_node_audit`, `lojita_assemble_subsystem`
│   │   ├── ExtGitInspectTool.lean          # Reference `ExternalCliToolDef`: read-only `git status/diff` via `spawnChild`
│   │   └── Profiles/
│   │       ├── PureMathProfile.lean        # Closed-world theorem proving & countermodel refutation profile
│   │       ├── ComputableSysProfile.lean   # `ComputableSys` profile (`solve` vs Rice/continuity `refute`)
│   │       └── SelfBootstrapProfile.lean   # Full fractal self-bootstrapping Lojita System profile
│   │
│   └── Bootstrap/
│       └── BuildAssemblerMain.lean         # Verified `PosixMachine` builder compiling `LojitaAssembler/*` via `spawnChild` (0% bash!)
│
├── LojitaAssembler/                        # [NEW] Downstream Meta-Layer Worker (`import Lean`, never imported upstream!)
│   ├── EnvLoader.lean                      # 64MB-stack `.olean` & source loader + `evalConstCheck SystemProfile`
│   ├── ReflectMeta.lean                    # `MetaM` `getStructureInfo`, `isDefEq`, `findDocString?`, `ppExpr`, scope audit
│   ├── CodeSynth.lean                      # Pure taboo-safe `<Role>McpMain.lean`, typed world gate & prompt monoid emitter
│   ├── CasDerivation.lean                  # `drvKey` lookup, `lojita-kerneld` `AF_UNIX` client sealing, `TreeCAS.captureDir`
│   └── Main.lean                           # CLI entry (`assemble`, `check-cache`, `materialize`, `inspect-closure`)
│
└── scripts/
    ├── build-lojitasys.prog                # Declarative `.prog` script verifying all `LojitaSys/*` & building `lojita-assembler`
    ├── test-lojitasys-gates.prog           # Fast deterministic E2E acceptance suite (Suites A, B, C, D with mock + live kerneld)
    └── test-lojitasys-live-agent.prog      # End-to-end live Codex fractal self-bootstrapping run
```

### 9.3 Topological Build & Dependency Layers

| Layer | Modules | Allowed Imports | Verified By |
| :---: | :--- | :--- | :--- |
| **L0 (Frozen)** | `LojitaCtx.*`, `Ownership.*`, `LojitaKernel.*` | Frozen upstream | Pre-verified |
| **L1** | `LojitaSys.MathSystem.*`, `LojitaSys.Scope.{Base,Proofs,ScopedPath}` | `L0` (+ `Mathlib.Computability.Halting` in `ComputableSys` only!) | `lojita-kerneld` |
| **L2** | `LojitaSys.Scope.{ScopedFs,HostWrapper}`, `LojitaSys.Component.*`, `LojitaSys.Closure.*` | `L0`, `L1` (`0 Mathlib`, `0 Lean`) | `lojita-kerneld` |
| **L3** | `LojitaSys.Chassis.*` | `L0`, `L1`, `L2` (`0 Mathlib`, `0 Lean`) | `lojita-kerneld` |
| **L4** | `LojitaSys.Catalog.*` (Tools & `Profiles/*`), `LojitaSys.Bootstrap.BuildAssemblerMain` | `L0`–`L3` (`0 Lean`) | `lojita-kerneld` |
| **L5 (Sink)** | `LojitaAssembler.{EnvLoader,ReflectMeta,CodeSynth,CasDerivation,Main}` | `Lean.*`, `Lojita.Store.TreeCAS`, `L0`–`L4` | Built by `BuildAssemblerMain`, outputs re-verified by `lojita-kerneld` |

---

## 10. Engineering Boundaries, `lojita-kerneld` Taboo Survival Guide, and Hard Constraints

Every engineer/AI session working in `lojita-slim-exp` MUST follow these 10 concrete survival rules verified directly against `LojitaDaemonNext` and `AxiomGuard`:

1. **Zero Bash / Zero Shell / Zero Python Everywhere**:
   - The Antigravity `PreToolUse` hook (`.lojita/lojita-agy-hook`) blocks all `bash`, `sh`, `.sh`, `python`, pipes `|`, redirects `>`, chains `&&`/`;`, and raw `lean`/`lake`/`cc` calls in `run_command`.
   - Use built-in `read_file` / `write_file` / `edit_file` for file edits, and MCP `lojita_server` tools (`kerneld_verify`, `kerneld_build_exe`, `ownership_run`, `exe_run`, `prog_run`, `prog_exec`, `fs_list_dir`, `fs_search`) for all verification, compilation, process spawning, and testing.
2. **Strict Module Envelope Rule (`SyntaxTriageNext.lean:702–744`)**:
   - Every `.lean` file submitted to `lojita-kerneld` (`LojitaSys/*` and all assembler-generated files) MUST start with `import ...` lines followed **immediately** by `namespace <ExactModName>` and end with `end <ExactModName>`.
   - **Never** place `/-- ... -/` or `/-! ... -/` doc comments before `namespace`, and **never** use `/-! ... -/` module-doc syntax anywhere inside `LojitaSys/*` (use ordinary `/- ... -/` block comments for section headers and `/-- ... -/` docstrings on declarations).
3. **Reserved Namespace Root Rule (`SyntaxTriageNext.lean:27–43`)**:
   - Root namespace segments `"Lojita"`, `"Lean"`, `"Lake"`, `"System"`, `"Std"`, `"IO"`, `"Test"`, `"Main"` are reserved and rejected by `ordinaryPath`.
   - `"LojitaSys"` and `"Assembled"` are valid ordinary root segments (`ordinaryPath == true`).
4. **Direct Import Closure Rule (`DriverNext.lean:361–370`, `UNDECLARED_IMPORT`)**:
   - `lojita-kerneld` audits every kernel constant referenced in a compiled declaration's body/type (`info.getUsedConstantsAsSet`) and checks that its defining ambient module is in the transitive closure of the file's explicit `import` header.
   - Always explicitly `import` the concrete `LojitaCtx.*` modules you use (e.g. `import LojitaCtx.Posix.Types`, `import LojitaCtx.Posix.Program`, `import LojitaCtx.Posix.PolyOp`). Never write bare `import Mathlib`.
5. **Inline `deriving` vs. `-DgenCtorIdx=false` (`SyntaxTriageNext.lean:211–220`)**:
   - In object-layer modules submitted to `lojita-kerneld` (`LojitaSys/*` and generated files), **always** use inline `deriving Repr, DecidableEq, Inhabited` directly on `inductive` / `structure` declarations (with `≤ 64` constructors, Taboo T4); **never** write standalone top-level `deriving instance ... for ...` commands, because `SyntaxTriageNext.kindOf` only accepts `inductive | structure | def | abbrev | theorem | axiom` declarations and rejects standalone `Command.deriving` as `unsupportedCommand`!
   - When eliminating `LojitaCtx` types compiled with `-DgenCtorIdx=false` (`ColorTree` or `PolyArrow`) across distinct constructors, reuse `ColorTree.isColor` / `ColorTree.color_inj` and `PolyArrow.isLifted` / `PolyArrow.lifted_inj`.
6. **`PosixMachine` State-Space `S` Typing Rules**:
   - Never write an underscore placeholder `_` for state `S` in an explicit declaration signature like `def foo : PosixMachine CoreCaps _ UInt32 := ...` (Lean elaborates header holes before the body and fails to synthesize `S`). Either omit the return type annotation (`def foo := ...`) so Lean infers the exact concrete `S` automatically, or define an explicit `abbrev FooState := ...`.
   - Use `LojitaCtx.Oracle.PosixMachine.doneOr` (`A ⊕ PosixMachine Δ S A → PosixMachine Δ (A ⊕ S) A`) and binary `eitherMachine` (`PosixMachine Δ S₁ A ⊕ PosixMachine Δ S₂ A → PosixMachine Δ (S₁ ⊕ S₂) A`) to join conditional branches without `partial` or `fuel`.
7. **Banned Surface Tokens & Numeric AST Limits (`SyntaxTriageNext.lean:296–450`)**:
   - Never use `partial`, `unsafe`, `noncomputable`, `sorry`, `admit`, `#eval`, `#check`, `macro`, `elab`, `syntax`, `notation`, `local`, `attribute` (as standalone command; `@[simp]`/`@[instance]` prefix on a decl is fine, except native attrs `extern`/`implemented_by`/`csimp`/`export` which are banned), `set_option`, or `native_decide` in `LojitaSys/*` or generated code.
   - Keep `match` blocks to $\le 64$ arms (`maxMatchArms = 64`), container literals `[...]` to $\le 4096$ items, AST expression depth $\le 1024$, and never call `by decide` on `String`, `Bytes`, `ByteArray`, `Array`, or `Machine` (`heavyDecide` Taboo T6).
8. **Keep Runtime Modules 100% Free of `Mathlib.*` and `Lean.*` for `canSlimLink`**:
   - In `DriverNext.lean:627`, `canSlimLink` triggers iff `!usesLean && !usesPkg`. Keep `Mathlib` imports strictly confined to world-specific object-layer modules (like `ComputableSys.lean`) that are only used during `checkModule`, **never** imported into MCP servers, adapters, or `OrchMain.lean`. That guarantees every runtime ELF links in `~1.5 s` as a `~7 MB` slim static binary!
9. **Never Attempt to Stop or Restart Resident `lojita-kerneld`**:
   - `.lojita/kerneld.sock` is shared and immutable across the workspace. Clients connect via `runOverUnixOracle` and close only their own client `fd`.
10. **Strict Process & Sandbox Hygiene**:
    - Every spawned child/adapter uses isolated process groups reaped via `childReap` / `posixAbortMany`. Every test script ends by deleting its temporary sandbox directory and asserting zero residual processes.

---

## 11. Phased Implementation Roadmap & Mandatory Acceptance Gate Suites

To build the complete system cleanly with continuous compiler feedback and zero big-bang debugging, execute development in **six sequential, self-verifying phases**:

### Phase 1: Categorical Mathematical Systems & Reference Worlds (`LojitaSys/MathSystem/*`)
1. Implement `LojitaSys/MathSystem/Base.lean` and `Proofs.lean` (`MathSystem`, `PolyDeductionSystem`, `Prove`, `Refute`, `no_contradiction`, `refute_by_virtual_countermodel`, internal-$\bot$ cut combinator, and `taskMathSystem` bridge).
2. Implement the four foundational mathematical system modules:
   - `ConstructiveSys.lean` (standard constructive Lean 4 `Task` world);
   - `ComputableSys.lean` (wrapping `LojitaKernel.ComputableRefute` into `MathSystem`);
   - `LinearPolySys.lean` (deeply-embedded multiplicative linear implicational polycategory without contraction + `Int` polarity-multiplicity `ColorMap` & `VirtualCell` countermodel refuting `((p ⊸ p ⊸ q) ⊸ (p ⊸ q))`);
   - `EquationalGroupSys.lean` (deeply-embedded `{0, 1}`-colored Group Theory equational polycategory + positive proof of `(x * y)⁻¹ ≡ y⁻¹ * x⁻¹` + finite $S_3$ permutation model & `VirtualCell` countermodel refuting `x * y ≡ y * x`).
3. **Phase 1 Gate**: Verify all 6 files via `kerneld_verify` (`0 sorry`, `0` axioms beyond Lean's standard kernel base).

### Phase 2: Relativistic IO Scoping & Language-Based Capability Sandbox (`LojitaSys/Scope/*`)
1. Implement `LojitaSys/Scope/Base.lean` and `Proofs.lean` (`ScopeBase` + `VirtualCell` conservation + 3 `: False` refutation theorems).
2. Implement `ScopedPath.lean` (validated segment-list path algebra rejecting `/`, `..`, `.`, empty, NUL, with `DecidableEq` and concatenation closure proofs).
3. Implement `ScopedFs.lean` (pinned-`DirFd` `O_NOFOLLOW` read/write/mkdir/unlink/listDir machines + `ScopedWorkspace` with read-only `specDirFd` vs. read-write `srcDirFd` and `scratchDirFd`).
4. Implement `HostWrapper.lean` (`WorkbenchTriage` header import-whitelist scanner blocking `LojitaCtx.Posix.*` / `LojitaCtx.Io.*` + automatic 6-line trusted `Main` wrapper builder).
5. **Phase 2 Gate**: `kerneld_verify` all 5 modules + run an `ownership_run` red-team test confirming `WorkbenchTriage` blocks `import LojitaCtx.Posix.PolyOp` and `ScopedFs` denies `../spec/Goal.lean` and symlink escapes.

### Phase 3: Declarative Component Schema, Pure SHA-256 Closure Store, and Runtime Chassis (`LojitaSys/{Component,Closure,Chassis}/*`)
1. Implement `Component/{Spec,Profile,PromptMonoid}.lean`.
2. Implement `Closure/{Sha256,Spec,CodecImpl}.lean` (verify `Sha256.sha256Hex` on NIST vectors via `evalFast` / theorem).
3. Implement `Chassis/{LedgerSpec,LedgerProofs,JsonRpc,McpLoop,CheckpointServer,OrchEngine,OrchMain,CodexAdapterMain,MockAdapterMain}.lean`.
4. **Phase 3 Gate**: `kerneld_verify` all modules + `kerneld_build_exe` on `OrchMain`, `CodexAdapterMain`, and `MockAdapterMain` verifying `~7 MB` slim static ELFs.

### Phase 4: Standard Atomic Tool Catalog & Declarative System Profiles (`LojitaSys/Catalog/*`)
1. Implement the 7 orthogonal tool modules (`PerceptionTools`, `SrcEditTools`, `RefereeTools`, `WorkbenchTools`, `DeliverableTools`, `FractalOrchTools`, `ExtGitInspectTool`), each documented with rich `/-- ... -/` docstrings on both the tool constant and every `Args` structure field.
2. Implement the 3 reference declarative profiles (`PureMathProfile.lean`, `ComputableSysProfile.lean`, `SelfBootstrapProfile.lean`).
3. **Phase 4 Gate**: `kerneld_verify` all catalog and profile modules (confirming 100% zero `import Lean` across all of `LojitaSys/*`).

### Phase 5: Bootstrap Builder & Downstream `Lean.*` Reflection Assembler (`LojitaSys/Bootstrap/*` & `LojitaAssembler/*`)
1. Implement and compile `LojitaSys/Bootstrap/BuildAssemblerMain.lean` via `lojita-kerneld buildExe` $\to$ `.lojita/build-assembler`.
2. Implement `LojitaAssembler/{EnvLoader,ReflectMeta,CodeSynth,CasDerivation,Main}.lean`.
3. Execute `.lojita/build-assembler` via `exe_run` to compile `.lojita/lojita-assembler` with 0% bash/shell.
4. **Phase 5 Gate**: Run `.lojita/lojita-assembler assemble LojitaSys/Catalog/Profiles/SelfBootstrapProfile.lean LojitaSys.Catalog.Profiles.SelfBootstrapProfile.profile` via `exe_run`, verifying that:
   - `MetaM` reflects all `Args` structures and docstrings;
   - Every synthesized `<Role>McpMain.lean` passes `lojita-kerneld` `checkModule` + `buildExe` (`~7 MB` slim ELFs);
   - An immutable `LJT1` `SystemClosure` `TreeHash` is committed to `.lojita/cas` and indexed under `.lojita/cas/drv-index/<drvKey>`.

### Phase 6: End-to-End Self-Bootstrapping & Four Mandatory Acceptance Gate Suites (`scripts/test-lojitasys-gates.prog`)

Every implementation must pass all four automated gate suites with `EXIT=0`, `0` orphan processes, and `0` leftover temporary directories:

1. **Gate Suite A — Relativistic Scope & Language-Sandbox Red-Team**:
   - Inspect assembled `leaf_closed/mcp-server` `tools/list` JSON response and `SYSTEM_PROMPT.md`: assert `lojita_node_wake`, `lojita_node_race`, and `lojita_workbench_run` are **physically absent**.
   - Attempt privilege-escalated `node_wake` from `architect_closed` requesting `childRole = "root_meta"`: assert deterministic rejection (`ROLE_DELEGATION_DENIED`).
   - Run 3 adversarial workbench scripts through `leaf_workbench`'s `lojita_workbench_run`:
     1. Script attempting `import LojitaCtx.Posix.PolyOp` $\to$ rejected at `WorkbenchTriage`;
     2. Script attempting `writeSrc "../spec/Goal.lean"` $\to$ rejected by `ScopedRelPath`;
     3. Script attempting to write through a symlink pointing outside `src/` $\to$ rejected by pinned-`DirFd` `O_NOFOLLOW`.
2. **Gate Suite B — Categorical Mathematical Systems & Countermodel Refutation Racing**:
   - Mount `PureMathProfile` configured with `EquationalGroupSys` (`{0, 1}`-colored Group Theory polycategory):
     - Task B1 (Solvable): Prove `(x * y)⁻¹ ≡₂ y⁻¹ * x⁻¹` $\to$ sealed in `solved` ledger.
     - Task B2 (Independent / Unprovable): Race `solve` vs. `refute` on `x * y ≡₂ y * x` $\to$ `refute` racer wins via $S_3$ `VirtualCell` countermodel (`refute_by_virtual_countermodel`), host independently verifies `EquationalGroupSys.Refute goal`, records permanent refutation in ledger, and `-SIGKILL`-preempts the `solve` racer with `0` orphan processes.
   - Mount `ComputableSysProfile`: verify `solve` vs. `ComputableRefute` (`refute_all_false` / `refute_rice`) racing and permanent downstream premise short-circuiting.
3. **Gate Suite C — NixOS Content-Addressed Idempotence & Zero-Rebuild Cache Hit**:
   - Invoke `lojita-assembler` (or `lojita-sys-orch --profile SelfBootstrapProfile.lean`) twice consecutively:
     - Run 1 builds/verifies closure $H_1$;
     - Run 2 computes identical `drvKey`, hits `.lojita/cas/drv-index/<drvKey>`, returns $H_2 = H_1$ in `< 50 ms` with **`0` `buildExe` invocations**, and verifies byte-for-byte Merkle tree integrity.
   - Modify one tool docstring in a temporary profile copy $\to$ verify `drvKey` changes deterministically to $H_3 \neq H_1$ while unchanged role binaries still hit `lojita-kerneld`'s snapshot/object cache!
4. **Gate Suite D — Dynamic Runtime Fractal Self-Bootstrapping**:
   - Boot a root meta-node under `SelfBootstrapProfile` (`Closure C₀`).
   - Step 1: Root wakes Child A (`leaf_closed` on `C₀`) to formalize a brand-new `PolyDeductionSystem` (e.g., a 3-modality or monoid-action polycategory $\mathcal{M}_{\text{dyn}}$ + its `VirtualCell` invariant theorem) in `ChildA/src/DynWorld.lean`, sealing `ModSeal(M_dyn)` via `lojita-kerneld`.
   - Step 2: Root invokes `lojita_assemble_subsystem` referencing `ChildA/src/DynWorld.lean` $\to$ dynamically mints `Closure C₁` in `.lojita/cas` (verified by `lojita-kerneld`, zero daemon restart!).
   - Step 3: Root wakes Child B1 and races Child B2/B3 mounted on `(Closure C₁, "leaf_closed")`, proving a valid derivation in $\mathcal{M}_{\text{dyn}}$ and countermodel-refuting an invalid derivation in $\mathcal{M}_{\text{dyn}}$, composing results into Root's ledger, and exiting cleanly with `0` orphan processes.

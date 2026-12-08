/-!
# `LojitaCtx.Ambient`: Declarative Ambient Context Configuration

`LojitaCtx` is the ambient context ("语境") for object-layer Lean modules verified by
`lojita-kerneld`. Rather than hardcoding external library roots inside the compiler kernel,
this module serves as the single declarative configuration specifying:

1. Which module roots belong to the ambient context (`contextRoots`);
2. Which roots are reserved so object-layer modules cannot forge them (`reservedContextRoots`);
3. Which ambient modules are eagerly preloaded on daemon boot (`preloadModules`);
   all other modules under `contextRoots` are loaded lazily on demand and cached;
4. Which standard/math runtime roots have trusted internal `@[csimp]` / `@[implemented_by]`
   optimizations (`trustedNativeRoots`).
-/

namespace LojitaCtx.Ambient

/-- Top-level module roots belonging to the ambient context declared by `LojitaCtx`.
    Modules under these roots are treated as ambient context (resolved from prebuilt `.olean`s
    on demand) rather than object-layer source modules. -/
def contextRoots : List String :=
  ["LojitaCtx", "Mathlib", "Batteries", "Std"]

/-- Roots reserved for the ambient context and its transitive toolchain/Mathlib dependencies,
    preventing object-layer modules from declaring `namespace Mathlib.*`, `namespace Batteries.*`,
    etc. -/
def reservedContextRoots : List String :=
  ["LojitaCtx", "Mathlib", "Batteries", "Std", "Aesop", "Qq", "Plausible", "ProofWidgets", "ImportGraph"]

/-- Ambient modules eagerly preloaded on `lojita-kerneld` startup.
    All other submodules under `contextRoots` are loaded lazily on first import and cached. -/
def preloadModules : List String :=
  ["LojitaCtx"]

/-- Ambient standard/math library roots whose internal `@[csimp]` / `@[implemented_by]`
    optimizations are trusted as part of the Lean/Mathlib runtime.
    Object-layer modules and `LojitaCtx` itself remain under strict zero-override auditing,
    and `sorryAx` / `unsafe` / `partial` / `IO` / non-standard axioms remain strictly banned
    everywhere. -/
def trustedNativeRoots : List String :=
  ["Init", "Std", "Batteries", "Mathlib"]

def isContextRoot (root : String) : Bool :=
  contextRoots.contains root

def isReservedContextRoot (root : String) : Bool :=
  reservedContextRoots.contains root

def isTrustedNativeRoot (root : String) : Bool :=
  trustedNativeRoots.contains root

/-- Ambient context imports require a concrete submodule (`Root.Sub...`), preventing
    accidental monolithic imports such as bare `import Mathlib`. -/
def isContextImport (segments : List String) : Bool :=
  match segments with
  | root :: _ :: _ => isContextRoot root
  | _ => false

end LojitaCtx.Ambient

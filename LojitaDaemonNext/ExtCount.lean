module
import all Lean.Environment
public import Lean.Environment

namespace LojitaDaemonNext
open Lean

/-- Return `(envExtensionsRef.size, persistentEnvExtensionsRef.size)` so `DriverNext`
    detects whenever lazy `.olean` loading registers any new Lean environment extension. -/
public def getEnvExtensionCount : IO (Nat × Nat) := do
  let n1 := (← Lean.EnvExtension.envExtensionsRef.get).size
  let n2 := (← Lean.persistentEnvExtensionsRef.get).size
  return (n1, n2)

/-- Pure in-memory transitive slice of a resident `ImportState` down to ONLY the modules reachable
    from `roots`, preserving the exact topological order of `s.moduleNames`.
    This allows keeping full Mathlib preloaded/mmap'd in `s` while preventing `Lean.finalizeImport`
    from materializing all 5,000+ unused Mathlib modules into every non-Mathlib `Environment`. -/
public def sliceImportState (s : ImportState) (roots : Array Import) : ImportState := Id.run do
  let mut needed : NameSet := {}
  let mut stack : Array Name := roots.map (·.module)
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if needed.contains n then continue
    if let some mod := s.moduleNameMap[n]? then
      needed := needed.insert n
      for (md, _) in mod.parts do
        for imp in md.imports do
          unless needed.contains imp.module do
            stack := stack.push imp.module
      for (md, _) in mod.irParts do
        for imp in md.imports do
          unless needed.contains imp.module do
            stack := stack.push imp.module
  let mut names : Array Name := #[]
  let mut map : Std.HashMap Name ImportedModule := {}
  for n in s.moduleNames do
    if needed.contains n then
      if let some mod := s.moduleNameMap[n]? then
        names := names.push n
        map := map.insert n mod
  return ⟨map, names⟩

end LojitaDaemonNext

import Lojita.Kernel.KernelLimits
import LojitaSys.Component.Spec
import LojitaAssembler.EnvLoader
import LojitaAssembler.ReflectMeta
import LojitaAssembler.CodeSynth
import LojitaAssembler.CasDerivation

open System LojitaSys.Component.Spec
open LojitaAssembler.EnvLoader LojitaAssembler.CasDerivation

private structure CliOpts where
  workspace?     : Option FilePath := none
  sockPath?      : Option FilePath := none
  casDir?        : Option FilePath := none
  destDir?       : Option FilePath := none
  ceilingScopes? : Option (List ToolScopeKind) := none
  materialize    : Bool := true
  extraSrcDirs   : List FilePath := []
  extraLeanFiles : List FilePath := []
  rest           : List String := []

private def parseCeilingScopes (csv : String) : Except String (List ToolScopeKind) := do
  let parts := (csv.splitOn ",").filter (fun s => !s.trimAscii.toString.isEmpty)
  let mut out : List ToolScopeKind := []
  for p in parts do
    let tag := p.trimAscii.toString
    match ToolScopeKind.ofTag tag with
    | some sk =>
      if !out.contains sk then out := out ++ [sk]
    | none =>
      throw s!"UNKNOWN_SCOPE_KIND: `{tag}` (expected metaPerception|metaSrcEdit|metaReferee|metaWorkbench|metaDeliverable|metaOrch)"
  return out

private def parseOpts (args : List String) : Except String CliOpts := do
  let rec go (acc : CliOpts) : List String → Except String CliOpts
    | [] => .ok {
        acc with
        extraSrcDirs   := acc.extraSrcDirs.reverse
        extraLeanFiles := acc.extraLeanFiles.reverse
        rest           := acc.rest.reverse
      }
    | "--materialize" :: tl => go { acc with materialize := true } tl
    | "--no-materialize" :: tl => go { acc with materialize := false } tl
    | "--workspace" :: v :: tl => go { acc with workspace? := some (FilePath.mk v) } tl
    | "--sock" :: v :: tl => go { acc with sockPath? := some (FilePath.mk v) } tl
    | "--cas" :: v :: tl => go { acc with casDir? := some (FilePath.mk v) } tl
    | "--dest" :: v :: tl => go { acc with destDir? := some (FilePath.mk v) } tl
    | "--extra-src-dir" :: v :: tl => go { acc with extraSrcDirs := FilePath.mk v :: acc.extraSrcDirs } tl
    | "--extra-lean-file" :: v :: tl => go { acc with extraLeanFiles := FilePath.mk v :: acc.extraLeanFiles } tl
    | "--ceiling-scopes" :: v :: tl => do
        let scopes ← parseCeilingScopes v
        go { acc with ceilingScopes? := some scopes } tl
    | x :: tl =>
        if x.startsWith "--" then .error s!"UNKNOWN_OR_INCOMPLETE_FLAG: {x}"
        else go { acc with rest := x :: acc.rest } tl
  go {} args

private def resolvePaths (opts : CliOpts) : IO (FilePath × FilePath × FilePath) := do
  let ws ← discoverWorkspace opts.workspace?
  let sock ← match opts.sockPath? with
    | some p => pure (if p.isAbsolute then p else ws / p)
    | none =>
      match ← IO.getEnv "LOJITA_KERNEL_SOCK" with
      | some s =>
        let t := s.trimAscii.toString
        if t.isEmpty then pure (ws / ".lojita" / "kerneld.sock")
        else
          let p := FilePath.mk t
          pure (if p.isAbsolute then p else ws / p)
      | none => pure (ws / ".lojita" / "kerneld.sock")
  let cas ← match opts.casDir? with
    | some p => pure (if p.isAbsolute then p else ws / p)
    | none =>
      match ← IO.getEnv "LOJITA_CAS_DIR" with
      | some s =>
        let t := s.trimAscii.toString
        if t.isEmpty then pure (ws / ".lojita" / "cas")
        else
          let p := FilePath.mk t
          pure (if p.isAbsolute then p else ws / p)
      | none => pure (ws / ".lojita" / "cas")
  return (ws, sock, cas)

private def usage : String := String.intercalate "\n" [
  "Usage: lojita-assembler <subcommand> [args...]",
  "Subcommands:",
  "  assemble        <profile.lean> <declName> [--ceiling-scopes s1,s2,...] [--materialize|--no-materialize]",
  "                  [--extra-src-dir <dir>] [--extra-lean-file <file>] [--workspace <dir>] [--sock <p>] [--cas <dir>]",
  "  check-cache     <profile.lean> <declName> [--ceiling-scopes s1,s2,...] [--extra-src-dir <dir>] [--extra-lean-file <file>]",
  "  materialize     <treeHash> [--dest <dir>] [--workspace <dir>] [--cas <dir>]",
  "  inspect-closure <treeHash> [--workspace <dir>] [--cas <dir>]"
]

def main (args : List String) : IO UInt32 := do
  match args with
  | [] | ["--help"] | ["-h"] =>
    IO.println usage
    return 0
  | cmd :: rawTail =>
    let opts ← match parseOpts rawTail with
      | .ok o => pure o
      | .error e =>
        IO.eprintln s!"CLI_ERR: {e}\n{usage}"
        return 2
    try
      let (ws, sock, cas) ← resolvePaths opts
      match cmd, opts.rest with
      | "assemble", [profFile, declName] =>
        let res ← assembleClosure ws sock cas (FilePath.mk profFile) declName
          opts.ceilingScopes? opts.materialize false opts.extraSrcDirs opts.extraLeanFiles
        IO.println s!"CLOSURE_HASH={res.treeHash}"
        IO.println s!"DRV_KEY={res.drvKey}"
        IO.println s!"CACHE_HIT={res.cacheHit}"
        IO.println s!"BUILD_EXE_CALLS={res.buildExeCalls}"
        IO.println s!"ELAPSED_MS={res.elapsedMs}"
        if let some ad := res.activeDir? then
          IO.println s!"ACTIVE_DIR={ad}"
        return 0

      | "check-cache", [profFile, declName] =>
        let res ← assembleClosure ws sock cas (FilePath.mk profFile) declName
          opts.ceilingScopes? false true opts.extraSrcDirs opts.extraLeanFiles
        IO.println s!"CACHE_HIT={res.cacheHit}"
        IO.println s!"DRV_KEY={res.drvKey}"
        if res.cacheHit then
          IO.println s!"CLOSURE_HASH={res.treeHash}"
        IO.println s!"ELAPSED_MS={res.elapsedMs}"
        return (if res.cacheHit then 0 else 1)

      | "materialize", [treeHash] =>
        let dest := match opts.destDir? with
          | some d => if d.isAbsolute then d else ws / d
          | none   => activeClosurePath ws treeHash
        materializeClosure cas treeHash dest
        IO.println s!"MATERIALIZED={dest}"
        IO.println s!"TREE_HASH={treeHash}"
        return 0

      | "inspect-closure", [treeHash] =>
        let report ← inspectClosure ws cas treeHash
        IO.print report
        return 0

      | _, _ =>
        IO.eprintln s!"INVALID_COMMAND_OR_ARGS\n{usage}"
        return 2
    catch e =>
      IO.eprintln s!"ASSEMBLER_ERR: {e}"
      return 1

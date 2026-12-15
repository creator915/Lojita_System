import LojitaSys.ProgramBench.TaskOps
import LojitaSys.Lean4d.NixConfig

namespace LojitaSys.Lean4d.Lean4dRebuildMain
open LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Io.FsLib LojitaCtx.Oracle
open Ownership.PosixFunctor
open LojitaSys.Closure.Sha256 LojitaSys.Cache.Spec LojitaSys.Lean4d.NixConfig
open LojitaSys.Chassis.JsonRpc LojitaSys.Chassis.OrchEngine
open LojitaSys.ProgramBench.TaskOps

/-
# NixOS-Style Declarative Generation Rebuilder (`LojitaSys.Lean4d.Lean4dRebuildMain`)

True `nixos-rebuild` workflow for `lojita-lean4d` (Source of Truth = pure Lean 4 code):
1. Accepts a pure Lean 4 profile module `<Profile.lean>` defining:
   - `def config : Lean4dNixConfig`
   - `theorem config_valid : config.validate = .ok ()`
   - optional polymorphic `def evictStrategy {α : Type} : EvictStrategy α` (when `evictPolicy = .custom "<name>"`)
2. Formally verifies `<Profile.lean>` AND type-witnesses `config`, `config_valid`, and polymorphic
   `evictStrategy` on the live `lojita-lean4d` daemon (zero `sorry`/`unsafe`/`partial`/`IO`,
   compile-time `BudgetVec` conservation + `EvictCandidate` closure preservation!).
3. Evaluates `renderLean4dNixConfig config` via live `evalFast` to materialize read-only `lean4d.conf`.
4. Incrementally builds ONLY `<Profile.lean>` + thin 8-line `GenMain.lean` against cached base `.o`
   objects in `.lojita/lean4d-build/` (~6s) into content-addressed `<genRoot>/<sha256>/lojita-lean4d`,
   with Nix Store hit caching (0s when unchanged) and atomic `current` / `last-known-good` rollback!
-/

private def wsRoot : String :=
  "/root/Documents/Codex/handoffs/CodeTransport-730010e3/lojita-slim-exp"

private def tcRoot : String :=
  "/root/.elan/toolchains/leanprover--lean4---v4.36.0"

private def leanBin : Bytes := b (tcRoot ++ "/bin/lean")
private def leancBin : Bytes := b (tcRoot ++ "/bin/leanc")
private def ccBin : Bytes := b "/usr/bin/cc"
private def baseBuildDir : String := wsRoot ++ "/.lojita/lean4d-build"
private def defaultGenRoot : String := ".lojita/generations"

/-- Cached base daemon object files (all 15 modules EXCEPT `Main`, so `GenMain.o` defines `main`). -/
private def baseDaemonObjTags : List String := [
  "LojitaSys_Closure__Sha256",
  "LojitaSys_Cache__Spec",
  "LojitaSys_Resource__ElementSpec",
  "LojitaSys_Lean4d__NixConfig",
  "LojitaDaemonNext__ExtCount",
  "LojitaDaemonNext__KernelLimitsNext",
  "LojitaDaemonNext__KernelGuardNext",
  "LojitaDaemonNext__SyntaxTriageNext",
  "LojitaDaemonNext__ElabGuardNext",
  "LojitaDaemonNext__CompileGuardNext",
  "LojitaDaemonNext__NixCacheBridge",
  "LojitaDaemonNext__DriverNext",
  "LojitaDaemonNext__ServerDaemonNext",
  "LojitaDaemonNext__WorkerPoolNext",
  "LojitaDaemonNext__EntryNext"
]

private def baseNixDepFiles : List String := [
  wsRoot ++ "/LojitaSys/Closure/Sha256.lean",
  wsRoot ++ "/LojitaSys/Cache/Spec.lean",
  wsRoot ++ "/LojitaSys/Resource/ElementSpec.lean",
  wsRoot ++ "/LojitaSys/Lean4d/NixConfig.lean"
]

private def toStr (bs : Bytes) : String := String.fromUTF8Lossy bs.toByteArray

private def pmPure {A : Type} (a : A) :=
  PosixMachine.ofFree (Δ := CoreCaps) (.pure a)

private def eitherMach {S₁ S₂ A : Type} :
    PosixMachine CoreCaps S₁ A ⊕ PosixMachine CoreCaps S₂ A →
    PosixMachine CoreCaps (S₁ ⊕ S₂) A
  | .inl m =>
    { init := .inl m.init
      step := fun
        | .inl s => (m.step s).bind fun | .inl s' => .pure (.inl (.inl s')) | .inr a => .pure (.inr a)
        | .inr _ => .pure (.inl (.inl m.init)) }
  | .inr m =>
    { init := .inr m.init
      step := fun
        | .inr s => (m.step s).bind fun | .inl s' => .pure (.inl (.inr s')) | .inr a => .pure (.inr a)
        | .inl _ => .pure (.inl (.inr m.init)) }

private def joinP (a c : String) : String :=
  if a.endsWith "/" then a ++ c else a ++ "/" ++ c

private def resolveAbsP (cwd p : String) : String :=
  if p.startsWith "/" then p else joinP cwd p

private def mkdirOneFree (p : String) : FreeSys CoreCaps Unit := do
  let _ ← FreeSys.call (PolyOp.mutate (.graph (.mkdir none (b p) 0o755))).toSys hFs
  pure ()

private def mkdirAllFree (path : String) : FreeSys CoreCaps Unit := do
  let isAbs := path.startsWith "/"
  let segs := (path.splitOn "/").filter fun s => !s.isEmpty
  let mut cur := if isAbs then "" else "."
  for seg in segs do
    cur := if cur == "." then seg else cur ++ "/" ++ seg
    mkdirOneFree cur

private def clockNsFree : FreeSys CoreCaps Nat := do
  match ← FreeSys.call (PolyOp.getAttr (.clock false)).toSys hClock with
  | .ok ns => return ns
  | _      => return 0

private def fileExistsFree (p : String) : FreeSys CoreCaps Bool := do
  match ← FreeSys.call (PolyOp.getAttr (.access none (b p) 4 false)).toSys hFs with
  | .ok () => return true
  | _      => return false

private def readlinkOptFree (p : String) : FreeSys CoreCaps (Option String) := do
  match ← FreeSys.call (PolyOp.getAttr (.readlink none (b p))).toSys hFs with
  | .ok tgt => return some (toStr tgt)
  | _       => return none

private def atomicSymlinkFree (target linkPath : String) : FreeSys CoreCaps Bool := do
  let ns ← clockNsFree
  let tmp := linkPath ++ ".tmp." ++ toString ns
  let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none (b tmp) false))).toSys hFs
  match ← FreeSys.call (PolyOp.mutate (.graph (.symlink (b target) none (b tmp)))).toSys hFs with
  | .ok () =>
    match ← FreeSys.call (PolyOp.mutate (.graph (.rename none (b tmp) none (b linkPath) false false))).toSys hFs with
    | .ok () => return true
    | _ =>
      let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none (b tmp) false))).toSys hFs
      return false
  | _ => return false

/-- Unescape a Lean 4 string literal returned by `evalFast` (`"..."` with `\n`, `\r`, `\t`, `\"`, `\\`). -/
private def unescapeLeanStr (raw : String) : Option String :=
  let t := raw.trimAscii.toString
  let cs := t.toList
  match cs with
  | '"' :: rest =>
    let rec go : List Char → List Char → Option String
      | [], _ => none
      | ['"'], acc => some (String.ofList acc.reverse)
      | '\\' :: 'n' :: tl, acc  => go tl ('\n' :: acc)
      | '\\' :: 'r' :: tl, acc  => go tl ('\r' :: acc)
      | '\\' :: 't' :: tl, acc  => go tl ('\t' :: acc)
      | '\\' :: '"' :: tl, acc  => go tl ('"' :: acc)
      | '\\' :: '\\' :: tl, acc => go tl ('\\' :: acc)
      | c :: tl, acc            => go tl (c :: acc)
    go rest []
  | _ => none

private def modToRelPath (modName : String) (ext : String) : String :=
  String.intercalate "/" (modName.splitOn ".") ++ "." ++ ext

private def parentDirOf (p : String) : String :=
  match p.splitOn "/" with
  | [] | [_] => "."
  | segs =>
    let pfx := String.intercalate "/" (segs.take (segs.length - 1))
    if pfx.isEmpty && p.startsWith "/" then "/" else pfx

private def readBaseDepsMach :=
  PosixMachine.loop (baseNixDepFiles, ([] : List ModRef)) fun (rem, acc) =>
    PosixMachine.doneOr (A := (List String × List ModRef) ⊕ Except String (List ModRef)) <|
      match rem with
      | [] => .inl (.inr (.ok acc.reverse))
      | p :: ps =>
        .inr <|
          (readFileAll hIo hFs (b p)).map fun
            | .ok bs => .inl (ps, ModRef.inline bs :: acc)
            | _      => .inr (.error s!"READ_BASE_DEP_FAILED: {p}")

private abbrev OracleS (k : KernelRetKind) : Type :=
  Unit ⊕ UnixOracleConn ×
    (Except Bytes (KernelReply k) ⊕ IpcCallState k ⊕ (UnixOracleConn × KernelReply k) × Unit)

private def checkModOracle (sock : Bytes) (deps : List ModRef) (main : ModRef) :
    PosixMachine CoreCaps (OracleS .modSeal) (Except String String) :=
  (runOverUnixOracle hIo hNet sock (.checkModule deps main)).map fun
    | .ok (.ok ms)   => .ok (toStr ms.snapHash)
    | .ok (.error e) => .error (toStr e)
    | .error e       => .error ("TRANSPORT_ERR: " ++ toStr e)

private def evalFastOracle (sock : Bytes) (deps : List ModRef) (main : ModRef) (decl : String) :
    PosixMachine CoreCaps (OracleS .fastEval) (Except String String) :=
  (runOverUnixOracle hIo hNet sock (.evalFast deps main (b decl))).map fun
    | .ok (.ok er)   => .ok (toStr er.value)
    | .ok (.error e) => .error (toStr e)
    | .error e       => .error ("TRANSPORT_ERR: " ++ toStr e)

private def mkConfigWitnessSrc (profMod : String) : String :=
  String.intercalate "\n" [
    "import LojitaSys.Lean4d.NixConfig",
    s!"import {profMod}",
    "namespace Gen.Lean4dRebuildCheck",
    "open LojitaSys.Lean4d.NixConfig",
    s!"def checkedCfg : Lean4dNixConfig := {profMod}.config",
    s!"theorem checkedValid : checkedCfg.validate = .ok () := {profMod}.config_valid",
    "def renderedCfg : String := renderLean4dNixConfig checkedCfg",
    "end Gen.Lean4dRebuildCheck",
    ""
  ]

private def mkEvictWitnessSrc (profMod : String) : String :=
  String.intercalate "\n" [
    "import LojitaSys.Resource.ElementSpec",
    s!"import {profMod}",
    "namespace Gen.Lean4dEvictCheck",
    "open LojitaSys.Resource.ElementSpec",
    s!"def witness \{α : Type} : EvictStrategy α := @{profMod}.evictStrategy α",
    "end Gen.Lean4dEvictCheck",
    ""
  ]

private def mkGenMainSrc (profMod evictName : String) : String :=
  String.intercalate "\n" [
    "import LojitaDaemonNext.EntryNext",
    s!"import {profMod}",
    "",
    "def main (args : List String) : IO UInt32 :=",
    "  LojitaDaemonNext.EntryNext.runMain",
    s!"    (some (\"{evictName}\", @{profMod}.evictStrategy LojitaDaemonNext.Kernel.Snapshot))",
    "    args",
    ""
  ]

private def rebuildEnv (tmpDir : String) : List (Bytes × Bytes) :=
  let lp := tmpDir ++ ":" ++ baseBuildDir ++ ":" ++ wsRoot ++ "/.lake/build/lib/lean:" ++ tcRoot ++ "/lib/lean"
  let pathVal := tcRoot ++ "/bin:/root/.elan/bin:/usr/local/sbin:/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin"
  [ (b "LEAN_SYSROOT", b tcRoot),
    (b "LEAN_PATH", b lp),
    (b "PATH", b pathVal),
    (b "LC_ALL", b "C.UTF-8"),
    (b "LANG", b "C.UTF-8") ]

private def linkCustomGenerationMach (genDir profMod profSrc evictName : String) :=
  let finalBin := joinP genDir "lojita-lean4d"
  (PosixMachine.ofFree clockNsFree).bind fun ns =>
    let tmpDir := joinP genDir (".tmp-rebuild-" ++ toString ns)
    let profLean := joinP tmpDir (modToRelPath profMod "lean")
    let profOlean := joinP tmpDir (modToRelPath profMod "olean")
    let profC := joinP tmpDir "gen_profile.c"
    let profO := joinP tmpDir "gen_profile.o"
    let mainLean := joinP tmpDir "GenMain.lean"
    let mainOlean := joinP tmpDir "GenMain.olean"
    let mainC := joinP tmpDir "gen_main.c"
    let mainO := joinP tmpDir "gen_main.o"
    let tmpBin := finalBin ++ ".tmp." ++ toString ns
    let env := rebuildEnv tmpDir
    let baseObjs := baseDaemonObjTags.map fun tag => b (joinP baseBuildDir (tag ++ ".o"))
    let cleanupFree : FreeSys CoreCaps Unit := do
      let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none (b profC) false))).toSys hFs
      let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none (b profO) false))).toSys hFs
      let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none (b mainC) false))).toSys hFs
      let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none (b mainO) false))).toSys hFs
      let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none (b mainLean) false))).toSys hFs
      let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none (b mainOlean) false))).toSys hFs
      let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none (b profLean) false))).toSys hFs
      let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none (b profOlean) false))).toSys hFs
      pure ()
    (PosixMachine.ofFree (A := Unit) do
      mkdirAllFree (parentDirOf profLean)
      mkdirAllFree tmpDir
    ).bind fun () =>
    (writeFileTrunc hIo hFs (b profLean) (b profSrc) 0o644).bind fun _ =>
    (writeFileTrunc hIo hFs (b mainLean) (b (mkGenMainSrc profMod evictName)) 0o644).bind fun _ =>
    (writeOut (b s!"[nixos-rebuild] lean {profMod} + GenMain (reusing 15 cached base .o)\n")).bind fun () =>
    (runCmdBoundedMachine leanBin [b "-R", b tmpDir, b "-o", b profOlean, b "-c", b profC, b profLean]
      (some (b wsRoot)) env 120000).bind fun r1 =>
      eitherMach <|
        match r1 with
        | .ok (0, _) =>
          .inr <|
            (runCmdBoundedMachine leanBin [b "-R", b tmpDir, b "-o", b mainOlean, b "-c", b mainC, b mainLean]
              (some (b wsRoot)) env 120000).bind fun r2 =>
              eitherMach <|
                match r2 with
                | .ok (0, _) =>
                  .inr <|
                    let ccFlags (cF oF : String) :=
                      [b "-O2", b "-I", b (tcRoot ++ "/include"), b "-ffp-contract=off", b "-fPIC", b "-c", b cF, b "-o", b oF]
                    (runCmdBoundedMachine ccBin (ccFlags profC profO) (some (b wsRoot)) env 120000).bind fun r3 =>
                      eitherMach <|
                        match r3 with
                        | .ok (0, _) =>
                          .inr <|
                            (runCmdBoundedMachine ccBin (ccFlags mainC mainO) (some (b wsRoot)) env 120000).bind fun r4 =>
                              eitherMach <|
                                match r4 with
                                | .ok (0, _) =>
                                  .inr <|
                                    let linkArgs :=
                                      [b "-o", b tmpBin] ++ baseObjs ++ [b profO, b mainO] ++
                                      [ b "-L", b (wsRoot ++ "/.lake/build/lib"),
                                        b "-L", b (wsRoot ++ "/.lake/build/lib/lean"),
                                        b "-Wl,--start-group",
                                        b "-llojita_Lojita", b "-llojita_LojitaCtx", b "-lposix_host", b "-leval_guard", b "-ltree_cas",
                                        b "-Wl,--end-group",
                                        b "-lcrypto", b "-rdynamic" ]
                                    (runCmdBoundedMachine leancBin linkArgs (some (b wsRoot)) env 180000).bind fun r5 =>
                                      PosixMachine.ofFree (A := Except String Unit) do
                                        cleanupFree
                                        match r5 with
                                        | .ok (0, _) =>
                                          match ← FreeSys.call (PolyOp.mutate (.graph (.rename none (b tmpBin) none (b finalBin) false false))).toSys hFs with
                                          | .ok () => return .ok ()
                                          | _      => return .error s!"RENAME_FAILED: {finalBin}"
                                        | .ok (rc, out) =>
                                          let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none (b tmpBin) false))).toSys hFs
                                          return .error s!"LEANC_LINK_FAILED(rc={rc}): {toStr out}"
                                        | .error e =>
                                          let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none (b tmpBin) false))).toSys hFs
                                          return .error s!"LEANC_LINK_ERR: {toStr e}"
                                | .ok (rc, out) => .inl (PosixMachine.ofFree (do cleanupFree; return .error s!"CC_MAIN_FAILED(rc={rc}): {toStr out}"))
                                | .error e      => .inl (PosixMachine.ofFree (do cleanupFree; return .error s!"CC_MAIN_ERR: {toStr e}"))
                        | .ok (rc, out) => .inl (PosixMachine.ofFree (do cleanupFree; return .error s!"CC_PROFILE_FAILED(rc={rc}): {toStr out}"))
                        | .error e      => .inl (PosixMachine.ofFree (do cleanupFree; return .error s!"CC_PROFILE_ERR: {toStr e}"))
                | .ok (rc, out) => .inl (PosixMachine.ofFree (do cleanupFree; return .error s!"LEAN_MAIN_FAILED(rc={rc}): {toStr out}"))
                | .error e      => .inl (PosixMachine.ofFree (do cleanupFree; return .error s!"LEAN_MAIN_ERR: {toStr e}"))
        | .ok (rc, out) => .inl (PosixMachine.ofFree (do cleanupFree; return .error s!"LEAN_PROFILE_FAILED(rc={rc}): {toStr out}"))
        | .error e      => .inl (PosixMachine.ofFree (do cleanupFree; return .error s!"LEAN_PROFILE_ERR: {toStr e}"))

private def copyBaseBinaryMach (genDir : String) :=
  let srcBin := wsRoot ++ "/.lojita/lojita-lean4d"
  let finalBin := joinP genDir "lojita-lean4d"
  (PosixMachine.ofFree clockNsFree).bind fun ns =>
    let tmpBin := finalBin ++ ".tmp." ++ toString ns
    (copyFileStreamMachine (b srcBin) (b tmpBin) 0o755).bind fun cRes =>
      PosixMachine.ofFree (A := Except String Unit) do
        match cRes with
        | .error e =>
          let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none (b tmpBin) false))).toSys hFs
          return .error s!"COPY_BASE_BIN_FAILED: {reprStr e}"
        | .ok () =>
          let _ ← FreeSys.call (PolyOp.setAttr (.chmod (.atPath none (b tmpBin)) 0o755)).toSys hFs
          match ← FreeSys.call (PolyOp.mutate (.graph (.rename none (b tmpBin) none (b finalBin) false false))).toSys hFs with
          | .ok () => return .ok ()
          | _      =>
            let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none (b tmpBin) false))).toSys hFs
            return .error s!"RENAME_BASE_BIN_FAILED: {finalBin}"

private def buildOrActivateMach (sock : Bytes) (profPath genRoot : String) (doActivate : Bool) :=
  (readFileAll hIo hFs (b profPath)).bind fun pRead =>
    eitherMach <|
      match pRead with
      | .err _ | .wouldBlock _ =>
        .inl ((writeErr (b s!"ERR_READ_PROFILE: {profPath}\n")).map fun () => (1 : UInt32))
      | .ok profBytes =>
        let profSrc := toStr profBytes
        match extractStableSlotFromSource profSrc with
        | none =>
          .inl ((writeErr (b s!"ERR_PROFILE_NAMESPACE: missing top-level `namespace <Mod>` in {profPath}\n")).map fun () => (1 : UInt32))
        | some profMod =>
          .inr <|
            readBaseDepsMach.bind fun bdRes =>
              eitherMach <|
                match bdRes with
                | .error e => .inl ((writeErr (b s!"ERR_BASE_DEPS: {e}\n")).map fun () => (1 : UInt32))
                | .ok baseDeps =>
                  .inr <|
                    -- Step 1: Verify Profile.lean on live lojita-lean4d
                    (checkModOracle sock baseDeps (.inline profBytes)).bind fun chk1 =>
                      eitherMach <|
                        match chk1 with
                        | .error e =>
                          .inl ((writeErr (b s!"ERR_PROFILE_REJECTED ({profMod}):\n{e}\n")).map fun () => (1 : UInt32))
                        | .ok profSnap =>
                          let witnessSrc := mkConfigWitnessSrc profMod
                          let allDeps := baseDeps ++ [.inline profBytes]
                          .inr <|
                            -- Step 2: Verify `config : Lean4dNixConfig` & `config_valid : config.validate = .ok ()`
                            (checkModOracle sock allDeps (.inline (b witnessSrc))).bind fun chk2 =>
                              eitherMach <|
                                match chk2 with
                                | .error e =>
                                  .inl ((writeErr (b s!"ERR_CONFIG_PROOF_FAILED ({profMod}.config / config_valid):\n{e}\n")).map fun () => (1 : UInt32))
                                | .ok _ =>
                                  .inr <|
                                    -- Step 3: Materialize rendered `lean4d.conf` via live `evalFast`
                                    (evalFastOracle sock allDeps (.inline (b witnessSrc)) "Gen.Lean4dRebuildCheck.renderedCfg").bind fun evRes =>
                                      eitherMach <|
                                        match evRes with
                                        | .error e =>
                                          .inl ((writeErr (b s!"ERR_EVAL_CONFIG_FAILED:\n{e}\n")).map fun () => (1 : UInt32))
                                        | .ok rawLit =>
                                          match unescapeLeanStr rawLit with
                                          | none =>
                                            .inl ((writeErr (b s!"ERR_UNESCAPE_CONFIG: {rawLit}\n")).map fun () => (1 : UInt32))
                                          | some renderedConf =>
                                            let cfg := parseLean4dNixConfig renderedConf defaultLean4dConfig
                                            match cfg.validate with
                                            | .error ve =>
                                              .inl ((writeErr (b s!"ERR_CONFIG_INVALID: {ve}\n")).map fun () => (1 : UInt32))
                                            | .ok () =>
                                              let evictCheck :=
                                                PosixMachine.doneOr (A := Except String Unit) <|
                                                  match cfg.evictPolicy.customName? with
                                                  | none => .inl (.ok ())
                                                  | some _ =>
                                                    .inr <|
                                                      (checkModOracle sock allDeps (.inline (b (mkEvictWitnessSrc profMod)))).map fun
                                                        | .ok _    => .ok ()
                                                        | .error e => .error e
                                              .inr <|
                                                evictCheck.bind fun evChkRes =>
                                                  eitherMach <|
                                                    match evChkRes with
                                                    | .error e =>
                                                      .inl ((writeErr (b s!"ERR_CUSTOM_EVICT_PROOF_FAILED ({profMod}.evictStrategy):\n{e}\n")).map fun () => (1 : UInt32))
                                                    | .ok () =>
                                                      let genPreimage :=
                                                        "LOJITA_LEAN4D_NIXGEN_V2|" ++ profMod ++ "|" ++ profSrc ++ "|" ++ renderedConf
                                                      let genHash := sha256Hex genPreimage.toUTF8.data.toList
                                                      let genDir := joinP genRoot genHash
                                                      let binPath := joinP genDir "lojita-lean4d"
                                                      let confPath := joinP genDir "lean4d.conf"
                                                      let srcPath := joinP genDir "Profile.lean"
                                                      let metaPath := joinP genDir "meta.txt"
                                                      let metaTxt := String.intercalate "\n" [
                                                        s!"gen={genHash}",
                                                        s!"profile_mod={profMod}",
                                                        s!"profile_snap={profSnap}",
                                                        s!"evict_policy={cfg.evictPolicy.toString}",
                                                        s!"slim={cfg.slim.count}x{cfg.slim.budget.memBytes / (1024 * 1024)}MiB",
                                                        s!"heavy={cfg.heavy.count}x{cfg.heavy.budget.memBytes / (1024 * 1024)}MiB",
                                                        s!"pool_mib={cfg.poolCap.memBytes / (1024 * 1024)}",
                                                        ""
                                                      ]
                                                      .inr <|
                                                        (PosixMachine.ofFree (A := Bool) do
                                                          mkdirAllFree genDir
                                                          let hasB ← fileExistsFree binPath
                                                          let hasC ← fileExistsFree confPath
                                                          return hasB && hasC
                                                        ).bind fun cachedHit =>
                                                          let buildBin :=
                                                            eitherMach <|
                                                              if cachedHit then
                                                                .inl (pmPure (.ok ()))
                                                              else
                                                                .inr <|
                                                                  eitherMach <|
                                                                    match cfg.evictPolicy.customName? with
                                                                    | some evName => .inl (linkCustomGenerationMach genDir profMod profSrc evName)
                                                                    | none        => .inr (copyBaseBinaryMach genDir)
                                                          buildBin.bind fun bRes =>
                                                            eitherMach <|
                                                              match bRes with
                                                              | .error e =>
                                                                .inl ((writeErr (b s!"ERR_REBUILD_LINK: {e}\n")).map fun () => (1 : UInt32))
                                                              | .ok () =>
                                                                .inr <|
                                                                  (writeFileTrunc hIo hFs (b srcPath) profBytes 0o644).bind fun _ =>
                                                                  (writeFileTrunc hIo hFs (b confPath) (b renderedConf) 0o644).bind fun _ =>
                                                                  (writeFileTrunc hIo hFs (b metaPath) (b metaTxt) 0o644).bind fun _ =>
                                                                  (PosixMachine.ofFree (A := Bool) do
                                                                    if !doActivate then return true
                                                                    let curLink := joinP genRoot "current"
                                                                    let lkgLink := joinP genRoot "last-known-good"
                                                                    match ← readlinkOptFree curLink with
                                                                    | some prevTgt =>
                                                                      if prevTgt != genHash then
                                                                        let _ ← atomicSymlinkFree prevTgt lkgLink
                                                                        pure ()
                                                                    | none =>
                                                                      let _ ← atomicSymlinkFree genHash lkgLink
                                                                      pure ()
                                                                    atomicSymlinkFree genHash curLink
                                                                  ).bind fun okAct =>
                                                                    if okAct then
                                                                      let tag := if doActivate then "OK_GEN_ACTIVATED" else "OK_GEN_BUILT"
                                                                      let hitTag := if cachedHit then "cache=hit" else "cache=rebuilt"
                                                                      (writeOut (b s!"{tag} gen={genHash} {hitTag} mod={profMod} snap={profSnap.take 12} evict={cfg.evictPolicy.toString} bin={binPath} conf={confPath}\n")).map fun () => (0 : UInt32)
                                                                    else
                                                                      (writeErr (b s!"ERR_ACTIVATE_SYMLINK: {genRoot}/current\n")).map fun () => (1 : UInt32)

private def cmdRollbackMach (genRoot : String) :=
  let curLink := joinP genRoot "current"
  let lkgLink := joinP genRoot "last-known-good"
  (PosixMachine.ofFree (A := Option String × Bool) do
    match ← readlinkOptFree lkgLink with
    | none => return (none, false)
    | some lkgTgt =>
      let ok ← atomicSymlinkFree lkgTgt curLink
      return (some lkgTgt, ok)
  ).bind fun (tgt?, ok) =>
    match tgt?, ok with
    | some tgt, true => (writeOut (b s!"OK_ROLLBACK current={tgt} bin={joinP (joinP genRoot tgt) "lojita-lean4d"} conf={joinP (joinP genRoot tgt) "lean4d.conf"}\n")).map fun () => (0 : UInt32)
    | none, _        => (writeErr (b s!"ERR_ROLLBACK: missing last-known-good in {genRoot}\n")).map fun () => (1 : UInt32)
    | _, false       => (writeErr (b s!"ERR_ROLLBACK: failed swapping {curLink}\n")).map fun () => (1 : UInt32)

private def cmdListGensMach (genRoot : String) :=
  (PosixMachine.ofFree (A := Option String × Option String) do
    let cur ← readlinkOptFree (joinP genRoot "current")
    let lkg ← readlinkOptFree (joinP genRoot "last-known-good")
    return (cur, lkg)
  ).bind fun (cur?, lkg?) =>
  (readDir hIo hFs (b genRoot)).bind fun dRes =>
    let names : List String := match dRes with
      | .ok es => (es.map fun (e : DirEntry) => toStr e.name).filter fun n =>
          n != "." && n != ".." && n != "current" && n != "last-known-good" && !n.startsWith ".tmp-"
      | _ => []
    let lines := names.map fun n =>
      let curTag := if cur? == some n then " [current]" else ""
      let lkgTag := if lkg? == some n then " [last-known-good]" else ""
      s!"  {n}{curTag}{lkgTag}"
    let hdr := s!"GENERATIONS root={genRoot} current={cur?.getD "none"} last_known_good={lkg?.getD "none"}\n"
    let body := if lines.isEmpty then "  (empty)\n" else String.intercalate "\n" lines ++ "\n"
    (writeOut (b (hdr ++ body))).map fun () => (0 : UInt32)

private def cmdShowGenMach (genName genRoot : String) :=
  let metaPath := joinP (joinP genRoot genName) "meta.txt"
  let confPath := joinP (joinP genRoot genName) "lean4d.conf"
  (readFileAll hIo hFs (b metaPath)).bind fun mRes =>
  (readFileAll hIo hFs (b confPath)).bind fun cRes =>
    match mRes, cRes with
    | .ok mb, .ok cb =>
      (writeOut (b "# --- generation meta ---\n" ++ mb ++ b "\n# --- materialized lean4d.conf ---\n" ++ cb)).map fun () => (0 : UInt32)
    | _, .ok cb =>
      (writeOut cb).map fun () => (0 : UInt32)
    | _, _ =>
      (writeErr (b s!"ERR_SHOW_GEN: not found: {confPath}\n")).map fun () => (1 : UInt32)

private def usageStr : String :=
  String.intercalate "\n" [
    "Usage: lojita-lean4d-rebuild <cmd> [args...]",
    "  build    <Profile.lean> [genRoot]   Verify Lean 4 profile+proofs, materialize lean4d.conf & compile generation binary",
    "  activate <Profile.lean> [genRoot]   Build + atomically activate current generation (preserving last-known-good)",
    "  rollback [genRoot]                  Atomically rollback current -> last-known-good (binary + config + source)",
    "  list-gens [genRoot]                 List stored content-addressed NixOS generations",
    "  show-gen [gen|current] [genRoot]    Show generation metadata and materialized lean4d.conf",
    ""
  ]

def app :=
  (PosixMachine.ofFree (A := List String × String × Bytes) do
    let args : List String := match ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv with | .ok xs => xs.map toStr | _ => []
    let cwd : String := match ← FreeSys.call (PolyOp.getAttr .cwd).toSys hFs with | .ok p => toStr p | _ => "."
    let env : List (Bytes × Bytes) := match ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv with | .ok xs => xs | _ => []
    let sock : Bytes :=
      let s := envGet env "LOJITA_KERNEL_SOCK"
      if s.isEmpty then b (wsRoot ++ "/.lojita/lean4d.sock") else s
    return (args, cwd, sock)
  ).bind fun (args, cwd, sock) =>
    eitherMach <|
      match args with
      | "build" :: prof :: rest =>
        .inl (buildOrActivateMach sock (resolveAbsP cwd prof) (resolveAbsP cwd (rest[0]?.getD defaultGenRoot)) false)
      | _ => .inr <| eitherMach <|
        match args with
        | "activate" :: prof :: rest =>
          .inl (buildOrActivateMach sock (resolveAbsP cwd prof) (resolveAbsP cwd (rest[0]?.getD defaultGenRoot)) true)
        | _ => .inr <| eitherMach <|
          match args with
          | "rollback" :: rest =>
            .inl (cmdRollbackMach (resolveAbsP cwd (rest[0]?.getD defaultGenRoot)))
          | _ => .inr <| eitherMach <|
            match args with
            | "list-gens" :: rest =>
              .inl (cmdListGensMach (resolveAbsP cwd (rest[0]?.getD defaultGenRoot)))
            | _ => .inr <| eitherMach <|
              match args with
              | "show-gen" :: rest =>
                let genName := rest[0]?.getD "current"
                let genRoot := resolveAbsP cwd (rest[1]?.getD defaultGenRoot)
                .inl (cmdShowGenMach genName genRoot)
              | _ => .inr ((writeErr (b usageStr)).map fun () => (2 : UInt32))

end LojitaSys.Lean4d.Lean4dRebuildMain

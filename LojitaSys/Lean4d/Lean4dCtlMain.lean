import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import LojitaCtx.Oracle.PosixFunctor
import LojitaSys.Lean4d.NixConfig

namespace LojitaSys.Lean4d.Lean4dCtlMain
open LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Io.FsLib LojitaCtx.Oracle
open LojitaSys.Lean4d.NixConfig

private theorem hIo    : .fdIoCap ∈ CoreCaps := .head _
private theorem hFs    : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
private theorem hClock : .clockCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
private theorem hEnv   : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

private def b (s : String) : Bytes := s.toUTF8.data.toList
private def toStr (bs : Bytes) : String := String.fromUTF8Lossy bs.toByteArray

private def writeOut (s : String) :=
  (writeAll hIo { fd := 1, remaining := b s }).map fun _ => ()

private def writeErr (s : String) :=
  (writeAll hIo { fd := 2, remaining := b s }).map fun _ => ()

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

private def readlinkOptFree (p : String) : FreeSys CoreCaps (Option String) := do
  match ← FreeSys.call (PolyOp.getAttr (.readlink none (b p))).toSys hFs with
  | .ok target => return some (toStr target)
  | _          => return none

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

private def defaultGenRoot : String := ".lojita/generations"

private def commitGenerationMach (genRoot : String) (cfg : Lean4dNixConfig) :=
  match cfg.validate with
  | .error e =>
    eitherMach <| .inl ((writeErr s!"ERR_CONFIG_INVALID: {e}\n").map fun () => (1 : UInt32))
  | .ok () =>
    let normCfg := cfg.normalized
    let hash := generationHash normCfg
    let rendered := renderLean4dNixConfig normCfg
    let genDir := joinP genRoot hash
    let confPath := joinP genDir "lean4d.conf"
    let curLink := joinP genRoot "current"
    let lkgLink := joinP genRoot "last-known-good"
    eitherMach <| .inr <|
      (PosixMachine.ofFree (A := Option String) do
        mkdirAllFree genDir
        readlinkOptFree curLink
      ).bind fun prevCur? =>
        (writeFileTrunc hIo hFs (b confPath) (b rendered) 0o644).bind fun wRes =>
          eitherMach <|
            match wRes with
            | .ok () =>
              .inl <|
                (PosixMachine.ofFree (A := Bool) do
                  match prevCur? with
                  | some prevTarget =>
                    if prevTarget != hash then
                      let _ ← atomicSymlinkFree prevTarget lkgLink
                      pure ()
                  | none =>
                    let _ ← atomicSymlinkFree hash lkgLink
                    pure ()
                  atomicSymlinkFree hash curLink
                ).bind fun okSwap =>
                  if okSwap then
                    (writeOut s!"OK_GEN_ACTIVATED gen={hash} path={confPath} evict={normCfg.evictPolicy.toString} slim={normCfg.slim.count}x{normCfg.slim.budget.memBytes / (1024 * 1024)}MiB heavy={normCfg.heavy.count}x{normCfg.heavy.budget.memBytes / (1024 * 1024)}MiB\n").map fun () => (0 : UInt32)
                  else
                    (writeErr s!"ERR_SYMLINK_SWAP: failed activating {curLink} -> {hash}\n").map fun () => (1 : UInt32)
            | _ =>
              .inr ((writeErr s!"ERR_WRITE_GEN: failed writing {confPath}\n").map fun () => (1 : UInt32))

private def cmdInitDefaultMach (genRoot : String) :=
  commitGenerationMach genRoot defaultLean4dConfig

private def cmdApplyConfMach (confPath genRoot : String) :=
  (readFileAll hIo hFs (b confPath)).bind fun r =>
    eitherMach <|
      match r with
      | .ok bs =>
        let cfg := parseLean4dNixConfig (toStr bs) defaultLean4dConfig
        .inl (commitGenerationMach genRoot cfg)
      | _ =>
        .inr ((writeErr s!"ERR_READ_CONF: {confPath}\n").map fun () => (1 : UInt32))

private def cmdValidateMach (confPath : String) :=
  (readFileAll hIo hFs (b confPath)).bind fun r =>
    eitherMach <|
      match r with
      | .ok bs =>
        let cfg := parseLean4dNixConfig (toStr bs) defaultLean4dConfig
        match cfg.validate with
        | .ok () =>
          let hash := generationHash cfg
          .inl ((writeOut s!"OK_VALID gen={hash} slim={cfg.slim.count}x{cfg.slim.budget.memBytes / (1024 * 1024)}MiB heavy={cfg.heavy.count}x{cfg.heavy.budget.memBytes / (1024 * 1024)}MiB pool={cfg.poolCap.memBytes / (1024 * 1024)}MiB evict={cfg.evictPolicy.toString}\n").map fun () => (0 : UInt32))
        | .error e =>
          .inl ((writeErr s!"ERR_INVALID: {e}\n").map fun () => (1 : UInt32))
      | _ =>
        .inr ((writeErr s!"ERR_READ_CONF: {confPath}\n").map fun () => (1 : UInt32))

private def cmdShowConfigMach (confPath : String) :=
  (readFileAll hIo hFs (b confPath)).bind fun r =>
    eitherMach <|
      match r with
      | .ok bs =>
        let cfg := parseLean4dNixConfig (toStr bs) defaultLean4dConfig
        let hash := generationHash cfg
        .inl ((writeOut (s!"# generation_sha256={hash}\n" ++ renderLean4dNixConfig cfg)).map fun () => (0 : UInt32))
      | _ =>
        .inr ((writeErr s!"ERR_READ_CONF: {confPath}\n").map fun () => (1 : UInt32))

private def cmdRollbackMach (genRoot : String) :=
  let curLink := joinP genRoot "current"
  let lkgLink := joinP genRoot "last-known-good"
  (PosixMachine.ofFree (A := Option String × Bool) do
    match ← readlinkOptFree lkgLink with
    | none => return (none, false)
    | some lkgTarget =>
      let ok ← atomicSymlinkFree lkgTarget curLink
      return (some lkgTarget, ok)
  ).bind fun (tgt?, ok) =>
    match tgt?, ok with
    | some tgt, true =>
      (writeOut s!"OK_ROLLBACK current={tgt}\n").map fun () => (0 : UInt32)
    | none, _ =>
      (writeErr s!"ERR_ROLLBACK: no last-known-good symlink in {genRoot}\n").map fun () => (1 : UInt32)
    | _, false =>
      (writeErr s!"ERR_ROLLBACK: failed swapping {curLink}\n").map fun () => (1 : UInt32)

private def cmdListGensMach (genRoot : String) :=
  (PosixMachine.ofFree (A := Option String × Option String) do
    let cur ← readlinkOptFree (joinP genRoot "current")
    let lkg ← readlinkOptFree (joinP genRoot "last-known-good")
    return (cur, lkg)
  ).bind fun (cur?, lkg?) =>
  (readDir hIo hFs (b genRoot)).bind fun dRes =>
    let names : List String := match dRes with
      | .ok es => (es.map fun e => toStr e.name).filter fun n =>
          n != "." && n != ".." && n != "current" && n != "last-known-good"
      | _ => []
    let lines := names.map fun n =>
      let curTag := if cur? == some n then " [current]" else ""
      let lkgTag := if lkg? == some n then " [last-known-good]" else ""
      s!"  {n}{curTag}{lkgTag}"
    let hdr := s!"GENERATIONS root={genRoot} current={cur?.getD "none"} last_known_good={lkg?.getD "none"}\n"
    let body := if lines.isEmpty then "  (empty)\n" else String.intercalate "\n" lines ++ "\n"
    (writeOut (hdr ++ body)).map fun () => (0 : UInt32)

private def usageStr : String :=
  String.intercalate "\n" [
    "Usage: lojita-lean4d-ctl <cmd> [args...]",
    "  init-default [genRoot]             Create & activate default 7 Slim + 1 Heavy = 160 GiB Nix generation",
    "  apply-conf   <confPath> [genRoot]  Validate, hash, store, and atomically activate a Nix generation",
    "  validate     <confPath>            Validate BudgetVec conservation & 3-tier memory monotonicity",
    "  show-config  [confPath]            Show canonical normalized config (defaults to current generation)",
    "  rollback     [genRoot]             Atomically rollback current -> last-known-good",
    "  list-gens    [genRoot]             List all stored content-addressed Nix generations",
    ""
  ]

def app :=
  (PosixMachine.ofFree (A := List String) do
    match ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv with
    | .ok xs => return xs.map toStr
    | _      => return []
  ).bind fun args =>
    eitherMach <|
      match args with
      | "init-default" :: rest => .inl (cmdInitDefaultMach (rest[0]?.getD defaultGenRoot))
      | _ => .inr <| eitherMach <|
        match args with
        | "apply-conf" :: confPath :: rest => .inl (cmdApplyConfMach confPath (rest[0]?.getD defaultGenRoot))
        | _ => .inr <| eitherMach <|
          match args with
          | "validate" :: confPath :: _ => .inl (cmdValidateMach confPath)
          | _ => .inr <| eitherMach <|
            match args with
            | "show-config" :: rest =>
              .inl (cmdShowConfigMach (rest[0]?.getD (joinP (joinP defaultGenRoot "current") "lean4d.conf")))
            | _ => .inr <| eitherMach <|
              match args with
              | "rollback" :: rest => .inl (cmdRollbackMach (rest[0]?.getD defaultGenRoot))
              | _ => .inr <| eitherMach <|
                match args with
                | "list-gens" :: rest => .inl (cmdListGensMach (rest[0]?.getD defaultGenRoot))
                | _ => .inr ((writeErr usageStr).map fun () => (2 : UInt32))

end LojitaSys.Lean4d.Lean4dCtlMain

import LojitaCtx.Io.Buf
import LojitaCtx.Oracle.PosixFunctor
import Ownership.PosixFunctor
import LojitaOrch.Spec
import LojitaOrch.PosixFunctor

namespace LojitaOrch.BenchRunnerMain
open LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle
open Ownership.PosixFunctor LojitaOrch.Spec LojitaOrch.PosixFunctor

/-
# 纯 Lean 4 冻结 IO Benchmark Runner 静态 ELF（`LojitaOrch.BenchRunnerMain`）

100% Dogfooding：零 Python、零 Bash、零 `IO.*`、零 `sorry`/`partial`/`fuel`：
1. 读取任务清单文件（每行 `<task_id>\t<node_dir>\t<spec_path>\t<prompt_path>\t<timeout_ms>`）；
2. 直接调用 `verifyModuleMachine`（经 `.lojita/kerneld.sock`）核验每道官方 `Spec.lean`；
3. 直接调用 `raceBranchesMachine` 以 `adapters/codex` 静态 ELF 跑每道题，通过单调时钟统计耗时并打印结果；
4. 全部通过返回退出码 `0`，否则返回 `1`。
-/

structure BenchItem where
  taskId     : Bytes
  nodeDir    : Bytes
  specPath   : Bytes
  promptPath : Bytes
  timeoutMs  : Nat

private def parseManifest (raw : Bytes) : List BenchItem :=
  (splitByte 10 raw).filterMap fun line =>
    let t := trim line
    match t with
    | []      => none
    | 35 :: _ => none -- '#'
    | _ =>
      match splitByte 9 t with -- '\t'
      | [tid, nd, sp, pr, tm] =>
        some {
          taskId     := trim tid
          nodeDir    := trim nd
          specPath   := trim sp
          promptPath := trim pr
          timeoutMs  := (parseNat tm).getD 480000
        }
      | [tid, nd, sp, pr] =>
        some {
          taskId     := trim tid
          nodeDir    := trim nd
          specPath   := trim sp
          promptPath := trim pr
          timeoutMs  := 480000
        }
      | _ => none

private def clockMsFree : FreeSys CoreCaps Nat := do
  let r : Ret Nat ← FreeSys.call (PolyOp.getAttr (.clock false)).toSys hClock
  match r with
  | .ok ns => return ns / 1000000
  | _      => return 0

private def fmtElapsed (ms : Nat) : Bytes :=
  natBytes (ms / 1000) ++ [46] ++ natBytes ((ms % 1000) / 100) ++ asciiBytes "s"

private def runOneItemMachine (cwd orchBin kernelLean backend : Bytes)
    (cfg : NodeConfig) (it : BenchItem) :=
  let nodeAbs   := resolveAbs cwd it.nodeDir
  let specAbs   := resolveAbs cwd it.specPath
  let promptAbs := resolveAbs cwd it.promptPath
  (PosixMachine.ofFree (ensureNodeDirsFree nodeAbs)).bind fun _ =>
    (verifyModuleMachine cfg.kernelSock [kernelLean] specAbs).bind fun sRes =>
      eitherMachine <|
        match sRes with
        | .error e =>
          .inl <|
            let line := asciiBytes "[SPEC_FAIL] " ++ it.taskId ++ asciiBytes " | " ++ e ++ [10]
            (writeStdoutMachine line).map fun () => false
        | .ok _ =>
          .inr <|
            (PosixMachine.ofFree clockMsFree).bind fun t0 =>
              let br : BranchSpec := {
                name       := it.taskId
                role       := asciiBytes "solve"
                kind       := asciiBytes "persist"
                dir        := nodeAbs
                mode       := asciiBytes "fresh"
                backend    := backend
                promptFile := promptAbs
              }
              (raceBranchesMachine cwd orchBin nodeAbs cfg it.taskId [] [kernelLean, specAbs]
                (some it.timeoutMs) [br]).bind fun out =>
                (PosixMachine.ofFree clockMsFree).bind fun t1 =>
                  let dt := if t1 >= t0 then t1 - t0 else 0
                  let (ok, line) :=
                    match out with
                    | .wonSolved _ mSeal ses =>
                      (true,
                       asciiBytes "[PASS] " ++ it.taskId ++ asciiBytes " (" ++ fmtElapsed dt ++
                       asciiBytes ") mod=" ++ mSeal.modName ++ asciiBytes " snap=" ++ mSeal.snapHash ++
                       asciiBytes " session=" ++ ses ++ [10])
                    | .wonRefuted _ rSeal ses =>
                      (false,
                       asciiBytes "[REFUTED] " ++ it.taskId ++ asciiBytes " (" ++ fmtElapsed dt ++
                       asciiBytes ") mod=" ++ rSeal.modName ++ asciiBytes " session=" ++ ses ++ [10])
                    | .blocked rKey _ =>
                      (false,
                       asciiBytes "[BLOCKED] " ++ it.taskId ++ asciiBytes " key=" ++ rKey ++ [10])
                    | .timeout d =>
                      (false,
                       asciiBytes "[TIMEOUT] " ++ it.taskId ++ asciiBytes " (" ++ fmtElapsed dt ++
                       asciiBytes ") " ++ d ++ [10])
                    | .failed d =>
                      (false,
                       asciiBytes "[FAIL] " ++ it.taskId ++ asciiBytes " (" ++ fmtElapsed dt ++
                       asciiBytes ") " ++ d ++ [10])
                  (writeStdoutMachine line).map fun () => ok

def app :=
  (PosixMachine.ofFree (A := Bytes × List Bytes) do
    let cwdRes : Ret Bytes ← FreeSys.call (PolyOp.getAttr .cwd).toSys hFs
    let cwd : Bytes := match cwdRes with | .ok p => p | _ => asciiBytes "."
    let argsRes : Ret (List Bytes) ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv
    let args : List Bytes := match argsRes with | .ok xs => xs | _ => []
    return (cwd, args)
  ).bind fun (cwd, args) =>
    eitherMachine <|
      match args with
      | manifestArg :: rest =>
        let orchBin := resolveAbs cwd (asciiBytes ".lojita/lojita-orch")
        let kernelLean := resolveAbs cwd (asciiBytes "LojitaKernel/Kernel.lean")
        let backend :=
          match rest with
          | bk :: _ => bk
          | []      => asciiBytes "codex"
        let manifestAbs := resolveAbs cwd manifestArg
        .inr <|
          (loadEffectiveConfigMachine cwd cwd).bind fun cfg =>
            (readFileBytesMachine manifestAbs).bind fun mRes =>
              eitherMachine <|
                match mRes with
                | .error _ =>
                  .inl <|
                    (writeStderrMachine (asciiBytes "ERR: cannot read manifest\n")).map fun () => (2 : UInt32)
                | .ok raw =>
                  let items := parseManifest raw
                  let total := items.length
                  .inr <|
                    (PosixMachine.loop (items, (0 : Nat)) fun (rem, passed) =>
                      PosixMachine.doneOr (A := (List BenchItem × Nat) ⊕ Nat) <|
                        match rem with
                        | [] => .inl (.inr passed)
                        | it :: tl =>
                          .inr <|
                            (runOneItemMachine cwd orchBin kernelLean backend cfg it).map fun ok =>
                              Sum.inl (tl, if ok then passed + 1 else passed)
                    ).bind fun passed =>
                      let summary :=
                        asciiBytes "SUMMARY: " ++ natBytes passed ++ asciiBytes "/" ++
                        natBytes total ++ asciiBytes " passed\n"
                      (writeStdoutMachine summary).map fun () =>
                        if passed == total && total > 0 then (0 : UInt32) else (1 : UInt32)
      | [] =>
        .inl <|
          (writeStderrMachine (asciiBytes "Usage: lojita-bench-runner <manifest.tsv> [backend]\n")).map
            fun () => (2 : UInt32)

end LojitaOrch.BenchRunnerMain

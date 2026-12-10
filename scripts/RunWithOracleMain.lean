import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Oracle.PosixFunctor

namespace Gen.RunWithOracleMain
open LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle

private def hIo   : .fdIoCap   ∈ CoreCaps := .head _
private def hEnv  : .envCap    ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
private def hProc : .procCap   ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

private def utf8 (s : String) : Bytes := s.toUTF8.data.toList

private def upsertEnv (env : List (Bytes × Bytes)) (k v : Bytes) : List (Bytes × Bytes) :=
  (k, v) :: env.filter (fun p => p.1 != k)

private def runWithOracleFree (env : List (Bytes × Bytes))
    (workDir oracleBin prog : Bytes) (restArgs : List Bytes) : FreeSys CoreCaps UInt32 := do
  let clean := env.filter fun p => p.1 != utf8 "LOJITA_ROLE"
  let fullEnv := upsertEnv (upsertEnv clean (utf8 "LOJITA_WORKSPACE") workDir) (utf8 "LOJITA_REF_ORACLE_BIN") oracleBin
  let spec : SpawnSpec := {
    program         := prog
    argv            := prog :: restArgs
    envOverride     := some fullEnv
    cwd             := some workDir
    fdMap           := [(0, 0), (1, 1), (2, 2)]
    newProcessGroup := false
  }
  match ← FreeSys.call (PolyOp.acquire (.spawnChild spec)).toSys hProc with
  | .ok cfd =>
    let rRes : Ret (Option ChildReap) ← FreeSys.call (PolyOp.observe (.childReap cfd false)).toSys hProc
    let _ ← FreeSys.call (PolyOp.release (.fd cfd)).toSys hIo
    match rRes with
    | .ok (some cr) =>
      match cr.status with
      | .exited c   => return UInt32.ofNat c
      | .signaled s => return UInt32.ofNat (128 + s)
    | _ => return 1
  | _ => return 127

def app :=
  PosixMachine.ofFree (A := UInt32) do
    let aRes : Ret (List Bytes) ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv
    let args := match aRes with | .ok xs => xs | _ => []
    let eRes : Ret (List (Bytes × Bytes)) ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
    let env := match eRes with | .ok xs => xs | _ => []
    match args with
    | workDir :: oracleBin :: prog :: rest => runWithOracleFree env workDir oracleBin prog rest
    | _ => return 2

end Gen.RunWithOracleMain

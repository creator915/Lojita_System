import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Oracle.PosixFunctor

namespace LojitaSys.ProgramBench.DockerWrapMain
open LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle

private def hIo   : .fdIoCap   ∈ CoreCaps := .head _
private def hEnv  : .envCap    ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
private def hProc : .procCap   ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

private def utf8 (s : String) : Bytes := s.toUTF8.data.toList

private def envGet (env : List (Bytes × Bytes)) (k : String) : Bytes :=
  let kb := utf8 k
  match env.find? (fun p => p.1 == kb) with
  | some (_, v) => v
  | none        => []

private def injectMounts (env : List (Bytes × Bytes)) (args : List Bytes) : List Bytes :=
  let tc :=
    let v := envGet env "LOJITA_OPT_TOOLCHAIN"
    if v.isEmpty then utf8 "/root/.elan/toolchains/leanprover--lean4---v4.36.0" else v
  let sdk :=
    let v := envGet env "LOJITA_OPT_SDK"
    if v.isEmpty then utf8 "/root/Documents/Codex/handoffs/CodeTransport-730010e3/lojita-slim-exp/.lojita/pb-opt-lojita/sdk" else v
  match args with
  | sub :: rest =>
    if sub == utf8 "run" then
      sub ::
      utf8 "-v" :: (tc ++ utf8 ":/opt/lojita/toolchain:ro") ::
      utf8 "-v" :: (sdk ++ utf8 ":/opt/lojita/sdk:ro") ::
      rest
    else
      sub :: rest
  | [] => []

def app :=
  PosixMachine.ofFree (A := UInt32) do
    let aRes : Ret (List Bytes) ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv
    let args := match aRes with | .ok xs => xs | _ => []
    let eRes : Ret (List (Bytes × Bytes)) ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
    let env := match eRes with | .ok xs => xs | _ => []
    let dockerBin := utf8 "/usr/bin/docker"
    let effArgs := injectMounts env args
    let spec : SpawnSpec := {
      program         := dockerBin
      argv            := dockerBin :: effArgs
      envOverride     := none
      cwd             := none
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

end LojitaSys.ProgramBench.DockerWrapMain

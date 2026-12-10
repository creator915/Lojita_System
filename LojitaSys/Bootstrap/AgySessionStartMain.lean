import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Oracle.Spec
import LojitaCtx.Oracle.PosixFunctor
import LojitaSys.Chassis.JsonRpc

namespace LojitaSys.Bootstrap.AgySessionStartMain
open LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle LojitaSys.Chassis.JsonRpc

private def hIo  : .fdIoCap   ∈ CoreCaps := .head _
private def hFs  : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
private def hNet : .netCap    ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.head _)))
private def hEnv : .envCap    ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

private def utf8 (s : String) : Bytes :=
  s.toUTF8.data.toList

private def joinPath (dir name : Bytes) : Bytes :=
  if dir.isEmpty then name
  else if name.head? == some 47 then name
  else if dir.getLast? == some 47 then dir ++ name
  else dir ++ [47] ++ name

private def envGet (env : List (Bytes × Bytes)) (k : String) : Bytes :=
  let kb := utf8 k
  match env.find? (fun p => p.1 == kb) with
  | some (_, v) => v
  | none        => []

private def readSmallFileMachine (path : Bytes) :=
  let openAct : FreeSys CoreCaps (Ret Fd) :=
    FreeSys.call (PolyOp.acquire (.openFile none path { access := .readOnly, cloexec := true } 0)).toSys hFs
  (PosixMachine.ofFree openAct).bind fun oRes =>
    PosixMachine.doneOr (A := Bytes) <|
      match oRes with
      | .ok fd =>
        .inr <|
          (readAll hIo { fd := fd }).bind fun (rRes, _) =>
            PosixMachine.ofFree (A := Bytes) do
              let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
              match rRes with
              | .ok bs => return trimBytes bs
              | _      => return []
      | _ => .inl []

def app :=
  (readAll hIo { fd := 0 }).bind fun _ =>
    (PosixMachine.ofFree (A := Bytes × Bytes) do
      let envRes : Ret (List (Bytes × Bytes)) ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
      let env := match envRes with | .ok xs => xs | _ => []
      let ws :=
        let w := envGet env "LOJITA_WORKSPACE"
        if !w.isEmpty then w
        else utf8 "/root/Documents/Codex/handoffs/CodeTransport-730010e3/lojita-slim-exp"
      let sock :=
        let s := envGet env "LOJITA_KERNEL_SOCK"
        if !s.isEmpty then s else joinPath ws (utf8 ".lojita/kerneld.sock")
      return (ws, sock)
    ).bind fun (ws, sock) =>
      let closureFile := joinPath ws (utf8 ".lojita/agy-host.closure")
      (readSmallFileMachine closureFile).bind fun closureHash =>
        let pingSrc := utf8 "namespace Gen.AgySessionPing\ndef ok : Nat := 1\nend Gen.AgySessionPing\n"
        (runOverUnixOracle hIo hNet sock (.checkModule [] (.inline pingSrc))).bind fun pRes =>
          let statusMsg : Bytes :=
            match pRes with
            | .ok (.ok _) =>
              utf8 "[LojitaSys SessionStart] Resident lojita-kerneld is ONLINE (" ++ sock ++
              utf8 "); active agy_host closure=" ++
              (if closureHash.isEmpty then utf8 "(unrecorded)" else closureHash) ++
              utf8 ". Use MCP `lojita_sys` tools (`agy_list_dir`, `agy_search_text`, `agy_git`, `agy_verify_mod`, `agy_eval_closed`, `agy_assemble`, `lojita_workbench_run`, `agy_ownership_run`, `agy_exe_run`, `agy_prog_run`)."
            | _ =>
              utf8 "[LojitaSys SessionStart WARNING] Resident lojita-kerneld did NOT respond at " ++ sock ++
              utf8 ". Verification and compilation tools require lojita-kerneld to be running."
          let outJson : Bytes :=
            utf8 "{\"injectSteps\":[{\"systemMessage\":{\"systemMessage\":" ++
            jsonStr statusMsg ++ utf8 "}}]}\n"
          (writeAll hIo { fd := 1, remaining := outJson }).map fun _ => (0 : UInt32)

end LojitaSys.Bootstrap.AgySessionStartMain

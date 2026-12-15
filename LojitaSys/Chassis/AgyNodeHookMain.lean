import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Oracle.PosixFunctor
import LojitaSys.Chassis.JsonRpc
import LojitaSys.Chassis.McpLoop

namespace LojitaSys.Chassis.AgyNodeHookMain
open LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle
open LojitaSys.Chassis.JsonRpc LojitaSys.Chassis.McpLoop

private def hIo  : .fdIoCap   ∈ CoreCaps := .head _
private def hFs  : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
private def hEnv : .envCap    ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

private def utf8 (s : String) : Bytes :=
  s.toUTF8.data.toList

private def containsSubstr (needle : Bytes) : Bytes → Bool
  | [] => needle.isEmpty
  | xs@(_ :: tl) => if hasPrefixBytes needle xs then true else containsSubstr needle tl

private def jStr (j : JVal) : Option Bytes :=
  match j with | .str s => some (utf8 s) | _ => none

private def mkAllowJson : Bytes :=
  utf8 "{\"decision\":\"allow\"}\n"

private def mkDenyJson (reason : Bytes) : Bytes :=
  utf8 "{\"decision\":\"deny\",\"reason\":" ++ jsonStr reason ++ utf8 "}\n"

private def isAllowedNodeServer (srv : Bytes) : Bool :=
  srv == utf8 "lojita-node_lojita_sys" || hasPrefixBytes (utf8 "lojita-node_") srv

private def isAllowedSchemaPath (p : Bytes) : Bool :=
  containsSubstr (utf8 "/mcp/lojita-node_lojita_sys/") p ||
  containsSubstr (utf8 "/mcp/lojita-node_") p

private def decidePreToolPayloadBA (raw : ByteArray) : ByteArray :=
  match parseJsonBA raw with
  | none =>
    (mkDenyJson (utf8 "LojitaSys node sandbox: failed to parse PreToolUse JSON payload.")).toByteArray
  | some j =>
    let res : Bytes :=
      match jGet j "toolCall" with
      | none => mkAllowJson
      | some tc =>
        let tName := (jGet tc "name" >>= jStr).getD []
        let args := (jGet tc "args").getD .null
        if tName == utf8 "call_mcp_tool" then
          let srv :=
            match jGet args "ServerName" >>= jStr with
            | some s => s
            | none   => (jGet args "serverName" >>= jStr).getD []
          if isAllowedNodeServer srv then
            mkAllowJson
          else
            mkDenyJson (
              utf8 "Blocked by LojitaSys node sandbox: MCP server `" ++ srv ++
              utf8 "` is not authorized for this node. Call ONLY `lojita-node_lojita_sys` via `call_mcp_tool`.")
        else if tName == utf8 "list_resources" || tName == utf8 "read_resource" then
          let srv :=
            match jGet args "ServerName" >>= jStr with
            | some s => s
            | none   => (jGet args "serverName" >>= jStr).getD []
          if isAllowedNodeServer srv then
            mkAllowJson
          else
            mkDenyJson (utf8 "Blocked by LojitaSys node sandbox: resource access restricted to `lojita-node_lojita_sys`.")
        else if tName == utf8 "read_file" || tName == utf8 "view_file" then
          let p :=
            match jGet args "Path" >>= jStr with
            | some s => s
            | none   =>
              match jGet args "AbsolutePath" >>= jStr with
              | some s => s
              | none   => (jGet args "path" >>= jStr).getD []
          if isAllowedSchemaPath p then
            mkAllowJson
          else
            mkDenyJson (
              utf8 "Blocked by LojitaSys ScopedFs sandbox: built-in file reader is restricted to `mcp/lojita-node_lojita_sys/` tool schemas. Use `call_mcp_tool(ServerName=\"lojita-node_lojita_sys\", ToolName=\"lojita_read_file\", ...)` instead.")
        else if tName == utf8 "finish" then
          mkAllowJson
        else
          mkDenyJson (
            utf8 "Blocked by LojitaSys node sandbox: built-in tool `" ++ tName ++
            utf8 "` is disabled inside Lojita nodes. Use ONLY the MCP tools mounted on server `lojita-node_lojita_sys` via `call_mcp_tool`.")
    res.toByteArray

private def runPreToolMachine :=
  (readAllFdMachineBA hIo 0).bind fun raw? =>
    let out : ByteArray :=
      match raw? with
      | some raw => decidePreToolPayloadBA raw
      | none     => (mkDenyJson (utf8 "LojitaSys node sandbox: stdin read failed.")).toByteArray
    (writeByteArrayMachine hIo 1 out).map fun _ => (0 : UInt32)

private def runSessionStartMachine (promptPath : Bytes) :=
  -- Drain stdin first so hook protocol pipe never sees EPIPE
  (readAllFdMachineBA hIo 0).bind fun _ =>
    (PosixMachine.ofFree (A := Option Fd) do
      let rFlags : OpenFlags := { access := .readOnly, cloexec := true }
      match ← FreeSys.call (PolyOp.acquire (.openFile none promptPath rFlags 0)).toSys hFs with
      | .ok fd => return some fd
      | _      => return none
    ).bind fun fdOpt =>
      eitherMachine <|
        match fdOpt with
        | none =>
          .inl <| (writeByteArrayMachine hIo 1 "{}\n".toUTF8).map fun _ => (0 : UInt32)
        | some fd =>
          .inr <|
            (readAllFdMachineBA hIo fd).bind fun content? =>
              (PosixMachine.ofFree (A := Unit) do
                let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
                pure ()
              ).bind fun () =>
                let out : ByteArray :=
                  match content? with
                  | some content =>
                    if content.size == 0 then "{}\n".toUTF8
                    else
                      (jsonQuoteIntoBA "{\"injectSteps\":[{\"systemMessage\":{\"systemMessage\":".toUTF8 content) ++
                      "}}]}\n".toUTF8
                  | none => "{}\n".toUTF8
                (writeByteArrayMachine hIo 1 out).map fun _ => (0 : UInt32)

def app :=
  (PosixMachine.ofFree (A := List Bytes) do
    let aRes : Ret (List Bytes) ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv
    return match aRes with | .ok xs => xs | _ => []
  ).bind fun args =>
    eitherMachine <|
      match args with
      | cmd :: promptPath :: _ =>
        if cmd == utf8 "session-start" then
          .inl (runSessionStartMachine promptPath)
        else
          .inr runPreToolMachine
      | _ =>
        .inr runPreToolMachine

end LojitaSys.Chassis.AgyNodeHookMain

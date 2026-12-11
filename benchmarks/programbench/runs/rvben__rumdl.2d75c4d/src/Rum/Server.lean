import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.BufferState
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import LojitaCtx.Oracle.PosixFunctor
import Rum.Types
import Rum.Runtime
import Rum.Args
import Rum.Config
import Rum.Engine
import Rum.Convert
namespace Rum.Server
open LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle Rum.Runtime Rum.Types Rum.Convert

def capabilities := "{\"capabilities\":{\"textDocumentSync\":{\"openClose\":true,\"change\":1,\"willSave\":false,\"willSaveWaitUntil\":true,\"save\":{\"includeText\":false}},\"completionProvider\":{\"resolveProvider\":false,\"triggerCharacters\":[\"`\"]},\"codeActionProvider\":{\"codeActionKinds\":[\"quickfix\",\"source.fixAll\",\"source.fixAll.rumdl\"]},\"documentFormattingProvider\":true,\"documentRangeFormattingProvider\":true,\"workspace\":{\"workspaceFolders\":{\"supported\":true,\"changeNotifications\":true}},\"diagnosticProvider\":{\"identifier\":\"rumdl\",\"interFileDependencies\":true,\"workspaceDiagnostics\":false}},\"serverInfo\":{\"name\":\"rumdl\",\"version\":\"0.1.13\"}}"

structure Session where
  ready : Bool := false
  stop : Bool := false
  pending : ByteArray := ByteArray.empty
  docs : Options := []
  deriving Inhabited

def member (v : Value) (k : String) : Value :=
  match v with
  | .obj kv => (kv.lookup k).getD (.atom "null")
  | _ => .atom "null"

def str (v : Value) := match v with | .str s => s | .atom s => s | _ => ""
def q (s : String) := quoteText s true

def frame (body : String) := s!"Content-Length: {body.utf8ByteSize}\r\n\r\n" ++ body

def reply (id data : String) (kind := "result") :=
  frame ("{\"jsonrpc\":\"2.0\",\"" ++ kind ++ "\":" ++ data ++ ",\"id\":" ++ id ++ "}")

def rpcError (id : String) (code : String) (msg : String) (extra := "") :=
  reply id ("{\"code\":" ++ code ++ ",\"message\":" ++ q msg ++ extra ++ "}") "error"

def parseError := rpcError "null" "-32700" "Parse error"
def pos (line col : Nat) :=
  "{\"line\":" ++ toString line ++ ",\"character\":" ++ toString col ++ "}"

def diagnostic (d : Doc) (i : Issue) :=
  let line := d.line i.line
  let first := pos (i.line-1) (i.col-1)
  let stop := pos (i.line-1) (max (i.col-1) line.text.length)
  "{\"range\":{\"start\":" ++ first ++ ",\"end\":" ++ stop ++ "},\"severity\":" ++
    (if i.severity == "error" then "1" else "2") ++ ",\"code\":" ++ q (md i.rule) ++
    ",\"source\":\"rumdl\",\"message\":" ++ q i.msg ++ "}"

def diagnostics (r : Engine.Report) :=
  "[" ++ String.intercalate "," (r.issues.map (diagnostic r.doc)) ++ "]"

def handle (cfg : Config.Data) (ss : Session) (body : String) : Session × String := Id.run do
  let .ok v := parseFlow body false false | return (ss,parseError)
  let method := str (member v "method")
  let args := member v "params"
  let doc := member args "textDocument"
  let uri := str (member doc "uri")
  let id := match member v "id" with | .str s => q s | .atom n => n | _ => "null"
  if method == "exit" then return ({ss with stop := true},"")
  if method == "initialize" then
    if str (member args "capabilities") == "null" then
      return (ss,rpcError id "-32602" "missing field \x60capabilities\x60")
    return ({ss with ready := true},reply id capabilities)
  if id != "null" && method != "shutdown" && !method.startsWith "textDocument/" then
    return (ss,rpcError id "-32601" "Method not found" (",\"data\":" ++ q method))
  if !ss.ready then
    if id == "null" then return (ss,"")
    return (ss,rpcError id "-32002" "Server not initialized")
  if method == "shutdown" then return ({ss with ready := false},reply id "null")
  if method == "textDocument/didClose" then
    return ({ss with docs := ss.docs.filter (·.1 != uri)},"")
  if method == "textDocument/didOpen" || method == "textDocument/didChange" then
    let text := match member args "contentChanges" with
      | .arr changes => str (member (changes.getLastD default) "text")
      | _ => str (member doc "text")
    let docs := (uri,text) :: ss.docs.filter (·.1 != uri)
    let r := Engine.analyze {} cfg [] "" "<stdin>" text false
    let msg := "{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/publishDiagnostics\",\"params\":{\"uri\":" ++
      q uri ++ ",\"diagnostics\":" ++ diagnostics r ++ "}}"
    return ({ss with docs},frame msg)
  if id == "null" then return (ss,"")
  if method == "textDocument/diagnostic" then
    let r := Engine.analyze {} cfg [] "" "<stdin>" (get ss.docs uri) false
    return (ss,reply id ("{\"kind\":\"full\",\"items\":" ++ diagnostics r ++ "}"))
  if ["textDocument/formatting","textDocument/rangeFormatting","textDocument/willSaveWaitUntil"].contains method then
    let src := get ss.docs uri
    let r := Engine.analyze {} cfg [] "" "<stdin>" src true
    if !r.changed then return (ss,reply id "[]")
    let lines := src.splitOn "\n"
    let stop := pos (lines.length-1) (lines.getLastD "").length
    return (ss,reply id ("[{\"range\":{\"start\":" ++ pos 0 0 ++ ",\"end\":" ++ stop ++
      "},\"newText\":" ++ q r.finalDoc.src ++ "}]"))
  if method == "textDocument/codeAction" || method == "textDocument/completion" then return (ss,reply id "[]")
  return (ss,rpcError id "-32601" "Method not found" (",\"data\":" ++ q method))

def consume (cfg : Config.Data) (st : Session) (bs : ByteArray) : Session × String := Id.run do
  let mut s := st
  let mut buf := st.pending ++ bs
  let mut out := ""
  for _ in [:buf.size/4+1] do
    let header := (String.fromUTF8? (buf.extract 0 (min 1024 buf.size))).getD (decode ((buf.data.toList.takeWhile (· < 128))))
    let parts := header.splitOn "\r\n\r\n"
    if parts.length < 2 then break
    let lines := (parts.headD "").splitOn "\r\n"
    let line := (lines.find? (·.toLower.startsWith "content-length:")).getD ""
    let len := (strip (cut line 15)).toNat?.getD 0
    let i := (parts.headD "").utf8ByteSize+4
    if i + len > buf.size then break
    let body := (String.fromUTF8? (buf.extract i (i+len))).getD ""
    buf := buf.extract (i+len) buf.size
    let r := handle cfg s body
    s := r.1
    out := out ++ r.2
    if s.stop then break
  return ({s with pending := buf},out)

def receive (fd : Fd) : FreeSys CoreCaps (Ret ByteArray) :=
  FreeSys.call (PolyOp.observe (.stream fd 65536 none)).toSys hIo

def serve (cfg : Config.Data) (reader writer : Fd) :=
  cycleM ({} : Session) fun st =>
    (PosixMachine.ofFree (receive reader)).bind fun r =>
      let bytes := match r with | .ok bs => bs | _ => ByteArray.empty
      let (s,res) := if bytes.size == 0 then
          ({st with stop := true}, if st.pending.size > 0 then parseError else "")
        else consume cfg st bytes
      (writeAll hIo {fd := writer, remaining := b res}).map fun _ =>
        if s.stop then Sum.inr (0 : UInt32) else Sum.inl s

def hNet : .netCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.head _)))
def socket (port : Nat) : FreeSys CoreCaps (Option Fd) := do
  let .ok fd ← FreeSys.call (PolyOp.acquire (.socket .inet .stream false true)).toSys hNet | return none
  let .ok _ ← FreeSys.call (PolyOp.setAttr (.sockBind fd (.loopback port))).toSys hNet | return none
  let .ok _ ← FreeSys.call (PolyOp.setAttr (.sockListen fd 4)).toSys hNet | return none
  let r ← FreeSys.call (PolyOp.acquire (.accept fd false true)).toSys hNet
  let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
  match r with | .ok client => return some client | _ => return none

def run (port : Option Nat) (cfg : Config.Data) :=
  (PosixMachine.ofFree (match port with | some p => socket p | none => .pure (some 0))).bind fun
    | none => PosixMachine.doneOr (.inl (2 : UInt32))
    | some fd => PosixMachine.doneOr <| .inr <|
      (serve cfg fd (if port.isSome then fd else 1)).bind fun code =>
        PosixMachine.ofFree do
          if port.isSome then
            let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
            pure ()
          return code

end Rum.Server

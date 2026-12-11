import Ag.Types
import Ag.OtherYaml
import Ag.OtherLsp
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
namespace Ag.LspStream

open Ag.Types Ag.OtherYaml Ag.OtherLsp LojitaCtx.Posix

-- A read boundary may bisect any header, body or UTF-8 code point.
inductive Decoder where
  | headers (lineRev : Bytes) (size : Option Nat) (count : Nat) (value : Bool)
  | payload (need : Nat) (rev : Bytes)
  | bad
  deriving Inhabited

def fresh : Decoder := .headers [] none 0 false

structure Inbox where
  decoder : Decoder := fresh
  rev : List String := []

def headerNameChar (c : Char) : Bool :=
  c.isAlphanum || "!#$%&'*+-.^_`|~".toList.contains c

def headerLine (raw : String) (sz : Option Nat) (count : Nat) : Decoder := Id.run do
  let l := if raw.endsWith "\r" then (raw.dropEnd 1).toString else raw
  let key := (l.splitOn ":").headD ""
  if count >= 2 || key.isEmpty || key.length == l.length || !key.toList.all headerNameChar then return .bad
  let value := trim ((l.drop (key.length+1)).toString)
  if value.toList.any (fun c => c.toNat < 32 && c != '\t' || c.toNat == 127) then return .bad
  if key == "Content-Length" then
    let digits := if value.startsWith "+" then (value.drop 1).toString else value
    let some n := digits.toNat? | return .bad
    if n > 18446744073709551615 then return .bad
    return .headers [] (some n) (count+1) false
  if key == "Content-Type" && !((value.splitOn ";").drop 1).any (fun v =>
      ["charset=utf-8","charset=utf8"].contains (trim v)) then return .bad
  return .headers [] sz (count+1) false

def consume (q : Inbox) (x : UInt8) : Inbox :=
  match q.decoder with
  | .bad => q
  | .headers r sz count value =>
    if x != 10 then
      let colon := !value && !r.isEmpty && x == 58
      let ok := if value then x == 13 || x == 9 || (x >= 32 && x != 127)
                else (r.isEmpty && x == 13) || (count < 2 && (colon || headerNameChar (Char.ofNat x.toNat)))
      if !ok || r.head? == some 13 then {q with decoder := .bad}
      else {q with decoder := .headers (x :: r) sz count (value || colon)}
    else if r.isEmpty || r == [13] then
      match sz with
      | some 0 => {q with decoder := fresh}
      | some n => {q with decoder := .payload n []}
      | none => {q with decoder := .bad}
    else
      match String.fromUTF8? r.reverse.toByteArray with
      | none => {q with decoder := .bad}
      | some l => {q with decoder := headerLine l sz count}
  | .payload n r =>
    let bs := x :: r
    if n > 1 then {q with decoder := .payload (n-1) bs}
    else match String.fromUTF8? bs.reverse.toByteArray with
      | some s => {decoder := fresh, rev := trim s :: q.rev}
      | none => {q with decoder := .bad}

def receive (q : Inbox) (bs : Bytes) : Inbox := bs.foldl consume q

theorem receive_append (q : Inbox) (a b : Bytes) :
    receive q (a ++ b) = receive (receive q a) b := List.foldl_append

def broken (d : Decoder) (eof : Bool) : Bool :=
  match d with
  | .bad => true
  | .headers [] none 0 false => false
  | _ => eof

inductive Phase where | freshClient | ready | shut deriving BEq, Inhabited

structure Server where
  phase : Phase := .freshClient
  nextId : Nat := 0
  docs : List (String × String) := []

def result (id val : String) :=
  frame ("{\"jsonrpc\":\"2.0\",\"result\":" ++ val ++ ",\"id\":" ++ id ++ "}")

def notification (method params : String) :=
  frame ("{\"jsonrpc\":\"2.0\",\"method\":" ++ escape method ++ ",\"params\":" ++ params ++ "}")

def logMsg (msg : String) (level : Nat := 3) :=
  notification "window/logMessage" ("{\"message\":" ++ escape msg ++ ",\"type\":" ++ toString level ++ "}")

def reload := logMsg "Starting rule reload..." ++ logMsg "Rules reloaded successfully using CLI logic"

def registration (n : Nat) :=
  frame ("{\"jsonrpc\":\"2.0\",\"method\":\"client/registerCapability\",\"params\":{\"registrations\":[{\"id\":\"ast-grep-config-watcher\",\"method\":\"workspace/didChangeWatchedFiles\",\"registerOptions\":{\"watchers\":[{\"globPattern\":\"**/*.{yml,yaml}\",\"kind\":7}]}}]},\"id\":" ++ toString n ++ "}")

def diagnostics (uri version : String) :=
  notification "textDocument/publishDiagnostics" ("{\"diagnostics\":[],\"uri\":" ++ uri ++ ",\"version\":" ++ version ++ "}")

def supports (uri : String) : Bool :=
  let ext := ((quoted uri).splitOn ".").getLast?.getD ""
  ["js","mjs","cjs","jsx","ts","tsx","mts","cts","py","rs","rb","go","java","cs","c","h","cpp","cc","hpp",
   "css","html","htm","json","yaml","yml","sh","bash","kt","swift","php","lua","scala","dart","ex","exs","hs"].contains ext.toLower

def fld (body key : String) := (rawPairs body).lookup key

def missing (key : String) := "missing field `" ++ key ++ "`"

def badType (s what : String) := "invalid type: " ++ jsonType s ++ ", expected " ++ what

def structErr (s name : String) : Option String :=
  if s.startsWith "{" then none else some (badType s ("struct " ++ name))

def stringErr (s : String) : Option String :=
  if s.startsWith "\"" then none else some (badType s "a string")

def arrayErr (s : String) : Option String :=
  if s.startsWith "[" then none else some (badType s "a sequence")

def arrayValues (s : String) : List String :=
  let inner := trim ((s.drop 1).dropEnd 1).toString
  if s.startsWith "[" && !inner.isEmpty then (pieces ',' inner).map trim else []

def uriErr (s : String) : Option String := Id.run do
  if let some e := stringErr s then return some e
  let cs := (quoted s).toList
  let n := if cs.head?.any Char.isAlpha then
      (cs.takeWhile (fun c => c.isAlphanum || ['+','-','.'].contains c)).length else 0
  if n == 0 || cs[n]? != some ':' then return some ("unexpected character at index " ++ toString n)
  return none

def memberErr (s key : String) (f : String → Option String) : Option String :=
  match fld s key with | none => some (missing key) | some v => f v

def numberErr (s kind : String) (lo hi : Int) : Option String :=
  match s.toInt? with
  | none => some (badType s kind)
  | some n => if n < lo || n > hi then some ("invalid value: " ++ jsonType s ++ ", expected " ++ kind) else none

def u32Err (s : String) := numberErr s "u32" 0 4294967295
def i32Err (s : String) := numberErr s "i32" (-2147483648) 2147483647

def posErr (s : String) := structErr s "Position" <|> memberErr s "line" u32Err <|> memberErr s "character" u32Err

def rangeErr (s : String) := structErr s "Range" <|> memberErr s "start" posErr <|> memberErr s "end" posErr

def docItemErr (s : String) := structErr s "TextDocumentItem" <|> memberErr s "uri" uriErr <|>
  memberErr s "languageId" stringErr <|> memberErr s "version" i32Err <|> memberErr s "text" stringErr

def docIdErr (s : String) := structErr s "TextDocumentIdentifier" <|> memberErr s "uri" uriErr

def canonicalStr (v : String) := escape (quoted v)

def notifyClient (s : Server) (m : String) (params : Option String) : Server × String := Id.run do
  let some param := params | return (s,"")
  let p := rawPairs param
  let td := rawPairs ((p.lookup "textDocument").getD "")
  let uri := ((td.lookup "uri").map canonicalStr).getD ""
  let ver := (td.lookup "version").getD "null"
  let d := s.docs.filter (fun e => e.1 != uri)
  if m == "initialized" && param.startsWith "{" then
    return ({s with nextId := s.nextId+1},logMsg "server initialized!" ++ reload ++ registration s.nextId)
  if m == "textDocument/didOpen" && uri.startsWith "\"" && (td.lookup "text").isSome && (td.lookup "languageId").isSome && ver.toInt?.isSome then
    if (docItemErr ((p.lookup "textDocument").getD "")).isSome then return (s,"")
    if !(quoted uri).startsWith "file:" then return (s,logMsg "file opened!")
    let head := logMsg "file opened!" ++ logMsg "Parsing doc." 4
    if !supports uri then return (s,head)
    return ({s with docs := (uri,ver)::d}, head ++ logMsg "Publishing init diagnostics." 4 ++ diagnostics uri ver)
  if m == "textDocument/didChange" && !uri.isEmpty && (p.lookup "contentChanges").isSome then
    let head := logMsg "Parsing changed doc." 4
    let some prev := s.docs.lookup uri | return (s,head)
    let changes := arrayValues ((p.lookup "contentChanges").getD "")
    if changes.isEmpty || ver.toInt?.getD 0 < prev.toInt?.getD 0 then return (s,head)
    return ({s with docs := (uri,ver)::d}, head ++ logMsg "Publishing diagnostics." 4 ++ diagnostics uri ver)
  if m == "textDocument/didClose" && !uri.isEmpty then return ({s with docs := d},logMsg "file closed!")
  if m == "textDocument/didSave" && !uri.isEmpty then return (s,logMsg "file saved!")
  if m == "workspace/didChangeWatchedFiles" && (p.lookup "changes").isSome then
    return (s, logMsg "Configuration files changed, reloading rules..." ++ reload ++
      String.join (s.docs.map fun e => diagnostics e.1 e.2) ++ logMsg "Rules reloaded successfully")
  if m == "workspace/didChangeWorkspaceFolders" && (p.lookup "event").isSome then return (s,logMsg "workspace folders changed!")
  if m == "workspace/didChangeConfiguration" && (p.lookup "settings").isSome then return (s,logMsg "configuration changed!")
  return (s,"")

def isNotice (m : String) :=
  m == "initialized" || m.startsWith "textDocument/did" || m.startsWith "workspace/did" || m == "textDocument/willSave"

def idOk (id : String) := id.startsWith "\"" || id == "null" || id.toInt?.isSome

def handleLive (s : Server) (body : String) : Server × String := Id.run do
  let kv := rawPairs body
  if kv.lookup "jsonrpc" != some "\"2.0\"" then return (s,invalid)
  let some name := kv.lookup "method" | do
    if ((kv.lookup "result").isSome || (kv.lookup "error").isSome) && (kv.lookup "id").isSome then return (s,"")
    return (s,invalid)
  if !name.startsWith "\"" then return (s,invalid)
  let m := quoted name
  let params := kv.lookup "params"
  let some rawId := kv.lookup "id" | do
    if s.phase == .shut then return (s,"")
    return notifyClient s m params
  if !idOk rawId then return (s,invalid)
  let id := if rawId.startsWith "\"" then escape (quoted rawId) else rawId
  if m == "initialize" || m == "$/cancelRequest" || (known m && isNotice m) then return (s,invalid id)
  if m.startsWith "$/" then return (s,"")
  if !known m then return (s,rpcError id "-32601" "Method not found" (some m))
  if s.phase == .shut then return (s,invalid id)
  let badParam := fun msg => rpcError id "-32602" msg
  if m == "shutdown" then
    let out := match params with
      | some p => if p != "null" then badParam ("Unexpected params: " ++ p) else result id "null"
      | none => result id "null"
    return ({s with phase := .shut},out)
  let some p := params | return (s,badParam "Missing params field")
  let fields := rawPairs p
  let shape := match m with
    | "workspace/executeCommand" => "ExecuteCommandParams"
    | "textDocument/hover" => "HoverParams"
    | "textDocument/codeAction" => "CodeActionParams"
    | "textDocument/definition" => "GotoDefinitionParams"
    | "textDocument/completion" => "CompletionParams"
    | "codeAction/resolve" => "CodeAction"
    | _ => ""
  if !shape.isEmpty then
    if let some e := structErr p shape then return (s,badParam e)
  if m == "workspace/executeCommand" then
    if let some a := fields.lookup "arguments" then
      if let some e := arrayErr a then return (s,badParam e)
    if let some e := memberErr p "command" stringErr then return (s,badParam e)
    let cmd := quoted ((fields.lookup "command").getD "")
    if cmd != "ast-grep.applyAllFixes" then
      return (s,result id "null" ++ logMsg ("Unrecognized command: " ++ cmd) 4)
    let start := logMsg ("Running ExecuteCommand " ++ cmd)
    let some arg := (arrayValues ((fields.lookup "arguments").getD "[]")).head? | return (s,result id "null" ++ start)
    let note := match docItemErr arg with
      | some e => logMsg ("JSON deserialization error: " ++ e) 1
      | none => if (s.docs.lookup (canonicalStr ((fld arg "uri").getD ""))).isSome
                then logMsg "No actionable fix" 4 else logMsg "Unsupported file type" 1
    return (s,start ++ note ++ result id "null")
  if m.startsWith "textDocument/" then
    if let some e := memberErr p "textDocument" docIdErr then return (s,badParam e)
  if ["textDocument/hover","textDocument/completion","textDocument/definition",
      "textDocument/typeDefinition","textDocument/declaration","textDocument/implementation"].contains m then
    if let some e := memberErr p "position" posErr then return (s,badParam e)
  if m == "textDocument/hover" then return (s,result id "null" ++ logMsg "Get Hover Notes" 4)
  if m == "textDocument/codeAction" then
    if let some ctx := fields.lookup "context" then
      if let some e := structErr ctx "CodeActionContext" <|> memberErr ctx "diagnostics" arrayErr then return (s,badParam e)
    if let some e := memberErr p "range" rangeErr then return (s,badParam e)
    let some ctx := fields.lookup "context" | return (s,badParam (missing "context"))
    let doc := (fields.lookup "textDocument").getD ""
    let openDoc := (s.docs.lookup (canonicalStr ((fld doc "uri").getD ""))).isSome
    let diags := arrayValues ((fld ctx "diagnostics").getD "[]")
    return (s,result id (if openDoc && !diags.isEmpty then "[]" else "null"))
  if m == "codeAction/resolve" then
    if let some e := memberErr p "title" stringErr then return (s,badParam e)
  return (s,rpcError id "-32601" "Method not found")

def initRequest (body : String) : Bool :=
  let kv := rawPairs body
  kv.lookup "jsonrpc" == some "\"2.0\"" && methodOf (some body) == some "initialize" &&
    ((kv.lookup "id").map idOk).getD false

def literalCapabilities := capabilities.replace "\"codeActionProvider\":true"
  "\"codeActionProvider\":{\"codeActionKinds\":[\"quickfix.ast-grep\",\"source.fixAll.ast-grep\"],\"resolveProvider\":true}"

def initAnswer (id : String) (p : Option String) : Bool × String := Id.run do
  let bad := fun e => (false,rpcError id "-32602" e)
  let params := p.getD ""
  if let some u := fld params "rootUri" then
    if u != "null" then
      if let some e := uriErr u then return bad e
  if let some e := initParamErr p then return bad e
  if let some pid := fld params "processId" then
    if pid != "null" then
      if let some e := u32Err pid then return bad e
  let literal := do
    let caps ← fld params "capabilities"
    let td ← fld caps "textDocument"
    let ca ← fld td "codeAction"
    fld ca "codeActionLiteralSupport"
  let some support := literal | return (true,result id capabilities)
  if support == "null" then return (true,result id capabilities)
  let kindErr := fun v => memberErr v "valueSet" arrayErr
  if let some e := memberErr support "codeActionKind" kindErr then return bad e
  return (true,result id literalCapabilities)

-- Requests already in the input queue when initialize is dispatched see the
-- pre-init state. Only a subsequent turn (not a subsequent line) sees ready.
def dispatch (s : Server) (q : Inbox) (eof : Bool) : Server × String × Bool := Id.run do
  let msgs := q.rev.reverse
  let beforeExit := msgs.takeWhile (fun b => methodOf (some b) != some "exit")
  let exitSeen := beforeExit.length < msgs.length
  let stop := eof || exitSeen || broken q.decoder eof
  if s.phase == .freshClient then
    let mut busy := false
    let mut started := false
    let mut out := ""
    for b in beforeExit do
      if !syntaxOk 128 b then return (s,out ++ parseError,true)
      if initRequest b then
        let rawId := (fld b "id").getD "null"
        let id := if rawId.startsWith "\"" then canonicalStr rawId else rawId
        if busy then out := out ++ invalid id
        else if exitSeen then out := out ++ rpcError id "-32800" "Canceled"
        else
          let (ok,reply) := initAnswer id (fld b "params")
          started := ok
          out := out ++ reply
        busy := true
      else out := out ++ (Ag.OtherLsp.run (frame b)).out
    if !exitSeen && broken q.decoder eof then out := out ++ parseError
    return (if started then {s with phase := .ready} else s, out, stop)
  let mut state := s
  let mut out := ""
  for b in beforeExit do
    if !syntaxOk 128 b then return (state,out ++ parseError,true)
    let (state',more) := handleLive state b
    state := state'
    out := out ++ more
  if !exitSeen && broken q.decoder eof then out := out ++ parseError
  return (state,out,stop)

structure State where
  inbox : Inbox := {}
  checkReady : Bool := false
  queuedReads : Nat := 0
  server : Server := {}
  pending : ByteArray := ByteArray.empty
  stop : Bool := false

def flushTurn (s : State) (eof : Bool) : State :=
  let (server,out,stop) := dispatch s.server s.inbox eof
  { inbox := {decoder := s.inbox.decoder}, server, pending := out.toUTF8, stop }

-- The read chunk size is not a protocol batch boundary. After at least one
-- complete pre-init message, poll without waiting for bytes already queued.
-- Bound lookahead under an uninterrupted producer so a writer is not starved.
def advance (s : State) (bs : ByteArray) : State :=
  let inbox := receive s.inbox bs.data.toList
  let s := {s with inbox, checkReady := false}
  if bs.isEmpty || broken inbox.decoder false then flushTurn s bs.isEmpty
  else if inbox.rev.isEmpty then s
  else if s.server.phase == .freshClient && s.queuedReads < 16 then
    {s with checkReady := true, queuedReads := s.queuedReads+1}
  else flushTurn s false

def hIo : .fdIoCap ∈ CoreCaps := .head _

def waitFd (fd events : Nat) (s : State) : FreeSys CoreCaps (State ⊕ Reply) := do
  let r ← FreeSys.call (PolyOp.await (.poll [{fd, events}] none false)).toSys hIo
  match r with
  | .err .EINTR | .wouldBlock _ | .ok _ => return .inl s
  | .err _ => return .inr {code := 1}

def round (s : State) : FreeSys CoreCaps (State ⊕ Reply) := do
  if !s.pending.isEmpty then
    let r ← FreeSys.call (PolyOp.mutate (.stream 1 s.pending none)).toSys hIo
    match r with
    | .ok n =>
      let n : Nat := n
      if n == 0 || n > s.pending.size then return .inr {code := 1}
      return .inl {s with pending := s.pending.extract n s.pending.size}
    | .err .EINTR => return .inl s
    | .err .EAGAIN | .wouldBlock _ => waitFd 1 4 s
    | .err _ => return .inr {code := 1}
  else if s.stop then return .inr {}
  else if s.checkReady then
    let p ← FreeSys.call (PolyOp.await (.poll [{fd := 0, events := 1}] (some 0) false)).toSys hIo
    match p with
    | .ok masks =>
      let masks : List Nat := masks
      if masks.any (· != 0) then return .inl {s with checkReady := false}
      else return .inl (flushTurn s false)
    | .err .EINTR => return .inl s
    | _ => return .inl (flushTurn s false)
  else
    let r ← FreeSys.call (PolyOp.observe (.stream 0 65536 none)).toSys hIo
    match r with
    | .ok bs => return .inl (advance s bs)
    | .err .EINTR => return .inl s
    | .err .EAGAIN | .wouldBlock _ => if s.inbox.rev.isEmpty then waitFd 0 1 s else return .inl (flushTurn s false)
    | .err _ => return .inr {code := 1}

def session : PosixMachine CoreCaps State Reply := ⟨{}, round⟩

-- A final reply never duplicates the bytes on stdout, and a pending frame
-- must be written before attempting another read (even if stop is set).
theorem drained_stop (s : State) (empty : s.pending.isEmpty = true) (done_ : s.stop = true) :
    round s = FreeSys.pure (.inr {}) := by simp [round,empty,done_]; rfl

theorem pending_first (s : State) (nonempty : s.pending.isEmpty = false) :
    ∃ k, round s = FreeSys.step (.write 1 s.pending) hIo k := by
  unfold round
  simp only [nonempty,Bool.not_false,ite_true]
  exact ⟨_,rfl⟩

end Ag.LspStream

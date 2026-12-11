import Ag.Types
import Ag.OtherYaml
namespace Ag.OtherLsp

open Ag.Types Ag.OtherYaml

def frame (body : String) := "Content-Length: " ++ toString body.utf8ByteSize ++ "\r\n\r\n" ++ body

def rpcError (id code msg : String) (data : Option String := none) :=
  frame ("{\"jsonrpc\":\"2.0\",\"error\":{\"code\":" ++ code ++ ",\"message\":" ++ escape msg ++
    (data.map (fun s => ",\"data\":" ++ escape s)).getD "" ++ "},\"id\":" ++ id ++ "}")

def invalid (id := "null") := rpcError id "-32600" "Invalid request"
def parseError := rpcError "null" "-32700" "Parse error"

def capabilities := "{\"capabilities\":{\"codeActionProvider\":true,\"executeCommandProvider\":{\"commands\":[\"ast-grep.applyAllFixes\"]},\"hoverProvider\":true,\"textDocumentSync\":1},\"serverInfo\":{\"name\":\"ast-grep language server\"}}"

def rawPairs (s : String) : List (String × String) :=
  if s.startsWith "{" && s.endsWith "}" then
    (pieces ',' (((s.drop 1).dropEnd 1).toString)).filterMap fun fld => do
      let parts := pieces ':' fld
      let first ← parts.head?
      let k := trim first
      if !k.startsWith "\"" || !k.endsWith "\"" || parts.length != 2 then none
      else some (quoted k,trim (parts[1]?.getD ""))
  else []

def syntaxOk : Nat → String → Bool
  | 0, _ => false
  | n+1, src =>
    let s := trim src
    if s.startsWith "{" && s.endsWith "}" then
      let inside := trim (((s.drop 1).dropEnd 1).toString)
      let kv := rawPairs s
      inside == "" || (kv.length == (pieces ',' inside).length && kv.all (fun p => syntaxOk n p.2))
    else if s.startsWith "[" && s.endsWith "]" then
      let inside := trim (((s.drop 1).dropEnd 1).toString)
      inside == "" || (pieces ',' inside).all (syntaxOk n)
    else (s.startsWith "\"" && s.endsWith "\"" && s.length >= 2) || s.toInt?.isSome ||
      ["true","false","null"].contains s || (s.contains "." && ((s.replace "." "").toInt?).isSome)

-- Decode the recorded input stream; yield none for a framing failure.
def messages : Nat → String → List (Option String)
  | 0, _ => []
  | fuel+1, s => Id.run do
    if s.isEmpty then return []
    let ls := s.splitOn "\n"
    let hs := ls.takeWhile (fun l => l != "" && l != "\r")
    let some sep := ls[hs.length]? | return [none]
    let headerSz := (hs.map (fun l => l.utf8ByteSize + 1)).sum + sep.utf8ByteSize + 1
    let some h := hs.find? (·.startsWith "Content-Length:") | return [none]
    let some n := (trim ((h.drop 15).toString)).toNat? | return [none]
    if s.utf8ByteSize < headerSz + n then return [none]
    let b := s.toUTF8
    let some body := String.fromUTF8? (b.extract headerSz (headerSz+n)) | return [none]
    let rest := (String.fromUTF8? (b.extract (headerSz+n) b.size)).getD ""
    if n == 0 then return messages fuel rest
    return some (trim body) :: messages fuel rest

def jsonType (s : String) :=
  if s.startsWith "\"" then "string " ++ s else if s.startsWith "{" then "map" else if s.startsWith "[" then "sequence"
  else if s == "true" || s == "false" then "boolean " ++ s else if s == "null" then "null" else "integer `" ++ s ++ "`"

def initParamErr (params : Option String) : Option String := Id.run do
  let some s := params | return some "Missing params field"
  if !s.startsWith "{" then return some ("invalid type: " ++ jsonType s ++ ", expected struct InitializeParams")
  let kv := rawPairs s
  let some c := kv.lookup "capabilities" | return some "missing field `capabilities`"
  if !c.startsWith "{" then return some ("invalid type: " ++ jsonType c ++ ", expected struct ClientCapabilities")
  if let some r := kv.lookup "rootUri" then
    if r != "null" && !(quoted r).contains ":" then return some ("unexpected character at index " ++ toString (quoted r).length)
  return none

def known (m : String) :=
  ["shutdown","initialized","textDocument/didOpen","textDocument/didClose","textDocument/didChange",
   "textDocument/didSave","textDocument/willSave","textDocument/willSaveWaitUntil","textDocument/hover",
   "textDocument/codeAction","textDocument/completion","textDocument/definition","textDocument/declaration",
   "textDocument/typeDefinition","textDocument/references","textDocument/rename","textDocument/prepareRename",
   "textDocument/documentSymbol","textDocument/documentHighlight","textDocument/signatureHelp","textDocument/codeLens",
   "textDocument/formatting","textDocument/rangeFormatting","textDocument/onTypeFormatting","textDocument/documentLink",
   "textDocument/documentColor","textDocument/colorPresentation","textDocument/foldingRange","textDocument/selectionRange",
   "textDocument/implementation","textDocument/semanticTokens/full","textDocument/semanticTokens/range","textDocument/inlayHint",
   "workspace/symbol","workspace/didChangeConfiguration","workspace/didChangeWatchedFiles","workspace/didChangeWorkspaceFolders",
   "workspace/executeCommand","codeAction/resolve","completionItem/resolve","codeLens/resolve","documentLink/resolve"].contains m

def methodOf (s : Option String) :=
  ((rawPairs (s.getD "")).lookup "method").map quoted

def run (stdin : String) : Reply := Id.run do
  let msgs := messages (stdin.length + 1) stdin
  let live := msgs.takeWhile (fun s => methodOf s != some "exit")
  let cancel := live.length < msgs.length
  let mut out := ""
  let mut started := false
  for body in live do
    let some body := body | return {out := out ++ parseError}
    if !syntaxOk 128 body then return {out := out ++ parseError}
    let kv := rawPairs body
    if kv.lookup "jsonrpc" != some "\"2.0\"" then
      out := out ++ invalid
      continue
    let some method := kv.lookup "method" | do
      if ((kv.lookup "result").isNone && (kv.lookup "error").isNone) || (kv.lookup "id").isNone then out := out ++ invalid
      continue
    if !method.startsWith "\"" then out := out ++ invalid; continue
    let m := quoted method
    let some rawId := kv.lookup "id" | continue
    let id := if rawId.startsWith "\"" then escape (quoted rawId) else rawId
    if !(rawId.startsWith "\"" || id == "null" || id.toInt?.isSome) then out := out ++ invalid; continue
    if m == "initialize" then
      if started then out := out ++ invalid id
      else if cancel then out := out ++ rpcError id "-32800" "Canceled"
      else if let some err := initParamErr (kv.lookup "params") then out := out ++ rpcError id "-32602" err
      else out := out ++ frame ("{\"jsonrpc\":\"2.0\",\"result\":" ++ capabilities ++ ",\"id\":" ++ id ++ "}")
      started := true
    else if m == "$/cancelRequest" then out := out ++ invalid id
    else if m.startsWith "$/" then continue
    else if known m then out := out ++ rpcError id "-32002" "Server not initialized"
    else out := out ++ rpcError id "-32601" "Method not found" (some m)
  return { out }

end Ag.OtherLsp

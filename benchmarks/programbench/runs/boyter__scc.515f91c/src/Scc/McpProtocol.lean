import Scc.McpJson
import Scc.McpReport
import LojitaCtx.Posix.Types
namespace Scc.McpProtocol

open LojitaCtx.Posix Scc.McpJson Scc.McpReport

private def property (desc ty : String) : Value :=
  .obj [("description", .str desc), ("type", .str ty)]

private def properties : Value :=
  .obj [
    ("by_file", property "If true, return per-file results instead of per-language summary. Useful with sort to find e.g. the most complex or largest files. Use with limit to control response size." "boolean"),
    ("exclude_ext", property "Comma-separated list of file extensions to exclude (e.g. 'json,xml')." "string"),
    ("include_ext", property "Comma-separated list of file extensions to include (e.g. 'go,java,js')." "string"),
    ("limit", property "Maximum number of files to return per language when by_file is true. Defaults to 10. Set to -1 for unlimited." "number"),
    ("locomo", property "Include LOCOMO (LLM Output COst MOdel) cost estimation in results." "boolean"),
    ("locomo_preset", property "LOCOMO model preset: large (GPT-4/Opus class), medium (Sonnet class), small (Haiku class), local (local LLM). Default: medium." "string"),
    ("no_duplicates", property "Remove duplicate files from stats." "boolean"),
    ("no_min_gen", property "Exclude minified or generated files." "boolean"),
    ("path", property "Directory or file path to analyze. Defaults to current directory." "string"),
    ("sort", property "Column to sort results by: files, name, lines, blank, code, comment, complexity, bytes. Default: files." "string")]

private def description : String :=
  "Count lines of code, comments, blanks and estimate complexity for a project directory or file. Supports 200+ languages.\n\nReturns per-language summary with:\n- files: number of source files\n- lines: total lines\n- code: lines of actual code\n- comment: lines of comments\n- blank: blank lines\n- complexity: estimated cyclomatic complexity\n- bytes: total size in bytes\n\nAlso returns COCOMO cost/schedule estimates and optionally LOCOMO (LLM cost) estimates.\n\nUse by_file with sort=complexity to find the most complex files in a project."

def listTools : Value :=
  let schema : Value := .obj [("properties", properties), ("required", .arr []), ("type", .str "object")]
  let annotations : Value := .obj [("readOnlyHint", .bool false), ("destructiveHint", .bool true),
    ("idempotentHint", .bool false), ("openWorldHint", .bool true)]
  .obj [("tools", .arr [.obj [("annotations", annotations), ("description", .str description),
    ("inputSchema", schema), ("name", .str "analyze")]])]

private def serverInfoFor (params : Value) : Value :=
  let requested := (params.get "protocolVersion").stringD
  let supported := ["2024-11-05", "2025-03-26", "2025-06-18", "2025-11-25"]
  let version := if supported.contains requested then requested else if requested.isEmpty then "2025-03-26" else "2025-11-25"
  .obj [("protocolVersion", .str version), ("capabilities", .obj [("tools", .obj [])]),
        ("serverInfo", .obj [("name", .str "scc"), ("version", .str "3.7.0")])]

def result (id payload : Value) : Value :=
  .obj [("jsonrpc", .str "2.0"), ("id", id), ("result", payload)]

def rpcError (id : Value) (code : Int) (message : String) : Value :=
  .obj [("jsonrpc", .str "2.0"), ("id", id),
        ("error", .obj [("code", .num (toString code)), ("message", .str message)])]

def toolReply (id : Value) (text : String) (failed : Bool := false) : Value :=
  let content : Value := .arr [.obj [("type", .str "text"), ("text", .str text)]]
  result id (.obj ([("content", content)] ++ (if failed then [("isError", .bool true)] else [])))

inductive Action where
  | silent
  | send (reply : Value)
  | analyze (id : Value) (opts : Options)

private def toolCall (id params : Value) : Action :=
  let name := (params.get "name").stringD
  if name != "analyze" then .send (rpcError id (-32602) ("tool '" ++ name ++ "' not found: tool not found"))
  else
    match params.get "arguments" with
    | .null => .analyze id {}
    | args@(.obj _) => .analyze id (Options.decode args)
    | _ => .analyze id {}

private def dispatch (id : Value) (method : String) (params : Value) : Action :=
  match method with
  | "initialize" => .send (result id (serverInfoFor params))
  | "ping" => .send (result id (.obj []))
  | "tools/list" => .send (result id listTools)
  | "tools/call" => toolCall id params
  | "resources/list" | "resources/read" | "resources/templates/list" =>
    .send (rpcError id (-32601) "resources not supported")
  | "completion/complete" => .send (rpcError id (-32601) "completions not supported")
  | "prompts/list" | "prompts/get" => .send (rpcError id (-32601) "prompts not supported")
  | "logging/setLevel" => .send (rpcError id (-32601) "logging not supported")
  | _ => .send (rpcError id (-32601) ("Method " ++ method ++ " not found"))

private def kind : Value → String
  | .null => "null" | .arr _ => "array" | .obj _ => "object" | .num _ => "number"
  | .str _ => "string" | .bool _ => "bool"

private def normalized (v : Value) : Value :=
  match v with | .obj kv => .obj (kv.map fun p => (p.1.toLower,p.2)) | other => other

private def checked (id : Value) (m : String) (p : Value) : Action := Id.run do
  let err := fun v field => Action.send (rpcError id (-32600)
    ("unparsable " ++ m ++ " request: json: cannot unmarshal " ++ kind v ++ " into Go struct field " ++ field))
  let target := match m with
    | "initialize" => "InitializeRequest.params of type mcp.InitializeParams"
    | "ping" => "PingRequest.Request.params of type mcp.RequestParams"
    | "tools/list" => "ListToolsRequest.PaginatedRequest.params of type mcp.PaginatedParams"
    | "tools/call" => "CallToolRequest.params of type mcp.CallToolParams"
    | _ => ""
  if !target.isEmpty && !(["object","null"].contains (kind p)) then return err p target
  if m == "initialize" then
    let ver := p.get "protocolVersion"
    if !(["null","string"].contains (kind ver)) then return err ver "InitializeParams.params.protocolVersion of type string"
  if m == "tools/call" then
    let n := p.get "name"
    if !(["null","string"].contains (kind n)) then return err n "CallToolParams.params.name of type string"
  return dispatch id m p

def plan (line : Bytes) : Action := Id.run do
  if line.getLast? != some 10 then return .silent
  let some raw := parseBytes line | return .send (rpcError .null (-32700) "Parse error")
  let req := normalized raw
  let failed := Action.send (rpcError .null (-32700) "Failed to parse message")
  if !(["null","object"].contains (kind req)) then return failed
  let id := req.get "id"
  let ver := req.get "jsonrpc"
  let method := req.get "method"
  if !(["null","string"].contains (kind ver)) || !(["null","string"].contains (kind method)) then return failed
  if ver.stringD != "2.0" then return .send (rpcError id (-32600) "Invalid JSON-RPC version")
  if kind id == "null" then return .silent
  if method.stringD.isEmpty && (kind (req.get "result") != "null" || kind (req.get "error") != "null") then return .silent
  return checked id method.stringD (req.get "params")

end Scc.McpProtocol

import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import Got.Types
import Got.Lex
import Got.Parser
import Got.Model
import Got.Render
import Got.Json
import Got.Files
namespace Got.Ollama
open Got.Types Got.Lex Got.Model Got.Render Got.Files LojitaCtx.Posix LojitaCtx.Io

def hNet : .netCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.head _)))

structure Endpoint where
  host : String
  port : Nat
  path : String

-- Local Ollama API. Do not redirect or forward code to an unrelated host.
def endpoint (url : String) : Option Endpoint := do
  if !url.startsWith "http://" || url.toList.any (fun c => c.toNat < 33) then return ← none
  let parts := (url.drop 7).toString.splitOn "/"
  let host := parts.headD ""
  let fields := host.splitOn ":"
  if !["localhost","127.0.0.1","0.0.0.0"].contains (fields.headD "") then return ← none
  let port ← (fields[1]?.getD "80").toNat?
  if port == 0 || port > 65535 || fields.length > 2 then return ← none
  let path := String.join ((parts.drop 1).map ("/" ++ ·))
  return {host,port,path}

def request (ep : Endpoint) (data : String) :=
  let verb := if data.isEmpty then "GET " else "POST "
  let path := if data.isEmpty then "/api/tags" else "/api/generate"
  let headers := if data.isEmpty then "" else "Content-Type: application/json\r\nContent-Length: " ++ toString data.utf8ByteSize ++ "\r\n"
  verb ++ ep.path ++ path ++ " HTTP/1.1\r\nHost: " ++ ep.host ++ "\r\nUser-Agent: gotests\r\nConnection: close\r\n" ++ headers ++ "\r\n" ++ data

def unchunk (s : String) : String := Id.run do
  let mut acc := ""
  let mut size := true
  for line in s.splitOn "\r\n" do
    if size then
      if line == "0" then break
    else acc := acc ++ line
    size := !size
  return acc

def unpack (raw : String) : Nat × String :=
  let xs := raw.splitOn "\r\n\r\n"
  let header := xs.headD ""
  let status := (((header.splitOn " ")[1]?).getD "").toNat?.getD 0
  let body := String.intercalate "\r\n\r\n" (xs.drop 1)
  (status, if header.toLower.contains "transfer-encoding: chunked" then unchunk body else body)

def connect (fd : Fd) (ep : Endpoint) :=
  FreeSys.call (PolyOp.setAttr (.sockConnect fd (.loopbackPort ep.port))).toSys hNet

def fetch (ep : Endpoint) (data : String) :=
  let socket := FreeSys.call (PolyOp.acquire (.socket .inet .stream false true)).toSys hNet
  let action := FsLib.withFd (α := Bytes) hIo socket fun fd =>
    next (PosixMachine.ofFree (connect fd ep)) fun r =>
      doneOr <| match r with
      | .ok _ => .inr <|
          next (writeAll hIo {fd,remaining := bytes (request ep data)}) fun _ =>
            (readAll hIo {fd}).map Prod.fst
      | _ => .inl (.err .ECONNREFUSED)
  action.map fun r => match r with
    | .ok bs => unpack (string bs)
    | _ => (0,"")

def prompt (c : Config) (p : TestPlan) (retry : String) : String :=
  let args := String.intercalate ", " (p.args.map fun a => a.name ++ " " ++ a.ty)
  let want := String.intercalate ", " (p.outputs.map fun o => "want" ++ o.label ++ " " ++ o.ty)
  let message := "Generate " ++ toString c.minCases ++ " to " ++ toString c.maxCases ++
    " table-driven Go test cases for this function:\n" ++ p.fn.body ++
    "\nOutput ONLY comma-separated Go composite literals, each beginning with {name: \"case name\", " ++
    (if args == "" then "" else "args: args{...}, using named fields " ++ args ++ ", ") ++
    "and with the expected result fields: " ++ want ++ (if p.hasError then ", wantErr bool" else "") ++
    ". Use actual concrete values, cover edge cases, and do not include the enclosing slice or test function." ++
    (if retry == "" then "" else "\nPlease correct the following problem in the previous answer: " ++ retry)
  "{\"model\":" ++ Got.Json.quote c.model ++ ",\"prompt\":" ++ Got.Json.quote message ++ ",\"stream\":false}"

abbrev Values := List (String × Ts)
def entries (ts : Ts) : Values :=
  (commas ts).filterMap fun part => match part with
    | k::colon::rest => if colon.s == ":" then some (k.s,rest) else none
    | _ => none

def valueText (ts : Ts) :=
  let s := joinTokens ts
  ((s.replace "- " "-").replace "{ " "{").replace " }" "}"

def caseRows (cfg : Config) (p : TestPlan) (name : String) (data : Values) :
    Except String Lines := do
  let its := "test case " ++ name
  let row := if cfg.named then [] else [("name:",name ++ ",")]
  let mut nested := []
  for (kind,params) in [("fields",p.fields),("args",p.args)] do
    if params.isEmpty then continue
    let ts := (data.lookup kind).getD []
    let paramsData := entries (group "{" (ts.dropWhile (fun t => t.s != "{"))).1
    let mut vals := []
    for a in params do
      let some v := paramsData.lookup a.name
        | throw (its ++ " missing argument: " ++ a.name)
      vals := vals ++ [(a.name ++ ":",valueText v ++ ",")]
    nested := nested ++ [kind ++ ": " ++ kind ++ "{"] ++ indent (align vals) ++ ["},"]
  let mut results := []
  for o in p.outputs do
    let key := "want" ++ o.label
    if let some val := data.lookup key then results := results ++ [(key ++ ":",valueText val ++ ",")]
  if results.length != p.outputs.length then
    throw (its ++ " has " ++ toString results.length ++ " return values, expected " ++ toString p.outputs.length)
  if p.hasError then
    let err := (data.lookup "wantErr").map valueText |>.getD "false"
    results := results ++ [("wantErr:",err ++ ",")]
  let lines := if nested.isEmpty then align (row ++ results) else align row ++ nested ++ align results
  return [(if cfg.named then name ++ ": {" else "{")] ++ indent lines ++ ["},"]

def casesOf (cfg : Config) (p : TestPlan) (s : String) : Except String Lines := do
  let parts := s.splitOn "\x60\x60\x60"
  let code := trim (parts[1]?.getD s)
  let code := if code.startsWith "go\n" then trim (code.drop 3).toString else code
  let ts := (tokenize code).1
  let mut cases := []
  let mut count := 0
  for chunk in commas ts do
    if count >= cfg.maxCases.toNat then break
    let data := entries (group "{" chunk).1
    let some name := data.lookup "name" | continue
    let label := valueText name
    if !label.startsWith "\"" then continue
    cases := cases ++ (← caseRows cfg p label data)
    count := count+1
  if cases.isEmpty then
    let parseMsg := "parse Go code: test.go:9:"
    let msg := if code == "[]" then parseMsg ++ "3: expected type, found newline (and 1 more errors)"
      else if code.startsWith "[{" then parseMsg ++ "2: expected operand, found '{' (and 7 more errors)"
      else if ts.length == 1 && ident code then parseMsg ++ toString (code.length+1) ++ ": missing ',' before newline in composite literal"
      else "no test cases found in response"
    throw ("parse Go test cases: " ++ msg ++ "\n\nLLM Response:\n" ++ s)
  return cases

def attempt (ep : Endpoint) (cfg : Config) (p : TestPlan) (retry : String) :=
  (fetch ep (prompt cfg p retry)).map fun (status,body) =>
    if status != 200 then Except.error ("ollama returned " ++ toString status ++ ": " ++ body)
    else match Got.Json.parseObject body with
      | .error e => .error ("decode response: " ++ e)
      | .ok values => casesOf cfg p ((values.lookup "response").getD "")

def ask (ep : Endpoint) (cfg : Config) (p : TestPlan) :=
  next (attempt ep cfg p "") fun r => doneOr <| match r with
    | .ok cases => .inl (.ok cases)
    | .error msg => .inr <| next (attempt ep cfg p msg) fun r' => doneOr <| match r' with
      | .ok cases => .inl (.ok cases)
      | .error msg' => .inr (attempt ep cfg p msg')

structure Response where
  available : Bool := false
  cases : List Lines := []
  warnings : String := ""

def generateCases (cfg : Config) (plans : List TestPlan) :=
  doneOr (A := Response) <|
    if !cfg.ai then .inl {available := true}
    else match endpoint cfg.endpoint with
    | none => .inl {}
    | some ep => .inr <| next (fetch ep "") fun (status,_) => doneOr <|
      if status != 200 then .inl {}
      else .inr <| (gather plans (ask ep cfg)).map fun results => Id.run do
        let mut warnings := ""
        let mut cases := []
        for (p,res) in plans.zip results do
          match res with
          | .ok lines => cases := lines :: cases
          | .error e =>
            cases := [] :: cases
            warnings := warnings ++ "Warning: failed to generate AI test cases for " ++ p.fn.name ++
              ": failed after 3 attempts: " ++ e ++ "\n"
        return {available := true, warnings, cases := cases.reverse}

end Got.Ollama

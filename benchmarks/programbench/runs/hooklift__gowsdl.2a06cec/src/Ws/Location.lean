import Ws.Cli
namespace Ws.Location

def scheme (s : String) : String :=
  match s.splitOn ":" with
  | h :: _ :: _ =>
    if h.toList.head?.any Char.isAlpha && h.toList.all (fun c => c.isAlphanum || "+.-".contains c)
    then h.toLower else ""
  | _ => ""

def normalize (s : String) :=
  let proto := scheme s
  if proto.isEmpty then s else
    let t := (s.drop (proto.length + 1)).toString
    proto ++ ":" ++ if t == "//" then "" else t.replace " " "%20"

def relative (cwd path : String) :=
  if !(scheme path).isEmpty then normalize path
  else if path.startsWith "/" then Ws.Cli.clean path
  else Ws.Cli.join [cwd,path]

structure Url where
  raw : String
  proto : String
  authority : String
  host : String
  port : Nat
  resource : String
  deriving Inhabited

def parse (s : String) : Url :=
  let proto := scheme s
  let start := (s.drop (proto.length+1)).toString
  let path := (start.splitOn "#").headD ""
  let authority := if !path.startsWith "//" then "" else
    String.ofList ((path.toList.drop 2).takeWhile (fun c => c != '/' && c != '?'))
  let rest := (path.drop (authority.length + 2)).toString
  let resource := if rest.startsWith "/" then rest else "/" ++ rest
  let hp := (authority.splitOn "@").getLast?.getD ""
  let parts := hp.splitOn ":"
  let hasPort := parts.length > 1 && !hp.endsWith "]"
  let host := if hasPort then String.intercalate ":" parts.dropLast else hp
  let port := ((parts.getLast?.getD "").toNat?).getD (if proto == "https" then 443 else 80)
  ⟨s,proto,hp,host,if hasPort then port else if proto == "https" then 443 else 80,resource⟩

def resolve (base ref : String) : String :=
  let parent := fun (s : String) => String.intercalate "/" (s.splitOn "/").dropLast
  if !(scheme ref).isEmpty then normalize ref
  else if (scheme base).isEmpty then
    relative (if parent base == "" then "/" else parent base) ref
  else
    let u := parse base
    let path := (u.resource.splitOn "?").headD ""
    let dir := parent path
    let newPath := if ref.startsWith "?" then path ++ ref
      else if ref.isEmpty then u.resource
      else relative (if dir == "" then "/" else dir) ref
    if ref.startsWith "//" then u.proto ++ ":" ++ ref
    else normalize (u.proto ++ "://" ++ u.authority ++ newPath)

def ipv4 (s : String) : Option Nat := do
  let parts := s.splitOn "."
  if parts.length != 4 then return ← none
  let mut v := 0
  for p in parts do
    let n ← p.toNat?
    if n > 255 then return ← none
    v := v * 256 + n
  return v

def Url.tcpName (u : Url) :=
  (if u.host == "localhost" then "[::1]" else u.host) ++ ":" ++ toString u.port

def Url.err (u : Url) (msg : String) :=
  "Get \"" ++ (u.raw.replace "\\" "\\\\").replace "\"" "\\\"" ++ "\": " ++ msg

def Url.check (u : Url) : Option String :=
  if !["http","https"].contains u.proto then
    some (u.err ("unsupported protocol scheme \"" ++ u.proto ++ "\""))
  else if u.authority.isEmpty then some (u.err "http: no Host in request URL")
  else if u.port > 65535 then some (u.err ("dial tcp: address " ++ toString u.port ++ ": invalid port"))
  else if u.raw.toList.any (·.toNat < 32) || u.host.startsWith "-" then
    some (u.err "invalid URL")
  else none

def Url.request (u : Url) :=
  "GET " ++ u.resource ++ " HTTP/1.1\r\nHost: " ++ u.authority ++
  "\r\nUser-Agent: Go-http-client/1.1\r\nAccept-Encoding: gzip\r\n" ++
  (if u.proto == "https" then "Connection: close\r\n" else "") ++ "\r\n"

end Ws.Location

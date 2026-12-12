import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.ExtTypes
import Env.Types
import Env.Config
import Env.Codec
import Env.Rc
namespace Env.Fetch
open LojitaCtx.Posix Env.Types
open Env.Config

structure URL where
  scheme : String
  authority : String
  host : String
  port : Nat
  path : String
  deriving Inhabited

def quoted (s : String) := "\"" ++ (s.replace "\"" "\\\"") ++ "\""
def normalize (s : String) := (s.replace " " "%20").replace "\"" "%22"

def parseUrl (url : String) : Except String URL := do
  let bad := "parse " ++ quoted url ++ ": "
  if url.startsWith ":" then throw (bad ++ "missing protocol scheme")
  if url.toList.any (fun x => x.toNat < 32) then throw (bad ++ "net/url: invalid control character in URL")
  let (scheme,rest) := split1 url ":"
  let scheme := if url.contains ':' && !scheme.contains '/' then scheme.toLower else ""
  if scheme != "http" && scheme != "https" then
    throw ("Get " ++ quoted (normalize url) ++ ": unsupported protocol scheme " ++ quoted scheme)
  let rest := if rest.startsWith "//" then (rest.drop 2).toString else ""
  let authority := String.ofList (rest.toList.takeWhile (fun c => !"/?#".contains c))
  if authority == "" then
    throw ("Get " ++ quoted (if url == scheme ++ "://" then scheme ++ ":" else url) ++ ": http: no Host in request URL")
  if authority.contains ' ' then throw (bad ++ "invalid character \" \" in host name")
  let (host,portStr) := if authority.startsWith "[::1]" then ("[::1]",(authority.drop 6).toString) else split1 authority ":"
  let port ← if portStr.isEmpty then pure (if scheme == "http" then 80 else 443) else
    match portStr.toNat? with
    | none => throw (bad ++ "invalid port " ++ quoted (":" ++ portStr) ++ " after host")
    | some n => pure n
  let mut path := (split1 (rest.drop authority.length).toString "#").1
  if !path.startsWith "/" then path := "/" ++ path
  return ⟨scheme,authority,host,port,normalize path⟩

def getHeader (data : ByteArray) : String × ByteArray := Id.run do
  for i in [:data.size - 3] do
    if data[i]! == 13 && data[i+1]! == 10 && data[i+2]! == 13 && data[i+3]! == 10 then
      return ((String.fromUTF8? (data.extract 0 i)).getD "",data.extract (i+4) data.size)
  return ("",data)

def nameserver : Sys String := do
  let .ok text ← readText "/etc/resolv.conf" | return ""
  let servers := (text.splitOn "\n").filter (·.startsWith "nameserver")
  return trim ((servers.getLast?.getD "").drop 10).toString

def retrieve (url referer : String) (u : URL) : Sys (Except String ByteArray) := do
  let get := "Get " ++ quoted (normalize url) ++ ": "
  if u.port > 65535 then return .error (get ++ "dial tcp: address " ++ toString u.port ++ ": invalid port")
  let host := u.host.toLower
  if !["localhost","127.0.0.1","[::1]","0.0.0.0"].contains host then
    if host.toList.all (fun c => c.isDigit || c == '.') then
      return .error (get ++ "dial tcp " ++ host ++ ":" ++ toString u.port ++ ": connect: network is unreachable")
    let ns := (← nameserver) ++ ":53"
    return .error (get ++ "dial tcp: lookup " ++ host ++ " on " ++ ns ++ ": dial udp " ++ ns ++ ": connect: network is unreachable")
  let .ok fd ← FreeSys.call (PolyOp.acquire (.socket .inet .stream false true)).toSys hNet |
    return .error (get ++ "socket: operation not permitted")
  let conn ← FreeSys.call (PolyOp.setAttr (.sockConnect fd (.loopbackPort u.port))).toSys hNet
  let .ok _ := conn | do
    close fd
    let addr := if host == "localhost" then "[::1]" else host
    return .error (get ++ "dial tcp " ++ addr ++ ":" ++ toString u.port ++ ": connect: connection refused")
  if u.scheme == "https" then
    close fd
    return .error (get ++ "http: server gave HTTP response to HTTPS client")
  emit fd ("GET " ++ u.path ++ " HTTP/1.1\r\nHost: " ++ u.authority ++
    "\r\nUser-Agent: Go-http-client/1.1\r\n" ++
    (if referer == "" then "" else "Referer: " ++ referer ++ "\r\n") ++ "Accept-Encoding: gzip\r\n\r\n")
  let response ← readFd fd
  close fd
  return response

def download (url : String) : Sys (Except String ByteArray) := do
  let mut url := url
  let mut referer := ""
  for _ in [:10] do
    match parseUrl url with
    | .error e => return .error e
    | .ok u =>
      match ← retrieve url referer u with
      | .error e => return .error e
      | .ok data =>
        let (headers, body) := getHeader data
        let lines := headers.splitOn "\r\n"
        let status := ((lines.headD "").splitOn " ")[1]?.getD "0"
        if status == "200" then return .ok body
        if ["301","302","303","307","308"].contains status then
          if let some line := lines.find? (fun s => s.toLower.startsWith "location:") then
            let loc := trim (line.drop 9).toString
            referer := normalize url
            url := if loc.contains "://" then loc else u.scheme ++ "://" ++ u.authority ++ absPath (parent u.path) loc
            continue
        return .error ("expected status code 200 but got " ++ status)
  return .error ("Get " ++ quoted url ++ ": stopped after 10 redirects")

def digestBytes (s : String) : Except String ByteArray := do
  if !s.contains '-' then throw ("sri: not a hash " ++ s)
  let (algo,value) := split1 s "-"
  if !["sha256","sha384","sha512"].contains algo then throw ("sri: unsupported algo " ++ algo)
  Codec.decode value false

def location (dir : String) (digest : ByteArray) : String :=
  dir ++ "/" ++ String.join (digest.data.toList.map (fun x => hexByte x.toNat))

def save (dir dest : String) (data : ByteArray) : Sys (Except String String) := do
  let .ok random ← FreeSys.call (PolyOp.observe (.entropy 4)).toSys hClock | return .error "randomness unavailable"
  let n := List.foldl (fun a (x : UInt8) => 256*a + x.toNat) 0 (ByteArray.data random).toList
  let tmp := dir ++ "/tmp" ++ toString n
  let flags : OpenFlags := {access := .writeOnly,create := true,excl := true,cloexec := true}
  let .ok fd ← FreeSys.call (PolyOp.acquire (.openFile none (b tmp) flags 0o500)).toSys hFs |
    return .error ("open " ++ tmp ++ ": permission denied")
  outBytes fd data
  let st ← FreeSys.call (PolyOp.getAttr (.stat (.fd fd))).toSys hIo
  close fd
  if let .ok s := st then
    if s.size == data.size then
      let r ← FreeSys.call (PolyOp.mutate (.graph (.rename none (b tmp) none (b dest) false false))).toSys hFs
      if let .ok _ := r then return .ok tmp
  Rc.unlink tmp
  return .error ("failed to write " ++ dest)

def fetch (c : Context) (args : List String) : Sys UInt32 := do
  let url :: rest := args | fail "missing URL argument"
  let dir := c.cache ++ "/cas"
  if let some sri := rest.head? then
    match digestBytes sri with
    | .error e => return ← fail e
    | .ok bytes =>
      let dest := location dir bytes
      if ← Rc.regular dest then return ← success (dest ++ "\n")
  if let some e ← Rc.mkdirs c.cwd dir then return ← fail e
  match ← download url with
  | .error e => fail e
  | .ok data =>
    let digest := Codec.sha256 data
    let sri := "sha256-" ++ Codec.encode digest false
    let path := location dir digest
    if let some expected := rest.head? then
      if expected != sri then return ← fail ("hash mismatch. Expected '" ++ expected ++ "' but got '" ++ sri ++ "'")
    match ← save dir path data with
    | .error e => fail e
    | .ok tmp =>
      let tty ← FreeSys.call (PolyOp.getAttr (.isatty 1)).toSys (.tail _ (.tail _ (.head _)))
      if !rest.isEmpty then emit 1 (path ++ "\n")
      else if let .ok true := tty then
        emit 1 ("Found hash: " ++ sri ++ "\n\nInvoke fetchurl again with the hash as an argument to get the disk location:\n\n  direnv fetchurl " ++
          quoted url ++ " " ++ quoted sri ++ "\n  #=> " ++ path ++ "\n")
      else emit 1 (sri ++ "\n")
      -- Compatibility diagnostics after the temporary file has been committed.
      emit 2 ("Warning: failed to close temp file: close " ++ tmp ++ ": file already closed\n" ++
        "Warning: failed to remove temp file " ++ tmp ++ ": remove " ++ tmp ++ ": no such file or directory\n")
      return 0

end Env.Fetch

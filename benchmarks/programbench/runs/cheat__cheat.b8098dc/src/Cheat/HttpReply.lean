import Cheat.Types
import Cheat.ModifyProc
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
namespace Cheat.HttpReply
open Cheat.Types LojitaCtx.Posix LojitaCtx.Io

-- No userinfo is retained in a display endpoint.
structure Endpoint where
  scheme : String
  host : String
  port : Nat
  path : String
  sensitive : Bool
  deriving Inhabited

def endpoint? (url : String) : Option Endpoint := do
  let tls := url.startsWith "https://"
  if !tls && !url.startsWith "http://" then none else
  if url.toList.any (fun c => c.toNat < 32 || c.toNat == 127 || c == '\\') then none else
  let rest := (url.drop (if tls then 8 else 7)).toString.toList
  let a := rest.takeWhile (fun c => c != '/' && c != '?' && c != '#')
  let path := (rest.drop a.length).takeWhile (fun c => c != '?' && c != '#')
  let parts := (String.ofList a).splitOn "@"
  let auth ← parts.getLast?
  let (host, tail) := if auth.startsWith "[" then
      let h := String.ofList (auth.toList.takeWhile (· != ']')) ++ "]"
      (h, (auth.drop h.length).toString)
    else
      let h := String.ofList (auth.toList.takeWhile (· != ':'))
      (h, (auth.drop h.length).toString)
  if host.isEmpty || (host.startsWith "[" && !auth.startsWith host) ||
      (!tail.isEmpty && !tail.startsWith ":") then none else
  let port ← if tail.isEmpty then some (if tls then 443 else 80) else (tail.drop 1).toString.toNat?
  if port > 65535 then none else
  return ⟨if tls then "https" else "http", host, port, String.ofList path,
    parts.length > 1 || rest.contains '?' || rest.contains '#'⟩

def Endpoint.authority (e : Endpoint) : String :=
  e.host ++ (if (e.scheme == "https" && e.port == 443) || (e.scheme == "http" && e.port == 80)
    then "" else ":" ++ toString e.port)

def Endpoint.target (e : Endpoint) (post : Bool) : String :=
  e.path ++ (if post then "/git-upload-pack" else "/info/refs?service=git-upload-pack")

def Endpoint.display (e : Endpoint) (post : Bool) : String :=
  reprStr (e.scheme ++ "://" ++ e.authority ++ e.target post)

private def dial (e : Endpoint) (post : Bool) (why : String) : String :=
  (if post then "Post " else "Get ") ++ e.display post ++ ": dial tcp" ++ why

def statusFailure (e : Endpoint) (post : Bool) (code : Nat) (body : String) : String :=
  let msg := if e.sensitive then "" else body
  match code with
  | 401 => "authentication required: " ++ msg
  | 403 => "authorization failed: " ++ msg
  | 404 => "repository not found: " ++ msg
  | n => "unexpected client error: unexpected requesting " ++ e.display post ++ " status code: " ++ toString n

private def hexVal (b : UInt8) : Option Nat :=
  let n := b.toNat
  if 48 ≤ n && n ≤ 57 then some (n-48) else
  if 65 ≤ n && n ≤ 70 then some (n-55) else
  if 97 ≤ n && n ≤ 102 then some (n-87) else none

private def pkt (bs : Bytes) : Except String (Bytes × Bytes) := do
  if bs.isEmpty then throw "empty input"
  let hdr := bs.take 4
  if hdr.length != 4 then throw "invalid pkt-len found"
  let some ds := hdr.mapM hexVal | throw "invalid pkt-len found"
  let n := ds.foldl (fun n d => n*16+d) 0
  if n == 0 then return ([], bs.drop 4)
  if n ≤ 4 || n > 65520 then throw "invalid pkt-len found"
  if bs.length < n then throw "unexpected EOF"
  return ((bs.drop 4).take (n-4), bs.drop n)

private def firstRefError (line : Nat) (payload : Bytes) : Option String :=
  let s := trim (str payload)
  if payload.isEmpty then some "remote repository is empty"
  else if s.startsWith "0000000000000000000000000000000000000000 capabilities^{}" then
    some "remote repository is empty"
  else if s.startsWith "ERR " then some (s.drop 4).toString
  else if payload.length < 40 then
    some ("pkt-line " ++ toString line ++ ": cannot read hash, pkt-line too short (" ++ s ++ ")")
  else none

-- Only classify discoveries with a conclusive response. Leave actual ref, object
-- and pack negotiation to Git rather than treating a syntactic advertisement as success.
def advertError (body : Bytes) : Option String := Id.run do
  match pkt body with
  | .error msg => return some msg
  | .ok (first, tail) =>
    let s := trim (str first)
    if !s.startsWith "# " then return firstRefError 1 first
    if tail.isEmpty then return some ("pkt-line 2: EOF (" ++ s ++ ")")
    match pkt tail with
    | .error msg => return some msg
    | .ok (next, more) =>
      if !next.isEmpty then return none
      if more.isEmpty then return some "pkt-line 3: EOF"
      match pkt more with
      | .error msg => return some msg
      | .ok (refLine, _) => return firstRefError 3 refLine

private def ipv4? (h : String) : Option Nat := do
  let [a,b,c,d] := h.splitOn "." | none
  let ns ← [a,b,c,d].mapM String.toNat?
  if ns.all (· < 256) then return ns.foldl (fun x y => x*256+y) 0 else none

private def peers (e : Endpoint) : List (SockDomain × SockAddr) :=
  let v6 : SockDomain × SockAddr := (.inet6, .ipv6 ((List.replicate 15 0) ++ [1]) e.port)
  if e.host.toLower == "localhost" then [v6, (.inet, .loopback e.port)]
  else if e.host == "[::1]" then [v6]
  else match ipv4? e.host with
    | some ip => if ip / 16777216 == 127 then [(.inet, .ipv4 ip e.port)] else []
    | none => []

private def dialHost (e : Endpoint) :=
  if e.host.toLower == "localhost" then "[::1]" else e.host

private def socketReader (fd : Fd) : PosixMachine CoreCaps (Nat × Bytes) (Ret Bytes) :=
  ⟨(131072, []), fun (left, rev) => do
    if left == 0 then return .inr (.ok rev.reverse)
    match ← FreeSys.call (PolyOp.await (.poll [{fd, events := 1}] (some 3500) false)).toSys hIo with
    | .err .EINTR => return .inl (left, rev)
    | .ok (_::_) =>
      match ← FreeSys.call (PolyOp.observe (.stream fd (min left 8192) none)).toSys hIo with
      | .ok bs =>
        if bs.isEmpty then return .inr (.ok rev.reverse)
        return .inl (left-bs.size, bs.data.toList.reverseAux rev)
      | .err .EINTR => return .inl (left, rev)
      | .err er => return .inr (.err er)
      | .wouldBlock w => return .inr (.wouldBlock w)
    | _ => return .inr (.err .ETIMEDOUT)⟩

private inductive LocalStep where
  | handOff
  | failed (message : String)
  | redirect (next : Endpoint) (location : String)

-- Only repeat plaintext discovery for an ordinary same-origin Location. All
-- other redirects are left to libcurl's protocol allowlist. No credentials
-- can be forwarded by this path.
private def redirected? (e : Endpoint) (loc : String) : Option Endpoint := do
  let suffix := "/info/refs?service=git-upload-pack"
  if !loc.endsWith suffix || loc.toList.any (fun c => c.toNat ≤ 32 || c.toNat >= 127) then none else
  let root := (loc.dropEnd suffix.length).toString
  let uri := if loc.startsWith "/" && !loc.startsWith "//" then
    e.scheme ++ "://" ++ e.authority ++ root else root
  let next ← endpoint? uri
  if next.scheme == e.scheme && next.host.toLower == e.host.toLower && next.port == e.port && !next.sensitive
    then some next else none

private def response (e : Endpoint) (bs : Bytes) : LocalStep := Id.run do
  let h :: parts := (str bs).splitOn "\r\n\r\n" | return .handOff
  if parts.isEmpty then return .handOff
  let lines := h.splitOn "\r\n"
  let some code := (((lines.headD "").splitOn " ")[1]?).bind String.toNat? | return .handOff
  if [301,302,303,307,308].contains code then
    if let some hdr := lines.find? (fun l => l.toLower.startsWith "location:") then
      let loc := trim (hdr.drop 9).toString
      if let some next := redirected? e loc then return .redirect next loc
      return .handOff
  if h.toLower.contains "\r\ntransfer-encoding:" || h.toLower.contains "\r\ncontent-encoding:" then return .handOff
  let body := "\r\n\r\n".intercalate parts
  if code < 200 || code >= 300 then return .failed (statusFailure e false code body)
  if bs.length >= 131072 then return .handOff
  match advertError (bytes body) with
  | some msg => return .failed msg
  | none => return .handOff

private def getLocal (e : Endpoint) (fd : Fd) : Act LocalStep := do
  let req := "GET " ++ e.target false ++ " HTTP/1.0\r\nHost: " ++ e.authority ++
    "\r\nAccept: application/x-git-upload-pack-advertisement\r\nAccept-Encoding: identity\r\nConnection: close\r\n\r\n"
  let .ok _ ← runRet ((writeAll hIo {fd, remaining := bytes req}).map Prod.fst)
    | return .handOff
  match ← runRet (socketReader fd) with
  | .ok bs => return response e bs
  | _ => return .handOff

private def tryPeers (e : Endpoint) (refused : Bool) : List (SockDomain × SockAddr) → Act LocalStep
  | [] =>
    pure (if refused then .failed (dial e false (" " ++ dialHost e ++ ":" ++ toString e.port ++
      ": connect: connection refused")) else .handOff)
  | (dom, addr) :: rest => do
    let .ok fd ← FreeSys.call (PolyOp.acquire (.socket dom .stream false true)).toSys hNet
      | return ← tryPeers e refused rest
    let r ← FreeSys.call (PolyOp.setAttr (.sockConnect fd (.addr addr))).toSys hNet
    match r with
    | .ok () =>
      let result ← getLocal e fd
      Cheat.ModifyProc.close fd
      return result
    | er =>
      Cheat.ModifyProc.close fd
      let denied := match er with | .err .ECONNREFUSED => true | _ => false
      tryPeers e (refused || denied) rest

private def followLocal (e : Endpoint) : Nat → Act (Option String)
  | 0 => pure none
  | n+1 => do
    match ← tryPeers e false (peers e) with
    | .handOff => return none
    | .failed msg => return some msg
    | .redirect next loc =>
      if n == 0 then return some ("Get " ++ reprStr loc ++ ": stopped after 10 redirects")
      followLocal next n

-- For local, uncredentialled plain HTTP, preserve an error body's original
-- bytes (and line endings); stderr from a Git child is deliberately not public.
-- No TLS is emulated and no credential or user query is sent by this probe.
def localFailure (e : Endpoint) : Act (Option String) :=
  if e.scheme != "http" || e.sensitive || e.path.toList.any (fun c => c.toNat ≤ 32 || c.toNat >= 127)
    then pure none else followLocal e 10

private def nameserver : Act String := do
  let .ok rs ← readFile "/etc/resolv.conf" | return "127.0.0.1:53"
  let ns := ((str rs).splitOn "\n").filterMap fun l =>
    match ((l.replace "\t" " ").splitOn " ").filter (!·.isEmpty) with
    | "nameserver"::ip::_ => some ip
    | _ => none
  let ip := ns.getLast?.getD "127.0.0.1"
  return (if ip.contains ':' then "[" ++ ip ++ "]" else ip) ++ ":53"

-- Interpret fields, never relay a curl trace: request headers and userinfo are
-- not error text. The resolver and errno spelling here mirrors the offline runtime.
def transportError (e : Endpoint) (trace : String) : Act String := do
  let lines := trace.splitOn "\n"
  let post := lines.any (fun l => l.contains "=> Send header: POST ")
  let infos := ((lines.filter (·.contains "== Info: ")).map String.toLower)
  let has := fun (s : String) => infos.any (·.contains s)
  if has "could not resolve host" || has "couldn't resolve host" || has "name resolution" then
    let ns ← nameserver
    return dial e post (": lookup " ++ e.host ++ " on " ++ ns ++ ": dial udp " ++ ns ++ ": connect: network is unreachable")
  if has "connection refused" || has "couldn't connect to server" || has "could not connect to server" then
    let why := if has "network is unreachable" then "network is unreachable" else "connection refused"
    return dial e post (" " ++ dialHost e ++ ":" ++ toString e.port ++ ": connect: " ++ why)
  if has "ssl certificate" || has "certificate verification" then
    return (if post then "Post " else "Get ") ++ e.display post ++ ": tls: failed to verify certificate"
  let codes := lines.filterMap fun line => Id.run do
    let [_, status] := line.splitOn "<= Recv header: HTTP/" | return none
    return ((status.splitOn " ")[1]?).bind String.toNat?
  if let some code := codes.getLast? then
    if code < 200 || code >= 300 then return statusFailure e post code ""
    if !post && lines.any (fun l => l.toLower.endsWith "<= recv header: content-length: 0") then
      return "empty input"
  return if post then "invalid upload-pack response" else "could not fetch remote HEAD"

end Cheat.HttpReply

import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Tty
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import Pix.Types
import Pix.Http
namespace Pix.Fetch
open LojitaCtx.Posix Pix.Types Pix.Http

def hIo : .fdIoCap ∈ CoreCaps := .head _
def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hNet : .netCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.head _)))
def hClock : .clockCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
def hProc : .procCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

abbrev Sys := FreeSys CoreCaps
def bytes (s : String) : Bytes := s.toUTF8.data.toList
def close (fd : Fd) : Sys Unit := do
  let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
  return ()

def fileError (path : String) (e : Errno) : String :=
  if e == .EISDIR then "image: unknown format" else
  "open " ++ path ++ ": " ++ match e with
    | .ENOENT => "no such file or directory"
    | .EACCES => "permission denied"
    | .ENOTDIR => "not a directory"
    | .ENAMETOOLONG => "file name too long"
    | .ELOOP => "too many levels of symbolic links"
    | .EPERM => "operation not permitted"
    | _ => "input/output error"

def ipString (ip : Nat) : String :=
  String.intercalate "." ([24,16,8,0].map (fun n => toString ((ip >>> n) % 256)))

def nameservers : Sys (List String) := do
  let .ok fd ← FreeSys.call (PolyOp.acquire (.openFile none (bytes "/etc/resolv.conf") {} 0)).toSys hFs
    | return ["127.0.0.1"]
  let result ← FreeSys.call (PolyOp.observe (.stream fd 4096 none)).toSys hIo
  close fd
  let .ok data := result | return ["127.0.0.1"]
  let text := (String.fromUTF8? data).getD ""
  let mut result := #[]
  for line in text.splitOn "\n" do
    let "nameserver" :: addr :: _ := ((line.replace "\t" " ").splitOn " ").filter (!·.isEmpty)
      | continue
    if (ipv4 addr).isSome then result := result.push addr
  return if result.isEmpty then ["127.0.0.1"] else result.toList.take 3

def dnsQuery (host : String) (id : ByteArray) : ByteArray := Id.run do
  let mut data := id ++ ByteArray.mk #[1,0,0,1,0,0,0,0,0,0]
  for label in host.splitOn "." do
    if !label.isEmpty then data := (data.push label.utf8ByteSize.toUInt8) ++ label.toUTF8
  return data ++ ByteArray.mk #[0,0,1,0,1]

def skipName (bs : ByteArray) (pos : Nat) : Nat := Id.run do
  let mut i := pos
  for _ in [:128] do
    let b := byte bs i
    if b == 0 then return i+1
    if b ≥ 192 then return i+2
    i := i+1+b
  return bs.size

def answer (bs query : ByteArray) : Option Nat := do
  if bs.size < query.size || be16 bs 0 != be16 query 0 || byte bs 3 % 16 != 0 then return ← none
  let mut i := skipName bs 12 + 4
  for _ in [:be16 bs 6] do
    if i ≥ bs.size then break
    i := skipName bs i
    let len := be16 bs (i+8)
    if i+10+len > bs.size then break
    if be16 bs i == 1 && be16 bs (i+2) == 1 && len == 4 then return be32 bs (i+10)
    i := i+10+len
  none

def lookupOn (fd : Fd) (server host : String) : Sys (Except String Nat) := do
  let addr := SockAddr.ipv4 ((ipv4 server).getD 0x7f000001) 53
  let label := "dial tcp: lookup " ++ host ++ " on " ++ server ++ ":53: "
  let conn ← FreeSys.call (PolyOp.setAttr (.sockConnect fd (.addr addr))).toSys hNet
  let .ok _ := conn | return .error (label ++ "dial udp " ++ server ++ ":53: connect: network is unreachable")
  let .ok id ← FreeSys.call (PolyOp.observe (.entropy 2)).toSys hClock | return .error failure
  let pkt := dnsQuery host id
  let .ok _ ← FreeSys.call (PolyOp.mutate (.dgram fd pkt none)).toSys hNet
    | return .error (label ++ "network is unreachable")
  let _ ← FreeSys.call (PolyOp.await (.poll [{ fd, events := 1 }] (some 3000) false)).toSys hIo
  let .ok (reply,_) ← FreeSys.call (PolyOp.observe (.dgram fd 4096)).toSys hNet
    | return .error (label ++ "i/o timeout")
  let some ip := answer reply pkt | return .error (label ++ "no such host")
  return .ok ip

def resolve (host : String) : Sys (Except String Nat) := do
  if let some ip := ipv4 host then return .ok ip
  if host.isEmpty then return .ok 0
  let mut reason := failure
  for ns in (← nameservers) do
    let .ok fd ← FreeSys.call (PolyOp.acquire (.socket .inet .dgram true true)).toSys hNet
      | return .error failure
    let r ← lookupOn fd ns host
    close fd
    match r with
    | .ok addr => return .ok addr
    | .error e => reason := e
  return .error reason

structure Channel where
  fd : Fd
  child : Option (Fd × Fd) := none

def release (ch : Channel) (abort : Bool := false) : Sys String := do
  close ch.fd
  if let some (child,diag) := ch.child then
    if abort then
      let _ ← FreeSys.call (PolyOp.mutate (.signalChild child 9 true)).toSys hProc
    let _ ← FreeSys.call (PolyOp.observe (.childReap child false)).toSys hProc
    close child
    let err ← FreeSys.call (PolyOp.observe (.stream diag 8192 none)).toSys hIo
    close diag
    if let .ok data := err then return (String.fromUTF8? data).getD ""
  return ""

def dialError (u : Url) (ip : String) (why : String) : String :=
  let server := if u.host == "localhost" then "[::1]" else if u.host.isEmpty then "" else ip
  getError u.text ("dial tcp " ++ server ++ ":" ++ toString u.port ++ ": connect: " ++ why)

-- The frozen POSIX interface has no TLS operation. Use the system's
-- certificate-checking TLS transport on a private socket pair. Neither
-- the HTTP protocol nor the image decoding is delegated to this process.
def secure (u : Url) (ip : String) : Sys (Except String Channel) := do
  let .ok (client,server) ← FreeSys.call (PolyOp.acquire (.socketPair false false true)).toSys hNet
    | return .error failure
  let .ok (diag,sink) ← FreeSys.call (PolyOp.acquire (.socketPair false true true)).toSys hNet
    | close client
      close server
      return .error failure
  let verify := if u.host == ip then ["-verify_ip",ip] else ["-servername",u.host,"-verify_hostname",u.host]
  let args := ["openssl","s_client","-quiet","-verify_return_error","-connect",ip ++ ":" ++ toString u.port] ++ verify
  let spec : SpawnSpec := {
    program := bytes "/usr/bin/openssl", argv := args.map bytes,
    fdMap := [(server,0),(server,1),(sink,2)] }
  let r ← FreeSys.call (PolyOp.acquire (.spawnChild spec)).toSys hProc
  close server
  close sink
  match r with
  | .ok child => return .ok ⟨client,some (child,diag)⟩
  | _ =>
    close client
    close diag
    return .error (getError u.text "TLS transport unavailable")

def connect (u : Url) : Sys (Except String Channel) := do
  let ipResult ← if u.host == "[::1]" then pure (.ok 0) else resolve u.host
  match ipResult with
  | .error why => return .error (getError u.text why)
  | .ok ip =>
    let v6 := u.host == "[::1]"
    let remote := if v6 then u.host else ipString ip
    if u.tls then return ← secure u remote
    let dom := if v6 then SockDomain.inet6 else .inet
    let addr := if v6 then SockAddr.ipv6 (List.replicate 15 0 ++ [1]) u.port else .ipv4 ip u.port
    let .ok fd ← FreeSys.call (PolyOp.acquire (.socket dom .stream false true)).toSys hNet
      | return .error failure
    let conn ← FreeSys.call (PolyOp.setAttr (.sockConnect fd (.addr addr))).toSys hNet
    match conn with
    | .ok _ => return .ok { fd }
    | _ =>
      close fd
      let why := match conn with
        | .err (.other 101) => "network is unreachable"
        | .err .ETIMEDOUT => "connection timed out"
        | _ => "connection refused"
      return .error (dialError u remote why)

inductive State where
  | start (path referrer : String) (count : Nat)
  | send (u : Url) (count : Nat) (ch : Channel) (request : ByteArray)
  | read (web : Option (Url × Nat)) (ch : Channel) (acc : ByteArray)

abbrev Result := Except String ByteArray
abbrev Step := Sum State Result

def tlsIssue (u : Url) (msg : String) : String :=
  if msg.contains "Connection refused" || msg.contains "errno=111" then
    dialError u u.host "connection refused"
  else if msg.contains "wrong version number" || msg.contains "HTTP response" then
    getError u.text "http: server gave HTTP response to HTTPS client"
  else if msg.contains "certificate verify failed" then
    getError u.text "tls: failed to verify certificate: x509: certificate signed by unknown authority"
  else getError u.text "EOF"

def finishRead (web : Option (Url × Nat)) (bs : ByteArray) : Step :=
  match web with
  | none => .inr (.ok bs)
  | some (u,n) =>
    match response u bs with
    | .error e => .inr (.error e)
    | .ok (.image data) => .inr (.ok data)
    | .ok (.follow loc) =>
      if n ≥ 9 then .inr (.error (getError loc "stopped after 10 redirects"))
      else
        let next := redirect u loc
        if !isURL next then .inr (.error failure)
        else .inl (.start next u.text (n+1))

def step : State → Sys Step
  | .start path prev n => do
    if isURL path then
      match parse path with
      | .error e => return .inr (.error e)
      | .ok u =>
        match ← connect u with
        | .error e => return .inr (.error e)
        | .ok ch => return .inl (.send u n ch (request u prev))
    else
      match ← FreeSys.call (PolyOp.acquire (.openFile none (bytes path) {} 0)).toSys hFs with
      | .ok fd => return .inl (.read none { fd } ByteArray.empty)
      | .err e => return .inr (.error (fileError path e))
      | _ => return .inr (.error "image: unknown format")
  | .send u n ch req => do
    match ← FreeSys.call (PolyOp.mutate (.stream ch.fd req none)).toSys hIo with
    | .ok size =>
      let len : Nat := size
      if len > 0 && len < req.size then return .inl (.send u n ch (req.extract len req.size))
      if len == req.size then return .inl (.read (some (u,n)) ch ByteArray.empty)
    | .err .EINTR => return .inl (.send u n ch req)
    | _ => pure ()
    let reason ← release ch
    return .inr (.error (if u.tls then tlsIssue u reason else failure))
  | .read web ch acc => do
    let r ← FreeSys.call (PolyOp.observe (.stream ch.fd 65536 none)).toSys hIo
    match r with
    | .err .EINTR => return .inl (.read web ch acc)
    | .ok bs =>
      let data : ByteArray := bs
      if data.size > 0 then
        if acc.size + data.size > limit then
          let _ ← release ch true
          return .inr (.error "image: too large")
        let next := acc ++ data
        if web.isSome && ch.child.isNone && Http.complete next then
          let _ ← release ch
          return finishRead web next
        return .inl (.read web ch next)
    | _ => pure ()
    let reason ← release ch
    if let some (u,_) := web then
      if u.tls && acc.size == 0 then return .inr (.error (tlsIssue u reason))
    return finishRead web acc

def load (path : String) : PosixMachine CoreCaps State Result := ⟨.start path "" 0, step⟩

end Pix.Fetch

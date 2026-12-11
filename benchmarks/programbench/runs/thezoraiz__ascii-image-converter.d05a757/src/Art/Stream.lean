import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Tty
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import Art.Base
import Art.Cli
namespace Art.Stream
open LojitaCtx.Posix Art.Base Art.Cli

def io : .fdIoCap ∈ CoreCaps := .head _
def fs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def tty : .ttyCap ∈ CoreCaps := .tail _ (.tail _ (.head _))
def net : .netCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.head _)))
def clock : .clockCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
def env : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
abbrev Action := FreeSys CoreCaps

def bytes (s : String) : Bytes := s.toUTF8.data.toList
def stringOf (bs : Bytes) : String := (String.fromUTF8? bs.toByteArray).getD ""

def errorName : Errno → String
  | .ENOENT => "no such file or directory"
  | .ENOTDIR => "not a directory"
  | .EISDIR => "is a directory"
  | .EACCES => "permission denied"
  | .EROFS => "read-only file system"
  | .ELOOP => "too many levels of symbolic links"
  | .ENAMETOOLONG => "file name too long"
  | .ECONNREFUSED => "connection refused"
  | .ETIMEDOUT => "connection timed out"
  | .other 101 => "network is unreachable"
  | _ => "input/output error"

def close (fd : Fd) : Action Unit := do
  let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys io
  return ()

def writeRest (fd : Fd) (bs : ByteArray) : Nat → Action Bool
  | 0 => pure (bs.size == 0)
  | k+1 => do
    if bs.size == 0 then return true
    match ← FreeSys.call (PolyOp.mutate (.stream fd bs none)).toSys io with
    | .ok n' =>
      let n : Nat := n'
      if n >= bs.size then return true
      if n == 0 then return false
      writeRest fd (bs.extract n bs.size) k
    | .err .EINTR => writeRest fd bs k
    | _ => return false

def put (s : String) (fd : Fd := 1) : Action Unit := do
  let _ ← writeRest fd s.toUTF8 (s.utf8ByteSize+8)
  return ()

def openRead (path : String) : Action (Except String Fd) := do
  match ← FreeSys.call (PolyOp.acquire (.openFile none (bytes path) {} 0)).toSys fs with
  | .ok fd => return .ok fd
  | .err e => return .error ("open " ++ path ++ ": " ++ errorName e)
  | _ => return .error ("open " ++ path ++ ": resource temporarily unavailable")

def url (s : String) : Bool :=
  (s.startsWith "http://" && s.length > 7) || (s.startsWith "https://" && s.length > 8)

def ipv4? (s : String) : Option Nat := do
  if s == "localhost" then return 0x7f000001
  let parts := s.splitOn "."
  if parts.length != 4 then none else
    let mut n := 0
    for part in parts do
      let b ← part.toNat?
      if b > 255 then return ← none
      n := 256*n+b
    return n

def servers : Action (List String) := do
  let .ok fd ← openRead "/etc/resolv.conf" | return ["127.0.0.1"]
  let data ← FreeSys.call (PolyOp.observe (.stream fd 4096 none)).toSys io
  close fd
  let .ok bs := data | return ["127.0.0.1"]
  let mut names := []
  for line in ((String.fromUTF8? bs).getD "").splitOn "\n" do
    if line.startsWith "nameserver " then names := (line.drop 11).toString.trimAscii.toString :: names
  return if names.isEmpty then ["127.0.0.1"] else names.reverse.take 3

def query (host : String) (ident : Nat) : ByteArray := Id.run do
  let mut b := (⟨#[(ident/256).toUInt8,ident.toUInt8,1,0,0,1,0,0,0,0,0,0]⟩ : ByteArray)
  for label in host.splitOn "." do
    if label != "" then b := b.push label.utf8ByteSize.toUInt8 ++ label.toUTF8
  return b ++ ⟨#[0,0,1,0,1]⟩

def skipName (bs : ByteArray) (p : Nat) : Nat := Id.run do
  let mut i := p
  for _ in [:256] do
    let n := byte bs i
    if n == 0 then return i+1
    if n >= 192 then return i+2
    i := i + 1 + n
  return bs.size

def address (reply : ByteArray) (ident : Nat) : Option Nat := Id.run do
  if be16 reply 0 != ident || be16 reply 4 != 1 || byte reply 2 < 128 || byte reply 3 % 16 != 0 then
    return none
  let mut i := skipName reply 12 + 4
  for _ in [:be16 reply 6] do
    i := skipName reply i
    if i+10 > reply.size then break
    let len := be16 reply (i+8)
    if be32 reply i == 65537 && len == 4 && i+14 <= reply.size then
      return some (be32 reply (i+10))
    i := i+10+len
  return none

def resolve (host : String) : Action (Except String Nat) := do
  if let some ip := ipv4? host then return .ok ip
  let pre := "dial tcp: lookup " ++ host
  let mut msg := pre ++ ": no such host"
  if host.utf8ByteSize > 254 || (host.splitOn ".").any (fun x => x.utf8ByteSize > 63) then return .error msg
  let .ok rnd ← FreeSys.call (PolyOp.observe (.entropy 2)).toSys clock | return .error msg
  let ident := be16 rnd 0
  let req := query host ident
  for server in (← servers) do
    let some dns := ipv4? server | continue
    let .ok fd ← FreeSys.call (PolyOp.acquire (.socket .inet .dgram false true)).toSys net | continue
    let target := SockAddr.ipv4 dns 53
    let connected ← FreeSys.call (PolyOp.setAttr (.sockConnect fd (.addr target))).toSys net
    let addr := server ++ ":53"
    if let .err e := connected then
      msg := pre ++ " on " ++ addr ++ ": dial udp " ++ addr ++ ": connect: " ++ errorName e
      close fd
      continue
    let _ ← FreeSys.call (PolyOp.mutate (.dgram fd req none)).toSys net
    let ready ← FreeSys.call (PolyOp.await (.poll [{fd, events := 1}] (some 1000) false)).toSys io
    if let .ok masks := ready then
      if ((masks : List Nat).headD 0) != 0 then
        let packet ← FreeSys.call (PolyOp.observe (.dgram fd 4096)).toSys net
        close fd
        if let .ok (reply,_) := packet then
          if let some ip := address reply ident then return .ok ip
          msg := pre ++ " on " ++ addr ++ ": no such host"
        continue
    close fd
    msg := pre ++ " on " ++ addr ++ ": i/o timeout"
  return .error msg

-- HTTP over a stream socket. The task runtime has no external route;
-- numeric hosts and the loopback mock server require no DNS resolver.
def fetch (s : String) (ref : String := "") : Action (Except String Fd) := do
  if ref == "" then put "Fetching file from url...\r"
  let secure := s.startsWith "https:"
  let full := (s.drop (if secure then 8 else 7)).toString
  let authority := (full.takeWhile fun c => c != '/' && c != '?' && c != '#').toString
  let host := (authority.splitOn ":").headD ""
  let portStr := (authority.drop (host.length+1)).toString
  let port := if portStr == "" then (if secure then 443 else 80) else portStr.toNat?.getD 0
  let rest := ((full.drop authority.length).toString.splitOn "#").headD ""
  let path := (if rest.startsWith "/" then rest else "/" ++ rest).replace " " "%20"
  let error := "can't fetch content: Get " ++ quote s ++ ": "
  if s.contains '\r' || s.contains '\n' then return .error ("can't fetch content: parse " ++ quote s ++ ": net/url: invalid control character in URL")
  if portStr != "" && portStr.toNat?.isNone then
    return .error ("can't fetch content: parse " ++ quote s ++ ": invalid port " ++ quote (":" ++ portStr) ++ " after host")
  if port > 65535 then return .error (error ++ "dial tcp: address " ++ portStr ++ ": invalid port")
  if host.isEmpty then return .error (error ++ "http: no Host in request URL")
  let found ← resolve host
  if let .error msg := found then return .error (error ++ msg)
  let .ok ip := found | return .error error
  let dial := error ++ "dial tcp " ++ (if host == "localhost" then "[::1]" else host) ++ ":" ++ toString port ++ ": connect: "
  let .ok fd ← FreeSys.call (PolyOp.acquire (.socket .inet .stream false true)).toSys net
    | return .error (dial ++ "network is unreachable")
  let conn ← FreeSys.call (PolyOp.setAttr (.sockConnect fd (.addr (.ipv4 ip port)))).toSys net
  if let .err e := conn then
    close fd
    return .error (dial ++ errorName e)
  if secure then
    close fd
    return .error (error ++ "TLS handshake failed")
  let req := "GET " ++ path ++ " HTTP/1.1\r\nHost: " ++ authority ++
             "\r\nUser-Agent: Go-http-client/1.1\r\nAccept-Encoding: gzip\r\n" ++
             (if ref == "" then "" else "Referer: " ++ ref ++ "\r\n") ++ "\r\n"
  let sent ← writeRest fd req.toUTF8 (req.utf8ByteSize+8)
  if sent then return .ok fd
  close fd
  return .error (error ++ "EOF")

def headers (bs : ByteArray) : Option (List String × Nat) := Id.run do
  for i in [:min 65536 bs.size] do
    if be32 bs i == 0x0d0a0d0a then
      let s := (String.fromUTF8? (bs.extract 0 i)).getD ""
      return some (s.splitOn "\r\n",i+4)
  return none

def header (lines : List String) (key : String) :=
  ((lines.find? (fun s => s.toLower.startsWith (key ++ ":"))).getD "").drop (key.length+1)
    |>.toString.trimAscii.toString

def httpDone (bs : ByteArray) : Bool :=
  match headers bs with
  | some (ls,off) =>
    match (header ls "content-length").toNat? with
    | some n => bs.size >= off+n
    | none => false
  | none => false

def redirect (bs : ByteArray) (here : String) : Option String := do
  let (ls,_) ← headers bs
  let code := ((ls.headD "").splitOn " ")[1]?.getD ""
  let dest := header ls "location"
  if !["301","302","303","307","308"].contains code || dest == "" then none else
    if url dest then return dest
    let parts := here.splitOn "/"
    if dest.startsWith "/" then return String.intercalate "/" (parts.take 3) ++ dest
    return String.intercalate "/" parts.dropLast ++ "/" ++ dest

def unchunk (bs : ByteArray) : ByteArray := Id.run do
  let mut out := ByteArray.empty
  let mut pos := 0
  for _ in [:bs.size] do
    let mut size := 0
    for _ in [:16] do
      let c := byte bs pos
      if c == 13 then break
      let n := if c >= 97 then c-87 else if c >= 65 then c-55 else c-48
      if n > 15 then return out
      size := size * 16+n
      pos := pos+1
    if size == 0 || pos+size+2 > bs.size then break
    out := out ++ bs.extract (pos+2) (pos+2+size)
    pos := pos+4+size
  return out

def httpBody (bs : ByteArray) : ByteArray := Id.run do
  let some (ls,off) := headers bs | return ByteArray.empty
  let data := bs.extract off bs.size
  return if header ls "transfer-encoding" == "chunked" then unchunk data else data

def openInput (s : String) : Action (Except String Fd) := do
  if s == "-" then return .ok 0
  if url s then return ← fetch s
  match ← openRead s with
  | .ok f => return .ok f
  | .error msg => return .error ("unable to open file: " ++ msg)

def destination (dir : String) := if dir.endsWith "/" then dir else dir ++ "/"

def stem (path : String) (isGif : Bool) : String :=
  if path == "-" then (if isGif then "piped-gif" else "piped-img")
  else
    let name := ((path.splitOn "/").filter (· != "")).getLast?.getD ""
    let parts := name.splitOn "."
    if parts.length > 1 then String.intercalate "." parts.dropLast else name

def checkDir (dir ext : String) : Action (Option String) := do
  let stat ← FreeSys.call (PolyOp.getAttr (.stat (.atPath none (bytes dir) true))).toSys fs
  if let .err .ENOENT := stat then
    if ext == "txt" then return some ("save path " ++ dir ++ " does not exist")
    return some ("stat " ++ dir ++ ": no such file or directory")
  return none

def save (dir base ext : String) (data : Unit → ByteArray) (verbose : Bool) : Action (Option String) := do
  if dir == "" then return none
  let dest := destination dir
  if let some err ← checkDir dest ext then return some err
  let path := dest ++ base ++ "-ascii-art." ++ ext
  let payload := data ()
  let flags : OpenFlags := {access := .writeOnly, create := true, trunc := true}
  match ← FreeSys.call (PolyOp.acquire (.openFile none (bytes path) flags 0o666)).toSys fs with
  | .err e => return some ("open " ++ path ++ ": " ++ errorName e)
  | .ok fd =>
    let ok ← writeRest fd payload (payload.size+8)
    close fd
    if !ok then return some ("write " ++ path ++ ": input/output error")
    if verbose then put ("Saved " ++ path ++ "\n")
    return none
  | _ => return some ("open " ++ path ++ ": resource temporarily unavailable")

end Art.Stream

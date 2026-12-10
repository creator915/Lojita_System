import Gron.Types
import LojitaCtx.Utf8
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
namespace Gron.Fetch

open LojitaCtx.Posix

/-- Select the HTTP input reader; a scheme-relative name is still a filename. -/
def isURL (s : String) : Bool :=
  let p := (s.take 8).toString.toLower
  p.startsWith "http://" || p.startsWith "https://"

-- Split before the first delimiter, retaining it in the suffix. In particular,
-- an absent query and a present, empty query must not be conflated.
private def cut (s : String) (delim : Char → Bool) : String × String :=
  let cs := s.toList
  (String.ofList (cs.takeWhile (fun c => !delim c)),
   String.ofList (cs.dropWhile (fun c => !delim c)))

private def cutLast? (s : String) (delim : Char) : Option (String × String) :=
  let cs := s.toList.reverse
  match cs.dropWhile (· != delim) with
  | [] => none
  | _ :: left => some (String.ofList left.reverse, String.ofList (cs.takeWhile (· != delim)).reverse)

private def ctrl (c : Char) : Bool := c.toNat < 32 || c.toNat == 127
private def hex (n : Nat) : Char := Char.ofNat (if n < 10 then 48 + n else 65 + n - 10)

private def quoted (s : String) : String :=
  let chars := s.toList.foldl (init := "\"") fun acc c =>
    match c with
    | '"' => acc ++ "\\\""
    | '\\' => acc ++ "\\\\"
    | '\n' => acc ++ "\\n"
    | '\r' => acc ++ "\\r"
    | '\t' => acc ++ "\\t"
    | '\x07' => acc ++ "\\a"
    | '\x08' => acc ++ "\\b"
    | '\x0b' => acc ++ "\\v"
    | '\x0c' => acc ++ "\\f"
    | _ =>
      if ctrl c then
        (acc ++ "\\x").push (hex (c.toNat / 16)).toLower |>.push (hex (c.toNat % 16)).toLower
      else acc.push c
  chars.push '"'

private def getError (shown reason : String) : String :=
  "Get " ++ quoted shown ++ ": " ++ reason ++ "\n"

private def isHex (c : Char) : Bool := c.isDigit || ('a' ≤ c.toLower && c.toLower ≤ 'f')

private def badEscape (inHost : Bool) : List Char → Option String
  | '%' :: a :: b :: cs =>
    if !(isHex a && isHex b) ||
        (inHost && '0' ≤ a && a ≤ '7' && !(a == '2' && b == '5')) then
      some (String.ofList ['%', a, b])
    else badEscape inHost cs
  | '%' :: cs => some (String.ofList ('%' :: cs))
  | _ :: cs => badEscape inHost cs
  | [] => none

private def safePunct (c : Char) : Bool := "-._~!$&'()*+,;=%".contains c

private def escaped (s : String) (keep : Char → Bool) : String :=
  s.toList.foldl (init := "") fun acc c =>
    if c.isAlphanum || safePunct c || keep c then acc.push c
    else (String.utf8EncodeChar c).foldl (init := acc) fun a b =>
      ((a.push '%').push (hex (b.toNat / 16))).push (hex (b.toNat % 16))

private structure Target where
  scheme : String
  host : String     -- without userinfo or port; brackets retained for IPv6
  port : String     -- effective TCP port
  wire : String     -- never used as a diagnostic
  shown : String    -- request spelling, with the password redacted
  authority : String        -- exact host:port spelling for the explicit bypass list
  proxyAddr : String  -- explicit effective port (curl's proxy default can differ)

private def parseHostPort (hp : String) : Except String (String × String) := do
  let (host, tailPort) ←
    if hp.startsWith "[" then
      match cutLast? hp ']' with
      | none => throw "missing ']' in host"
      | some (ip, tailPort) => pure (ip ++ "]", tailPort)
    else pure <|
      match cutLast? hp ':' with
      | none => (hp, "")
      | some (name, port) => (name, ":" ++ port)
  if !tailPort.isEmpty && (!tailPort.startsWith ":" || !(tailPort.toList.drop 1).all Char.isDigit) then
    throw ("invalid port " ++ quoted tailPort ++ " after host")
  if let some esc := badEscape (!(host.startsWith "[" && host.contains "%25")) host.toList then
    throw ("invalid URL escape " ++ quoted esc)
  if let some c := host.toList.find? (fun c =>
      c.toNat < 128 && !(c.isAlphanum || safePunct c || ":[]<>\"".contains c)) then
    throw ("invalid character " ++ quoted (String.singleton c) ++ " in host name")
  return (host, tailPort)

private def parseURL (url : String) : Except String Target := do
  let (scheme0, _) := cut url (· == ':')
  let scheme := scheme0.toLower
  if !isURL url then
    throw ("unsupported protocol scheme " ++ quoted scheme ++ "\n")
  let rest := (url.drop (scheme.length + 3)).toString
  let (auth, suffix) := cut rest (fun c => c == '/' || c == '?' || c == '#')
  let info := cutLast? auth '@'
  let hp := (info.map Prod.snd).getD auth
  let user := (info.map Prod.fst).getD ""
  let (username, pw) := cut user (· == ':')
  let redacted := if info.isNone then "" else username ++ (if pw.isEmpty then "" else ":***") ++ "@"
  let bad := fun detail => "parse " ++ quoted (scheme0 ++ "://" ++ redacted ++ hp ++ suffix) ++ ": " ++ detail ++ "\n"
  if url.toList.any ctrl then throw (bad "net/url: invalid control character in URL")
  let (host, tailPort) ← (parseHostPort hp).mapError bad
  if let some c := badEscape false user.toList then throw (bad ("invalid URL escape " ++ quoted c))
  if user.toList.any (fun c => !(c.isAlphanum || safePunct c || ":@".contains c)) then
    throw (bad "net/url: invalid userinfo")
  let (pathQuery, fragment) := cut suffix (· == '#')
  let (path, query) := cut pathQuery (· == '?')
  if let some c := badEscape false path.toList then throw (bad ("invalid URL escape " ++ quoted c))
  if let some c := badEscape false fragment.toList then throw (bad ("invalid URL escape " ++ quoted c))
  let path := escaped path (fun c => "/:@[]".contains c)
  let frag := if fragment.length ≤ 1 then "" else
    "#" ++ escaped (fragment.drop 1).toString (fun c => "/?:@[]".contains c)
  let lead := if auth == "" && path == "" then scheme ++ ":" else scheme ++ "://"
  let shown := lead ++ redacted ++ hp ++ path ++ query ++ frag
  if hp.isEmpty then throw (getError shown "http: no Host in request URL")
  let rawPort := if tailPort.length > 1 then (tailPort.drop 1).toString
                 else if scheme == "https" then "443" else "80"
  let digits := (rawPort.dropWhile (· == '0')).toString
  if digits.length > 5 || digits.toNat?.getD 0 > 65535 then
    throw (getError shown ("dial tcp: address " ++ rawPort ++ ": invalid port"))
  let port := if digits.isEmpty then "0" else digits
  -- net/http accepts an empty hostname with a port and dials the local host.
  -- curl needs a concrete peer name. Fragments are not request-target bytes.
  let peer := if host.isEmpty then "127.0.0.1" else host
  let creds := if info.isNone then "" else escaped user (· == ':') ++ "@"
  let origin := scheme ++ "://" ++ creds ++ peer
  let wire := origin ++ (if tailPort.length > 1 then ":" ++ port else "") ++ path ++
    escaped query (fun c => "/?:@[]".contains c)
  return ⟨scheme, host, port, wire, shown, hp, origin ++ ":" ++ port⟩

private def bytes (s : String) : Bytes := s.toUTF8.data.toList
private abbrev Env := List (Bytes × Bytes)

private def getenv (env : Env) (name : String) : String :=
  let key := bytes name
  ((env.find? (fun e => e.1 == key)).bind (fun e => String.fromUTF8? e.2.toByteArray)).getD ""

private def setting (env : Env) (key : String) : String :=
  let v := getenv env key
  if v.isEmpty then getenv env key.toLower else v

private def unbracket (s : String) : String :=
  if s.startsWith "[" && s.endsWith "]" then ((s.drop 1).dropEnd 1).toString else s

private def exclusions (s : String) : List String :=
  let items := (s.splitOn ",").map fun item =>
    let name := item.trimAscii.toString.toLower
    unbracket (if name.startsWith "*." then (name.drop 1).toString else name)
  if items.contains "*" then ["*"] else items.filter (!·.isEmpty)

-- Routing is delegated to curl on *each* redirect, not short-circuited for
-- the whole transfer based on the first hostname. This matcher classifies the
-- peer for Go-style first-hop diagnostics; it does not authorize a connection.
private def ipv4? (s : String) : Option Nat := do
  let [a, b, c, d] := s.splitOn "." | none
  let octets ← [a,b,c,d].mapM String.toNat?
  if octets.any (· > 255) then none else some (octets.foldl (fun n k => 256*n+k) 0)

private def bypasses (t : Target) (rules : List String) : Bool :=
  let h := if t.host.isEmpty then "127.0.0.1" else (unbracket t.host).toLower
  rules.any fun rule =>
    let dom := if rule.startsWith "." then (rule.drop 1).toString else rule
    if rule == "*" || h == dom || (!dom.isEmpty && h.endsWith ("." ++ dom)) then true
    else
      match rule.splitOn "/" with
      | [ip, bits] =>
        match ipv4? h, ipv4? ip, bits.toNat? with
        | some a, some b, some n =>
          if n > 32 then false else a / 2^(32-n) == b / 2^(32-n)
        | _, _, _ => false
      | _ => false

private def validScheme (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => c.isAlpha && cs.all (fun k => k.isAlphanum || "+-.".contains k)

-- An explicit setting is parsed as a URL (not a bare host:port as in
-- curl's CLI). An unparseable setting leaves the request unproxied.
private def optionProxy (s : String) : Option Target := Id.run do
  if s.isEmpty || s.toList.any ctrl then return none
  let (scheme0, tail) := cut s (· == ':')
  let named := !tail.isEmpty && validScheme scheme0
  let scheme := if named then scheme0.toLower else ""
  let rest := if named then (tail.drop 1).toString else s
  let defPort := match scheme with
    | "http" => "80" | "https" => "443" | "socks5" | "socks5h" => "1080" | _ => "0"
  let tcpScheme := if scheme == "https" then "https" else "http"
  let proxyScheme := if scheme == "socks5" || scheme == "socks5h" then "socks5h" else tcpScheme
  let hasAuth := rest.startsWith "//"
  let (auth, suffix) := if hasAuth then
    cut (rest.drop 2).toString (fun c => c == '/' || c == '?' || c == '#')
    else ("", rest)
  let (path, _) := cut suffix (fun c => c == '?' || c == '#')
  if (badEscape false path.toList).isSome then return none
  if !hasAuth && !named && (cut path (· == '/')).1.contains ':' then return none
  let hp := ((cutLast? auth '@').map Prod.snd).getD auth
  let some (_, tailPort) := (parseHostPort hp).toOption | return none
  let url := tcpScheme ++ "://" ++ (if hp.isEmpty then "127.0.0.1" else auth)
      ++ (if tailPort.isEmpty then ":" ++ defPort else "")
  let some p := (parseURL url).toOption | return none
  return some {p with host := if hp.isEmpty then "" else p.host
                      proxyAddr := proxyScheme ++ (p.proxyAddr.drop tcpScheme.length).toString}

-- Environment proxies, unlike the explicit flag, may use host:port syntax.
private def envProxy (env : Env) (key : String) : Option Target :=
  let s := setting env key
  if s.isEmpty || (s.contains "://" && !isURL s) then none
  else
    let url := if isURL s then s else if s.startsWith "//" then "http:" ++ s else "http://" ++ s
    (parseURL url).toOption

structure Peer where
  name : String
  address : String
  viaProxy : Bool

private def peerOf (t : Target) (p : Option Target) : Peer :=
  let ep := p.getD t
  let host := if ep.host.toLower == "localhost" then "127.0.0.1" else ep.host
  ⟨unbracket ep.host, host ++ ":" ++ ep.port, p.isSome⟩

private structure Route where
  proxyArgs : List String
  noProxy : String
  env : Env
  peer : Peer

private def envEntry (k : String) : Option Target → Env
  | none => []
  | some p => [(bytes k, bytes p.proxyAddr)]

private def routing (t : Target) (proxy noProxy : String) (env : Env) : Except String Route := do
  if proxy.toList.any ctrl || noProxy.contains (Char.ofNat 0) then
    throw (getError t.shown "invalid proxy settings")
  -- Do not inherit curl configuration, key logging, or unrelated credentials.
  -- Keep the caller's trust roots so verified TLS can use a private CA.
  let sslFile := bytes "SSL_CERT_FILE"
  let sslDir := bytes "SSL_CERT_DIR"
  let childEnv := (bytes "LC_ALL", bytes "C") :: env.filter (fun e => e.1 == sslFile || e.1 == sslDir)
  if !proxy.isEmpty then
    let p := if (noProxy.splitOn ",").contains t.authority then none else optionProxy proxy
    return ⟨["--proxy", (p.map Target.proxyAddr).getD ""], "", childEnv, peerOf t p⟩
  let rules := exclusions (setting env "NO_PROXY" ++
    ",localhost,::1,127.0.0.1,127.0.0.0/8")
  let http := envProxy env "HTTP_PROXY"
  let https := envProxy env "HTTPS_PROXY"
  let p := if bypasses t rules then none else if t.scheme == "https" then https else http
  -- curl accepts lowercase http_proxy. Keep both protocol-specific routes
  -- for a scheme-changing redirect; do not fall back to ALL_PROXY.
  return ⟨[], String.intercalate "," rules, childEnv ++ envEntry "http_proxy" http ++
          envEntry "https_proxy" https, peerOf t p⟩

private def curlArgs (t : Target) (r : Route) (insecure : Bool) : List Bytes :=
  (["curl", "-q", "--globoff", "--proto", "=http,https", "--proto-redir", "=http,https",
    "--silent", "--location", "--max-redirs", "9", "--path-as-is", "--compressed",
    "--referer", ";auto", "--user-agent", "gron/dev", "--header", "Accept: application/json",
    "--header", "Accept-Encoding: gzip"] ++ r.proxyArgs ++ ["--noproxy", r.noProxy] ++
   (if insecure then ["--insecure", "--proxy-insecure"] else []) ++ ["--", t.wire]).map bytes

private def curlFailure (t : Target) (ep : Peer) (code : Nat) : String :=
  let p := if ep.viaProxy then "proxyconnect tcp: " else ""
  getError t.shown <| match code with
    | 1 => "unsupported protocol in redirect"
    | 3 => "invalid URL"
    | 5 | 6 => p ++ "dial tcp: lookup " ++ ep.name ++ ": no such host"
    | 7 => p ++ "dial tcp " ++ ep.address ++ ": connect: connection refused"
    | 18 => "unexpected EOF"
    | 28 => p ++ "dial tcp " ++ ep.address ++ ": i/o timeout"
    | 35 => "tls: handshake failure"
    | 47 => "stopped after 10 redirects"
    | 51 | 60 => "tls: failed to verify certificate: x509: certificate signed by unknown authority"
    | 52 => "EOF"
    | 56 => "read: connection reset by peer"
    | 77 => "tls: failed to load certificate authorities"
    | 127 => "could not execute /usr/bin/curl"
    | _ => "HTTP transport failed (curl exit " ++ toString code ++ ")"

private def hIo : .fdIoCap ∈ CoreCaps := .head _
private def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
private def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
private def hProc : .procCap ∈ CoreCaps :=
  .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

private def closeFd (fd : Fd) : FreeSys CoreCaps Unit := do
  let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
  pure ()

private def errnoText : Errno → String
  | .ENOENT => "no such file or directory"
  | .EACCES | .EPERM => "permission denied"
  | .EMFILE => "too many open files"
  | .EIO => "input/output error"
  | .ECHILD => "no child processes"
  | e => "errno " ++ toString e.code

-- Use the OS resolver's configured address in DNS diagnostics, just as
-- the resolver does. Read no environment secrets or unrelated file contents.
private def resolverSuffix : FreeSys CoreCaps String := do
  let .ok fd ← FreeSys.call
    (PolyOp.acquire (.openFile none (bytes "/etc/resolv.conf") {cloexec := true} 0)).toSys hFs
    | return ""
  let buf ← FreeSys.call (PolyOp.observe (.stream fd 16384 none)).toSys hIo
  closeFd fd
  let .ok ba := buf | return ""
  let some contents := String.fromUTF8? ba | return ""
  for line in contents.splitOn "\n" do
    let parts := ((line.replace "\t" " ").splitOn " ").filter (!·.isEmpty)
    if let ("nameserver" :: addr :: _) := parts then
      let ip := if addr.contains ':' then "[" ++ addr ++ "]" else addr
      return " on " ++ ip ++ ":53"
  return ""

private def localError {α : Type} (t : Target) (stage : String) (r : Ret α) : String :=
  getError t.shown <| stage ++ ": " ++ match r with
    | .err e => errnoText e
    | .wouldBlock _ => "resource temporarily unavailable"
    | .ok _ => "incomplete result"

/-- The receive phase owns the read end and child handle. The reap phase owns
    only the child handle, and can publish the body only after successful exit. -/
inductive FetchState where
  | start
  | receive (rd child : Fd) (peer : Peer) (size : Nat) (chunksRev : List ByteArray)
  | reap (child : Fd) (finish : ExitStatus → Except String String)

private abbrev FetchStep := FreeSys CoreCaps (FetchState ⊕ Except String String)

private def failedSetup {α : Type} (t : Target) (stage : String) (r : Ret α) :
    FetchState ⊕ Except String String :=
  match r with
  | .err .EINTR => .inl .start
  | _ => .inr (.error (localError t stage r))

private def launch (t : Target) (r : Route) (insecure : Bool) : FetchStep := do
  let pipes ← FreeSys.call (PolyOp.acquire (.pipe false true)).toSys hIo
  let .ok (rd, wr) := pipes | return failedSetup t "creating curl pipe" pipes
  let dev ← FreeSys.call
    (PolyOp.acquire (.openFile none (bytes "/dev/null") { access := .readWrite, cloexec := true } 0)).toSys hFs
  let .ok nullFd := dev |
    closeFd wr
    closeFd rd
    return failedSetup t "opening /dev/null" dev
  let spec : SpawnSpec := {
    program := bytes "/usr/bin/curl"
    argv := curlArgs t r insecure
    envOverride := some r.env
    fdMap := [(nullFd, 0), (wr, 1), (nullFd, 2)]
    -- Keep the one-shot transport in the CLI's process group so cancellation
    -- of a piped or timed-out CLI also reaches the transfer.
    newProcessGroup := false
  }
  let spawned ← FreeSys.call (PolyOp.acquire (.spawnChild spec)).toSys hProc
  closeFd wr
  closeFd nullFd
  match spawned with
  | .ok child => return .inl (.receive rd child r.peer 0 [])
  | other =>
    closeFd rd
    return failedSetup t "starting /usr/bin/curl" other

private def finishBody (t : Target) (ep : Peer) (size : Nat) (chunksRev : List ByteArray) :
    ExitStatus → Except String String
  | .exited 0 =>
    -- Decode once, after all reads: a UTF-8 scalar can span pipe reads.
    let body := chunksRev.reverse.foldl (· ++ ·) (ByteArray.emptyWithCapacity size)
    match String.fromUTF8? body with
    | some s => .ok s
    | none => .ok (LojitaCtx.Utf8.decodeLossy body.data.toList)
  | .exited n => .error (curlFailure t ep n)
  | .signaled n => .error (getError t.shown ("curl terminated by signal " ++ toString n))

private def readFailed (rd child : Fd) (msg : String) : FetchStep := do
  closeFd rd
  -- The transport may still be waiting for its peer or blocked on stdout.
  let _ ← FreeSys.call (PolyOp.mutate (.signalChild child 9 false)).toSys hProc
  return .inl (.reap child (fun _ => .error msg))

private def step (t : Target) (proxy noProxy : String) (insecure : Bool) : FetchState → FetchStep
  | .start => do
    let env ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
    match env with
    | .ok vars =>
      match routing t proxy noProxy vars with
      | .error msg => return .inr (.error msg)
      | .ok r =>
        -- A URL authority can contain punctuation that cannot be a DNS name.
        if r.peer.name.toList.any (fun c => "<>\"".contains c) then
          let why := (if r.peer.viaProxy then "proxyconnect tcp: " else "") ++
            "dial tcp: lookup " ++ r.peer.name ++ ": no such host"
          return .inr (.error (getError t.shown why))
        else launch t r insecure
    | .err .EINTR => return .inl .start
    | other => return .inr (.error (localError t "reading proxy environment" other))
  | st@(.receive rd child ep size rev) => do
    let r ← FreeSys.call (PolyOp.observe (.stream rd 65536 none)).toSys hIo
    match r with
    | .ok chunk =>
      if chunk.size == 0 then
        closeFd rd
        return .inl (.reap child (finishBody t ep size rev))
      else return .inl (.receive rd child ep (size + chunk.size) (chunk :: rev))
    | .err .EINTR => return .inl st
    | .wouldBlock _ | .err .EAGAIN =>
      let wait ← FreeSys.call (PolyOp.await (.poll [{ fd := rd, events := 1 }] none false)).toSys hIo
      match wait with
      | .ok _ | .err .EINTR => return .inl st
      | other => readFailed rd child (localError t "waiting for curl output" other)
    | other => readFailed rd child (localError t "reading curl output" other)
  | st@(.reap child finish) => do
    let r ← FreeSys.call (PolyOp.observe (.childReap child false)).toSys hProc
    match r with
    | .ok (some c) =>
      closeFd child
      let res := finish c.status
      if let .exited n := c.status then
        if n == 5 || n == 6 then
          if let .error e := res then
            let whereAt ← resolverSuffix
            let suffix := ": no such host\n"
            if e.endsWith suffix then
              return .inr (.error ((e.dropEnd suffix.length).toString ++ whereAt ++ suffix))
      return .inr res
    | .ok none | .err .EINTR | .wouldBlock _ => return .inl st
    | other =>
      closeFd child
      return .inr (.error (localError t "waiting for curl" other))

/-- HTTP(S) GET. A successful transfer returns just the body, regardless of
    status code; redirects and content decoding belong to the transport. The
    explicit proxy flag takes a URL, and noProxy takes a comma-separated curl
    exclusion list. An empty proxy flag selects the HTTP(S) proxy environment.
    Every error is a complete diagnostic (including its terminal line feed). -/
def fetch (url proxy noProxy : String) (insecure : Bool) :
    PosixMachine CoreCaps FetchState (Except String String) :=
  match parseURL url with
  | .error msg => ⟨.start, fun _ => pure (.inr (.error msg))⟩
  | .ok t => ⟨.start, step t proxy noProxy insecure⟩

end Gron.Fetch

import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Posix.Syscall
import LojitaCtx.Io.FsLib
import LojitaCtx.Io.Buf
import LojitaCtx.Io.BufferState
import JsV.Reference
namespace JsV.Driver
open LojitaCtx.Posix LojitaCtx.Io
open JsV.Reference
def hIo : .fdIoCap ∈ CoreCaps := .head _
def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hTty : .ttyCap ∈ CoreCaps := .tail _ (.tail _ (.head _))
def hNet : .netCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.head _)))
def hProc : .procCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
def hClock : .clockCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
def bytes (s : String) : Bytes := s.toUTF8.data.toList
def stringOf (b : Bytes) : String := (String.fromUTF8? b.toByteArray).getD ""
def errStr (e : Errno) : String :=
  let msg := match e with
    | .ENOENT => "No such file or directory" | .EISDIR => "Is a directory"
    | .ENOTDIR => "Not a directory" | .EACCES => "Permission denied"
    | .ELOOP => "Too many levels of symbolic links" | .ENAMETOOLONG => "File name too long"
    | .EPERM => "Operation not permitted" | .EPIPE => "Broken pipe" | .EINTR => "Interrupted system call"
    | _ => "Input/output error"
  msg ++ " (os error " ++ toString e.code ++ ")"
def result {A : Type} : Ret A → Except String A
  | .ok a => .ok a
  | .err e => .error (errStr e)
  | .wouldBlock _ => .error "Resource temporarily unavailable (os error 11)"

def colorOn (fd : Nat) : FreeSys CoreCaps Bool := do
  let t ← FreeSys.call (PolyOp.getAttr (.isatty fd)).toSys hTty
  let r ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
  let es : List (Bytes × Bytes) := match r with | .ok xs => xs | _ => []
  let env := fun k => stringOf ((es.lookup (bytes k)).getD [])
  let force := env "CLICOLOR_FORCE"
  let useColor := match t with | .ok b => b | _ => false
  return (env "NO_COLOR").isEmpty &&
    ((!force.isEmpty && force != "0") || (useColor && env "CLICOLOR" != "0" && env "TERM" != "dumb"))

def initialArgs : FreeSys CoreCaps (List String × String) := do
  let r ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv
  let c ← FreeSys.call (PolyOp.getAttr .cwd).toSys hFs
  return (match r with | .ok xs => xs.map stringOf | _ => [],
    match c with | .ok p => stringOf p | _ => "/work")

def canonWalk : Nat → Nat → List String → List String → FreeSys CoreCaps String
  | _, _, stack, [] => pure ("/" ++ String.intercalate "/" stack.reverse)
  | 0, _, stack, rest => pure ("/" ++ String.intercalate "/" (stack.reverse ++ rest))
  | n+1, links, stack, part::rest => do
    if part.isEmpty || part == "." then return ← canonWalk n links stack rest
    if part == ".." then return ← canonWalk n links (stack.drop 1) rest
    let next := part::stack
    let path := "/" ++ String.intercalate "/" next.reverse
    if links < 40 then
      let r ← FreeSys.call (PolyOp.getAttr (.readlink none (bytes path))).toSys hFs
      if let .ok v := r then
        let dest := stringOf v
        return ← canonWalk n (links+1) (if dest.startsWith "/" then [] else stack) (dest.splitOn "/" ++ rest)
    return ← canonWalk n links next rest

def canonical (cwd path : String) :=
  canonWalk (41*4096) 0 [] ((if path.startsWith "/" then path else cwd ++ "/" ++ path).splitOn "/")

structure HttpSpec where
  uri : String
  timeout : Nat := 30000
  connectTimeout : Nat := 10000
  insecure : Bool := false
  cacert : Option String := none
  redirects : Nat := 10
  referrer : Option String := none
  deriving Inhabited
def urlText (s : String) : String :=
  let (org,p) := uriParts s
  if org.isEmpty then s else org ++ p
def httpErr (q : HttpSpec) := "error sending request for url (" ++ urlText q.uri ++ ")"
def httpDecodeErr (q : HttpSpec) := "error decoding response body for url (" ++ urlText q.uri ++ ")"
def address? (s : String) : Option Nat := do
  if s == "localhost" then return 0x7f000001
  let nums ← (s.splitOn ".").mapM String.toNat?
  if nums.length != 4 || !(nums.all (· < 256)) then none else some (nums.foldl (fun a n => a*256+n) 0)
def closeFree (fd : Fd) : FreeSys CoreCaps Unit := do
  let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
  return ()
def ready (fd event ms : Nat) : FreeSys CoreCaps Bool := do
  let r ← FreeSys.call (PolyOp.await (.poll [⟨fd,event⟩] (some ms) false)).toSys hIo
  match r with
  | .ok es => return es.any (fun e => e != 0)
  | _ => return false
def nowMs : FreeSys CoreCaps Nat := do
  let r ← FreeSys.call (PolyOp.getAttr (.clock false)).toSys hClock
  match r with
  | .ok n => return (show Nat from n) / 1000000
  | _ => return 0

def untilLF (bs : Bytes) : Bytes × Bytes :=
  let (line, rest) := bs.span (· != 10)
  (line,rest.drop 1)
def headerLength : Bytes → Nat
  | 13::10::13::10::_ => 4
  | _::xs => let n := headerLength xs; if n == 0 then 0 else n+1
  | [] => 0
def parseHex (xs : Bytes) : Option Nat := do
  let ds ← (xs.takeWhile (fun c => c != 59 && c != 13)).mapM digitHex
  if ds.isEmpty then none else some (ds.foldl (fun a d => a*16+d) 0)
def dechunk : Nat → Bytes → Option Bytes
  | 0, _ => none
  | n+1, xs => do
    let (line,bs) := untilLF xs
    let len ← parseHex line
    if len == 0 then some [] else
      if len+2 > bs.length then none else do
        let more ← dechunk n (bs.drop (len+2))
        return bs.take len ++ more
def body? (bs : Bytes) (eof : Bool) : Option Bytes := do
  let h := headerLength bs
  if h == 0 then return ← none
  let hdr := (stringOf (bs.take h)).toLower
  let data := bs.drop h
  if hdr.contains "transfer-encoding: chunked" then dechunk (data.length+1) data
  else if let some ln := (hdr.splitOn "\r\n").find? (·.startsWith "content-length:") then
    let some n := (ln.drop 15).trimAscii.toString.toNat? | none
    if data.length >= n then some (data.take n) else none
  else if eof then some data else none

def secondsText (ms : Nat) :=
  let frac := toString (1000 + ms%1000)
  toString (ms/1000) ++ "." ++ (frac.drop 1).toString

-- Socket and file resources stay in-process. A host TLS/DNS client provides the
-- encrypted channel for HTTPS and the system resolver for nonnumeric hosts.
-- It sees only a single URL and writes bytes; schema parsing never leaves Lean.
def openTransport (q : HttpSpec) : FreeSys CoreCaps (Option (Fd × Fd)) := do
  let .ok (outFd,tx) ← FreeSys.call (PolyOp.acquire (.pipe false true)).toSys hIo | return none
  let .ok nullFd ← FreeSys.call (PolyOp.acquire (.openFile none (bytes "/dev/null")
    {access := .readWrite,cloexec := true} 0)).toSys hFs |
    let _ ← closeFree outFd
    let _ ← closeFree tx
    return none
  let args := ["curl","--disable","--silent","--globoff","--location","--max-redirs",toString q.redirects,
      "--proto","=http,https","--proto-redir","=http,https","--max-time",secondsText q.timeout,
      "--connect-timeout",secondsText q.connectTimeout] ++
    (if q.insecure then ["--insecure"] else []) ++
    (match q.cacert with | none => [] | some p => ["--cacert",p]) ++ ["--",q.uri]
  let mut proc : Option Fd := none
  for path in ["/usr/bin/curl","/usr/local/bin/curl","/bin/curl"] do
    if proc.isNone then
      let available ← FreeSys.call (PolyOp.getAttr (.access none (bytes path) 1 false)).toSys hFs
      if let .ok _ := available then
        let spec : SpawnSpec := {program := bytes path, argv := args.map bytes, fdMap := [(nullFd,0),(tx,1),(nullFd,2)]}
        let child ← FreeSys.call (PolyOp.acquire (.spawnChild spec)).toSys hProc
        if let .ok fd := child then proc := some fd
  let _ ← closeFree tx
  let _ ← closeFree nullFd
  match proc with
  | some fd => return some (fd,outFd)
  | none =>
    let _ ← closeFree outFd
    return none

def redirect? (uri : String) (bs : Bytes) : Option String := do
  let len := headerLength bs
  guard (len > 0)
  let lines := (stringOf (bs.take len)).splitOn "\r\n"
  let st ← ((lines.headD "").splitOn " ")[1]?
  guard (["301","302","303","307","308"].contains st)
  let hdr ← lines.find? (fun ln => ln.toLower.startsWith "location:")
  let dest := (hdr.drop 9).trimAscii.toString
  guard (!dest.isEmpty)
  return joinURI uri dest

inductive HttpState where
  | start
  | send (fd deadline : Nat) (rest : Bytes)
  | recv (fd deadline : Nat) (acc : ByteArray)
  | channel (proc fd : Fd) (st : ReadProgress)
  | follow (uri : String) (ttl : Nat)

def httpStep (q : HttpSpec) : HttpState → FreeSys CoreCaps (HttpState ⊕ Except String Bytes)
  | .start => do
    let (origin,target) := uriParts q.uri
    let authority := (origin.drop 7).toString
    let path := (target.dropPrefix "/").toString
    let (h,p) := splitFirst authority ":"
    if q.timeout == 0 || q.uri.toUTF8.data.any (fun b => b < 32 || b == 127) then return .inr (.error (httpErr q))
    if q.uri.startsWith "https://" || (address? h).isNone then
      if let some (proc,fd) ← openTransport q then
        return .inl (.channel proc fd ((readAll hIo {fd}).init))
      return .inr (.error (httpErr q))
    let addr := (address? h).getD 0
    let port := p.toNat?.getD 80
    let start ← nowMs
    let .ok fd ← FreeSys.call (PolyOp.acquire (.socket .inet .stream true true)).toSys hNet | return .inr (.error (httpErr q))
    let conn ← FreeSys.call (PolyOp.setAttr (.sockConnect fd (.addr (.ipv4 addr port)))).toSys hNet
    let connected ← match conn with
      | .ok _ => pure true
      | .wouldBlock _ | .err (.other 115) | .err .EAGAIN => do
        if !(← ready fd 4 (min q.timeout q.connectTimeout)) then pure false else
          let e ← FreeSys.call (PolyOp.observe (.sockError fd)).toSys hNet
          pure (match e with | .ok n => (show Nat from n) == 0 | _ => false)
      | _ => pure false
    if !connected then
      let _ ← closeFree fd
      return .inr (.error (httpErr q))
    let refer := match q.referrer with
      | some url => "referer: " ++ url ++ "\r\n"
      | none => ""
    return .inl (.send fd (start+q.timeout)
      (bytes ("GET /" ++ path ++ " HTTP/1.1\r\naccept: */*\r\n" ++ refer ++ "host: " ++ authority ++ "\r\n\r\n")))
  | .send fd deadline rest => do
    if rest.isEmpty then return .inl (.recv fd deadline ByteArray.empty)
    let now ← nowMs
    if now ≥ deadline || !(← ready fd 4 (deadline-now)) then
      let _ ← closeFree fd
      return .inr (.error (httpErr q))
    let r ← FreeSys.call (PolyOp.mutate (.stream fd rest.toByteArray none)).toSys hIo
    match r with
    | .ok n => return .inl (.send fd deadline (rest.drop n))
    | .wouldBlock _ | .err .EINTR => return .inl (.send fd deadline rest)
    | _ =>
      let _ ← closeFree fd
      return .inr (.error (httpErr q))
  | .recv fd deadline acc => do
    let now ← nowMs
    if now ≥ deadline || !(← ready fd 1 (deadline-now)) then
      let _ ← closeFree fd
      return .inr (.error (httpErr q))
    let r ← FreeSys.call (PolyOp.observe (.stream fd 65536 none)).toSys hIo
    match r with
    | .ok more =>
      let more : ByteArray := more
      let all := acc ++ more
      if let some dest := redirect? q.uri all.data.toList then
        let _ ← closeFree fd
        if q.redirects == 0 || !(dest.startsWith "http://" || dest.startsWith "https://") then return .inr (.error (httpErr q))
        return .inl (.follow dest (deadline-now))
      if let some b := body? all.data.toList more.isEmpty then
        let _ ← closeFree fd
        return .inr (.ok b)
      if more.isEmpty then
        let _ ← closeFree fd
        return .inr (.error (httpDecodeErr q))
      return .inl (.recv fd deadline all)
    | .wouldBlock _ | .err .EINTR => return .inl (.recv fd deadline acc)
    | _ =>
      let _ ← closeFree fd
      return .inr (.error (httpErr q))

  | .follow _ _ => pure (.inr (.error (httpErr q)))
  | .channel proc fd st => do
    match ← (readAll hIo {fd}).step st with
    | .inl t => return .inl (.channel proc fd t)
    | .inr (res,_) =>
      let _ ← closeFree fd
      let status ← FreeSys.call (PolyOp.observe (.childReap proc false)).toSys hProc
      let _ ← closeFree proc
      match status,res with
      | .ok (some {status := .exited 0, ..}), .ok data => return .inr (.ok data)
      | _,_ => return .inr (.error (httpErr q))

inductive Action (S : Type) where
  | halt (rc : UInt32)
  | next (s : S)
  | file (p : String) (k : Except String Bytes → S)
  | canonicalPath (cwd path : String) (k : String → S)
  | http (q : HttpSpec) (k : Except String Bytes → S)
  | print (fd : Fd) (msg : String) (s : S)
  | diagnostic (fd : Fd) (plain colored : String) (s : S)
inductive State (S : Type) where
  | run (s : S)
  | reading (p : String) (k : Except String Bytes → S) (st : Option (Fd × ReadProgress))
  | fetching (q : HttpSpec) (k : Except String Bytes → S) (st : HttpState)
  | writing (s : S) (st : WriteProgress)

def drive {S : Type} (s₀ : S) (request : S → Action S) : PosixMachine CoreCaps (State S) UInt32 where
  init := .run s₀
  step := fun
    | .run s => match request s with
      | .next s' => pure (.inl (.run s'))
      | .halt rc => pure (.inr rc)
      | .file p k => pure (.inl (.reading p k none))
      | .canonicalPath cwd p k => do
        let path ← canonical cwd p
        let present ← FreeSys.call (PolyOp.getAttr (.access none (bytes path) 0 false)).toSys hFs
        let path := match present with | .err .ENOENT => "" | _ => path
        return .inl (.run (k path))
      | .http q k => pure (.inl (.fetching q k .start))
      | .diagnostic fd plain colored next => do
        let on ← colorOn fd
        return .inl (.writing next ((writeAll hIo {fd,remaining := bytes (if on then colored else plain)}).init))
      | .print fd m next => pure (.inl (.writing next ((writeAll hIo {fd, remaining := bytes m}).init)))
    | .reading p k st => do
      match ← (FsLib.readFileAll hIo hFs (bytes p)).step st with
      | .inl next => return .inl (.reading p k next)
      | .inr fin => return .inl (.run (k (result fin)))
    | .fetching q k st => do
      match ← httpStep q st with
      | .inl (.follow uri ttl) =>
        let origin := (uriParts q.uri).1
        let referrer := if origin == (uriParts uri).1 && !origin.contains '@' then some (urlText q.uri) else none
        return .inl (.fetching {q with uri, referrer, timeout := ttl, redirects := q.redirects-1} k .start)
      | .inl next => return .inl (.fetching q k next)
      | .inr fin => return .inl (.run (k fin))
    | .writing s st => do
      match ← (writeAll hIo {fd := 1,remaining := []}).step st with
      | .inl next => return .inl (.writing s next)
      | .inr _ => return .inl (.run s)

end JsV.Driver

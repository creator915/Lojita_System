import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
namespace Surgeon.PluginHttp
open LojitaCtx.Posix

def responseLimit : Nat := 256*1024

inductive Failure where
  | reason (message : String)
  | http (status : Nat)

structure Target where
  private mk ::
  url : String

private def portOK (s : String) : Bool :=
  s.length ≤ 5 && s.toNat?.any (fun n => 0 < n && n ≤ 65535)

private def authorityOK (s : String) : Bool :=
  if s.startsWith "[" then
    match ((s.drop 1).toString.splitOn "]") with
    | [ip, suffix] =>
      ip.contains ':' && ip.toList.all (fun c => c.isHexDigit || c == ':' || c == '.') &&
      (suffix.isEmpty || (suffix.startsWith ":" && portOK (suffix.drop 1).toString))
    | _ => false
  else
    let domain := fun (v : String) =>
      !v.isEmpty && v.toList.all fun c => c.isAlphanum || c == '.' || c == '-'
    match s.splitOn ":" with
    | [host] => domain host
    | [host, port] => domain host && portOK port
    | _ => false

private def trimSlash (s : String) := String.ofList ((s.toList.reverse.dropWhile (· == '/')).reverse)

-- Repository convention: <base>/main/plugins.json. Also accept an explicit plugins.json.
-- An exact github.com owner/repo base names that repository's raw main branch.
def prepare (s : String) : Except Failure Target := do
  let invalid := Failure.reason "builder error: invalid HTTP(S) URL"
  if !(s.contains "://") && !s.contains ":" then
    throw (.reason "builder error: relative URL without a base")
  if s.utf8ByteSize > 2048 || s.toList.any (fun c => c.toNat ≤ 32 || c.toNat ≥ 127 || c == '\\') then
    throw invalid
  let [scheme, rest] := s.splitOn "://"
    | throw (.reason "builder error: relative URL without a base")
  let proto := scheme.toLower
  if proto != "https" && proto != "http" then
    throw (.reason ("builder error for url (" ++ trimSlash s ++ "/main/plugins.json): URL scheme is not allowed"))
  let baseAndQuery := (rest.splitOn "#").headD ""
  let parts := baseAndQuery.splitOn "?"
  let path := trimSlash (parts.headD "")
  let suffix := if parts.tail.isEmpty then "" else "?" ++ String.intercalate "?" parts.tail
  let host :: dirs := path.splitOn "/" | throw invalid
  if !authorityOK host then throw invalid
  let base := proto ++ "://" ++ path
  let url := if path.endsWith "/plugins.json" then base else
    match host.toLower, dirs with
    | "github.com", [owner, repo] =>
      "https://raw.githubusercontent.com/" ++ owner ++ "/" ++ repo ++ "/main/plugins.json"
    | _, _ => base ++ "/main/plugins.json"
  return ⟨url ++ suffix⟩

private def hIo : .fdIoCap ∈ CoreCaps := .head _
private def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
private def hClock : .clockCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
private def hProc : .procCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

private abbrev F := FreeSys CoreCaps
private def b (s : String) := s.toUTF8.data.toList
private def closeFd (fd : Fd) : F Unit := do
  let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
  return ()

private def spawn (u : Target) : F (Option (Fd × Fd)) := do
  let .ok (rd, wr) ← FreeSys.call (PolyOp.acquire (.pipe false true)).toSys hIo | return none
  let failPipe := do closeFd wr; closeFd rd; pure none
  let .ok () ← FreeSys.call (PolyOp.setAttr (.nonblock rd true)).toSys hIo | failPipe
  let .ok nullFd ← FreeSys.call (PolyOp.acquire (.openFile none (b "/dev/null")
      { access := .readWrite, cloexec := true } 0)).toSys hFs | failPipe
  let args := ["curl", "-q", "--silent", "--globoff", "--noproxy", "*", "--proto", "=http,https",
    "--proto-redir", "=http,https", "--max-redirs", "0", "--connect-timeout", "3", "--max-time", "8",
    "--max-filesize", toString responseLimit, "--write-out", "%{http_code}", "--", u.url]
  let spec : SpawnSpec := {
    program := b "/usr/bin/curl"
    argv := args.map b
    envOverride := some []
    fdMap := [(nullFd,0),(wr,1),(nullFd,2)]
    newProcessGroup := true }
  let child ← FreeSys.call (PolyOp.acquire (.spawnChild spec)).toSys hProc
  closeFd wr
  closeFd nullFd
  match child with
  | .ok fd => return some (fd, rd)
  | _ => closeFd rd; return none

private def connectError (u : Target) (detail : String) : Failure :=
  .reason ("error sending request for url (" ++ u.url ++ "): " ++ detail)

private def exitedError (u : Target) (rc : Nat) : Failure :=
  match rc with
  | 6 => connectError u "error trying to connect: dns error: failed to lookup address information: Name or service not known"
  | 7 => connectError u "error trying to connect: tcp connect error: Connection refused (os error 111)"
  | 28 => connectError u "operation timed out"
  | 63 => .reason "response exceeds byte limit"
  | 127 => .reason "HTTP transport unavailable (/usr/bin/curl)"
  | _ => connectError u ("curl exit status " ++ toString rc)

abbrev Reply := Except Failure String

-- The status is the final *three* subprocess bytes, not text searched for in the body.
-- This decoder is reached only after that specific child's successful exit.
def unpack (bytes : Bytes) : Reply := do
  if bytes.length > responseLimit + 3 then throw (.reason "response exceeds byte limit")
  let d :: c :: b1 :: body := bytes.reverse | throw (.reason "missing HTTP status")
  if [b1,c,d].any (fun x => x < 48 || x > 57) then throw (.reason "invalid HTTP status")
  let status := ((b1.toNat-48)*10 + (c.toNat-48))*10 + (d.toNat-48)
  if status < 100 || status > 599 then throw (.reason "invalid HTTP status")
  if status < 200 || status ≥ 300 then throw (.http status)
  let some txt := String.fromUTF8? body.reverse.toByteArray | throw (.reason "response is not UTF-8")
  return txt

inductive State where
  | start
  | reading (child rd : Fd) (deadline count : Nat) (chunks : List Bytes)
  | waiting (child : Fd) (deadline : Nat) (chunks : List Bytes)
  | aborted (child : Fd) (error : Failure)

private abbrev Step := F (Sum State Reply)

private def abort (child : Fd) (rd : Option Fd) (why : Failure) : Step := do
  if let some fd := rd then closeFd fd
  let killed ← FreeSys.call (PolyOp.mutate (.signalChild child 9 true)).toSys hProc
  if let .err _ := killed then
    let _ ← FreeSys.call (PolyOp.mutate (.signalChild child 9 false)).toSys hProc
    pure ()
  return .inl (.aborted child why)

private def remainingMs (deadline : Nat) : F Nat := do
  let .ok (now : Nat) ← FreeSys.call (PolyOp.getAttr (.clock false)).toSys hClock | return 0
  return (deadline - now + 999999) / 1000000

private def readRound (u : Target) (child rd : Fd) (deadline count : Nat) (chunks : List Bytes) : Step := do
  let ms ← remainingMs deadline
  let timeout := connectError u "operation timed out"
  if ms == 0 then return ← abort child (some rd) timeout
  let retry : Sum State Reply := .inl (.reading child rd deadline count chunks)
  match ← FreeSys.call (PolyOp.await (.poll [⟨rd,1⟩] (some ms) false)).toSys hIo with
  | .err .EINTR => return retry
  | .ok masks =>
    if !masks.any (· != 0) then return ← abort child (some rd) timeout
    let cap := min 8192 (responseLimit + 4 - count)
    match ← FreeSys.call (PolyOp.observe (.stream rd cap none)).toSys hIo with
    | .ok bs =>
      if bs.size == 0 then
        closeFd rd
        return .inl (.waiting child deadline chunks)
      if bs.size > cap || count + bs.size > responseLimit + 3 then
        return ← abort child (some rd) (.reason "response exceeds byte limit")
      return .inl (.reading child rd deadline (count + bs.size) (bs.data.toList :: chunks))
    | .err .EINTR | .err .EAGAIN | .wouldBlock _ => return retry
    | _ => abort child (some rd) (.reason "failed to read HTTP response")
  | _ => abort child (some rd) (.reason "failed to wait for HTTP response")

private def waitRound (u : Target) (child : Fd) (deadline : Nat) (chunks : List Bytes) : Step := do
  let ms ← remainingMs deadline
  if ms == 0 then return ← abort child none (connectError u "operation timed out")
  let retry : Sum State Reply := .inl (.waiting child deadline chunks)
  match ← FreeSys.call (PolyOp.observe (.childReap child true)).toSys hProc with
  | .err .EINTR => return retry
  | .ok none =>
    let _ ← FreeSys.call (PolyOp.await (.poll [] (some (min 10 ms)) false)).toSys hIo
    return retry
  | .ok (some st) =>
    closeFd child
    match st.status with
    | .exited 0 => return .inr (unpack chunks.reverse.flatten)
    | .exited rc => return .inr (.error (exitedError u rc))
    | .signaled _ => return .inr (.error (.reason "HTTP transport interrupted"))
  | _ => abort child none (.reason "failed to reap HTTP transport")

def fetch (u : Target) : PosixMachine CoreCaps State Reply :=
  ⟨.start, fun
    | .start => do
      let .ok (now : Nat) ← FreeSys.call (PolyOp.getAttr (.clock false)).toSys hClock
        | return .inr (.error (.reason "monotonic clock unavailable"))
      let some (child, rd) ← spawn u | return .inr (.error (.reason "HTTP transport unavailable (/usr/bin/curl)"))
      return .inl (.reading child rd (now + 10000000000) 0 [])
    | .reading child rd dl n chunks => readRound u child rd dl n chunks
    | .waiting child dl chunks => waitRound u child dl chunks
    | .aborted child why => do
      match ← FreeSys.call (PolyOp.observe (.childReap child false)).toSys hProc with
      | .err .EINTR | .err .EAGAIN | .wouldBlock _ | .ok none => return .inl (.aborted child why)
      | _ => closeFd child; return .inr (.error why)⟩

end Surgeon.PluginHttp

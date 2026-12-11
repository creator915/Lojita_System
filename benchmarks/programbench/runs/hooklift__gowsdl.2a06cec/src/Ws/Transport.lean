import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import LojitaCtx.Oracle.PosixFunctor
import Ws.SystemAccess
import Ws.Location
namespace Ws.Transport
open LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle
open Ws.SystemAccess Ws.Location

def hProc : .procCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

def close (fd : Fd) : FreeSys CoreCaps Unit := do
  let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
  return ()

def exchange (fd : Fd) (data : Bytes) :=
  chain (writeAll hIo {fd, remaining := data}) fun _ =>
    chain (PosixMachine.ofFree (FreeSys.call
        (PolyOp.release (.sockHalf fd false true)).toSys hNet)) fun _ =>
      (readAll hIo {fd}).map (fun (r,_) => match r with
        | .ok out => out
        | _ => [])

-- A direct, shell-free stream adapter for platform services outside the
-- narrow waist (name resolution and the TLS record layer).
def channel (program : String) (args : List String) : FreeSys CoreCaps (Option (Fd × Fd × Fd)) := do
  let .ok (p,c) ← FreeSys.call (PolyOp.acquire (.socketPair false false true)).toSys hNet
    | return none
  let .ok (q,d) ← FreeSys.call (PolyOp.acquire (.socketPair false false true)).toSys hNet
    | close p; close c; return none
  let spec : SpawnSpec :=
    { program := bytes program, argv := (program :: args).map bytes,
      fdMap := [(c,0),(d,1),(d,2)], newProcessGroup := true }
  let res ← FreeSys.call (PolyOp.acquire (.spawnChild spec)).toSys hProc
  close c
  close d
  let .ok child := res | close p; close q; return none
  return some (p,q,child)

def stream (program : String) (args : List String) (data : Bytes) :=
  chain (PosixMachine.ofFree (channel program args)) fun
    | none => PosixMachine.doneOr (.inl (none : Option Bytes))
    | some (p,q,c) => PosixMachine.doneOr <| .inr <|
      chain (writeAll hIo {fd := p,remaining := data}) fun _ =>
        chain (PosixMachine.ofFree (close p)) fun _ =>
          chain (readAll hIo {fd := q}) fun (output,_) =>
            PosixMachine.ofFree (A := Option Bytes) do
              close q
              let _ ← FreeSys.call (PolyOp.observe (.childReap c false)).toSys hProc
              close c
              return some (match output with | .ok bs => bs | _ => [])

def dnsFailure (u : Url) (config : Except String Bytes) : String :=
  let resolver := match config with
    | .error _ => ""
    | .ok bs =>
      let line := ((decode bs).splitOn "\n").reverse.find? (·.startsWith "nameserver")
      ((line.getD "").drop 10).toString.trimAscii.toString
  let msg := if resolver.isEmpty then ": no such host" else
    " on " ++ resolver ++ ":53: dial udp " ++ resolver ++ ":53: connect: network is unreachable"
  u.err ("dial tcp: lookup " ++ u.host ++ msg)

def address (u : Url) :=
  let ip := if u.host == "localhost" then some 0x7f000001
    else if u.host.isEmpty then some 0 else ipv4 u.host
  PosixMachine.doneOr <| match ip with
    | some n => .inl (Except.ok (SockAddr.ipv4 n u.port) : Except String SockAddr)
    | none =>
      if u.host == "[::1]" then .inl (.ok (.ipv6 (List.replicate 15 0 ++ [1]) u.port))
      else .inr <|
        chain (stream "/usr/bin/getent" ["ahostsv4",u.host] []) fun r =>
          let value := ((decode (r.getD [])).splitOn " ").headD ""
          (readLocal "/etc/resolv.conf").map fun cfg =>
            match ipv4 value with
            | some n => .ok (.ipv4 n u.port)
            | none => .error (dnsFailure u cfg)

def connect (addr : SockAddr) : FreeSys CoreCaps (Ret Fd) := do
  let domain := match addr with
    | .ipv6 .. => SockDomain.inet6
    | _ => SockDomain.inet
  let .ok fd ← FreeSys.call (PolyOp.acquire (.socket domain .stream false true)).toSys hNet
    | return .err .ECONNREFUSED
  let r ← FreeSys.call (PolyOp.setAttr (.sockConnect fd (.addr addr))).toSys hNet
  match r with
  | .ok _ => return .ok fd
  | .err e => close fd; return .err e
  | _ => close fd; return .err .ETIMEDOUT

def tcpError (u : Url) (e : Errno) :=
  u.err ("dial tcp " ++ u.tcpName ++ ": connect: " ++ strError e)

abbrev Response := Except String Bytes

def plain (u : Url) (addr : SockAddr) :=
  (FsLib.withFd hIo (connect addr) fun fd =>
    (exchange fd (bytes u.request)).map (fun bs => Ret.ok bs)).map fun r =>
    match r with
    | .ok bs => (Except.ok bs : Response)
    | .err e => .error (tcpError u e)
    | _ => .error (u.err "EOF")

def secure (u : Url) (skip : Bool) (addr : SockAddr) :=
  let verify := if skip then [] else
    ["-verify_return_error", if (ipv4 u.host).isSome then "-verify_ip" else "-verify_hostname", u.host]
  let args := ["s_client","-quiet","-connect",u.host ++ ":" ++ toString u.port,"-servername",u.host] ++ verify
  chain (stream "/usr/bin/openssl" args (bytes u.request)) fun
    | none =>
      let fallback := (FsLib.withFd hIo (connect addr) fun _ =>
        PosixMachine.ofFree (.pure (Ret.ok ()))).map fun
          | .err e => (Except.error (tcpError u e) : Response)
          | _ => .error (u.err "TLS unavailable")
      PosixMachine.doneOr (.inr fallback)
    | some out =>
      let s := decode out
      let result : Response :=
        match s.splitOn "HTTP/1." with
        | _ :: h :: tail => .ok (bytes ("HTTP/1." ++ String.intercalate "HTTP/1." (h::tail)))
        | _ =>
          if s.contains "wrong version number" then .error (u.err "http: server gave HTTP response to HTTPS client")
          else if s.contains "certificate" then .error (u.err "tls: failed to verify certificate")
          else .error (tcpError u .ECONNREFUSED)
      PosixMachine.doneOr (.inl result)

def download (u : Url) (skip : Bool) :=
  PosixMachine.doneOr <| match u.check with
    | some err => .inl (Except.error err : Response)
    | none => .inr <|
      chain (address u) fun
        | .error err => PosixMachine.doneOr (.inl (Except.error err : Response))
        | .ok addr =>
          PosixMachine.doneOr <| .inr <| choose <|
            if u.proto == "https" then .inl (secure u skip addr)
            else .inr (plain u addr)

end Ws.Transport

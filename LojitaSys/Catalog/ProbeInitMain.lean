import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Oracle.PosixFunctor
import Ownership.PosixFunctor
import LojitaSys.Scope.ScopedPath
import LojitaSys.Chassis.JsonRpc
import LojitaSys.Chassis.BoundedIo
import LojitaSys.Catalog.WorkdirIo

namespace LojitaSys.Catalog.ProbeInitMain
open LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle Ownership.PosixFunctor
open LojitaSys.Scope.ScopedPath LojitaSys.Chassis.JsonRpc LojitaSys.Chassis.BoundedIo
open LojitaSys.Catalog.WorkdirIo

private def hIo    : .fdIoCap   ∈ CoreCaps := .head _
private def hFs    : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
private def hNet   : .netCap    ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.head _)))
private def hClock : .clockCap  ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
private def hEnv   : .envCap    ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
private def hProc  : .procCap   ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

private def b (s : String) : Bytes := utf8 s

private def workRoot : Bytes := b "/work"
private def planFilePath : Bytes := b "/opt/lojita_probe/plan.json"
private def eventsFilePath : Bytes := b "/opt/lojita_probe/events.out"

/- ## 1. Plan JSON Parsing -/

private structure ProbePlan where
  targetExe      : Bytes := b "/workspace/executable"
  targetArgs     : List Bytes := []
  timeoutMs      : Nat := 30000
  gitOps         : List GitFixtureOp := []
  mockHttpPort   : Nat := 0
  mockHttpRoutes : List MockHttpRoute := []
  loopbackProbes : List LoopbackProbe := []
  timedFsEvents  : List TimedFsEvent := []
  deriving Repr, Inhabited

private def jField? (jv : JVal) (k : String) : Option JVal :=
  match jv with
  | .obj fs => (fs.find? (fun p => p.1 == b k)).map Prod.snd
  | _       => none

private def jStrD (jv : JVal) (k : String) (d : String := "") : String :=
  match jField? jv k with
  | some (.str s) => bytesToStr s
  | _             => d

private def jNatD (jv : JVal) (k : String) (d : Nat := 0) : Nat :=
  match jField? jv k with
  | some (.num raw) => (LojitaSys.Chassis.JsonRpc.parseNatBytes raw).getD d
  | _               => d

private def jBoolD (jv : JVal) (k : String) (d : Bool := false) : Bool :=
  match jField? jv k with
  | some (.bool v) => v
  | _              => d

private def jStrList (jv : JVal) (k : String) : List String :=
  match jField? jv k with
  | some (.arr xs) => xs.filterMap fun | .str s => some (bytesToStr s) | _ => none
  | _              => []

private def parseGitOp (jv : JVal) : Option GitFixtureOp :=
  let op := jStrD jv "op"
  if op.isEmpty then none
  else some {
    op     := op
    dirRel := jStrD jv "dirRel"
    arg1   := jStrD jv "arg1"
    arg2   := jStrD jv "arg2"
  }

private def parseMockRoute (jv : JVal) : Option MockHttpRoute :=
  some {
    path        := jStrD jv "path" "/"
    method      := jStrD jv "method" ""
    status      := jNatD jv "status" 200
    contentType := jStrD jv "contentType" "text/plain"
    headers     := jStrList jv "headers"
    body        := jStrD jv "body" ""
    isBase64    := jBoolD jv "isBase64" false
    delayMs     := jNatD jv "delayMs" 0
  }

private def parseLoopbackProbe (jv : JVal) : Option LoopbackProbe :=
  let p := jNatD jv "port" 0
  if p == 0 then none
  else some {
    delayMs         := jNatD jv "delayMs" 300
    port            := p
    request         := jStrD jv "request" ""
    isBase64        := jBoolD jv "isBase64" false
    readTimeoutMs   := jNatD jv "readTimeoutMs" 2000
    stopTargetAfter := jBoolD jv "stopTargetAfter" false
  }

private def parseTimedFsEvent (jv : JVal) : Option TimedFsEvent :=
  let op := jStrD jv "op"
  let p  := jStrD jv "path"
  if op.isEmpty || p.isEmpty then none
  else some {
    delayMs  := jNatD jv "delayMs" 300
    op       := op
    path     := p
    destPath := jStrD jv "destPath" ""
    content  := jStrD jv "content" ""
    isBase64 := jBoolD jv "isBase64" false
  }

private def parseProbePlan (raw : Bytes) : Option ProbePlan :=
  match parseJson raw with
  | none => none
  | some jv =>
    let gOps := match jField? jv "gitOps" with
      | some (.arr xs) => xs.filterMap parseGitOp | _ => []
    let routes := match jField? jv "mockHttpRoutes" with
      | some (.arr xs) => xs.filterMap parseMockRoute | _ => []
    let probes := match jField? jv "loopbackProbes" with
      | some (.arr xs) => xs.filterMap parseLoopbackProbe | _ => []
    let fsEvs := match jField? jv "timedFsEvents" with
      | some (.arr xs) => xs.filterMap parseTimedFsEvent | _ => []
    some {
      targetExe      := b (jStrD jv "targetExe" "/workspace/executable")
      targetArgs     := (jStrList jv "targetArgs").map b
      timeoutMs      := jNatD jv "timeoutMs" 30000
      gitOps         := gOps
      mockHttpPort   := jNatD jv "mockHttpPort" 0
      mockHttpRoutes := routes
      loopbackProbes := probes
      timedFsEvents  := fsEvs
    }

/- ## 2. Safe `/work` Path & Declarative Zero-Shell Git Fixture Runner -/

private def mkdirIfMissingFree (path : Bytes) : FreeSys CoreCaps Unit := do
  let _ ← FreeSys.call (PolyOp.mutate (.graph (.mkdir none path 0o755))).toSys hFs
  pure ()

private def ensureRelDirFree (relStr : String) : FreeSys CoreCaps (Except Bytes Bytes) := do
  if relStr.isEmpty then return .ok workRoot
  match ScopedRelPath.ofBytes (b relStr) with
  | none => return .error (b "INVALID_DIR_REL: " ++ b relStr)
  | some rel =>
    let mut cur := workRoot
    for seg in rel.segments do
      cur := joinPath cur seg.bytes
      mkdirIfMissingFree cur
    return .ok cur

private def resolveSafeWorkPath (relStr : String) : Except Bytes Bytes :=
  match ScopedRelPath.ofBytes (b relStr) with
  | none => .error (b "INVALID_WORK_REL: " ++ b relStr)
  | some rel => .ok (joinPath workRoot rel.toBytes)

private def isSafeGitRefToken (s : String) : Bool :=
  !s.isEmpty && !s.startsWith "-" && !(b s).any (fun c => c == 0 || c == 10 || c == 13)

private def buildGitArgv (g : GitFixtureOp) : Except Bytes (List Bytes) :=
  let base : List Bytes := [
    b "/usr/bin/git",
    b "-c", b "core.hooksPath=/dev/null",
    b "-c", b "commit.gpgsign=false",
    b "-c", b "init.defaultBranch=main"
  ]
  if g.op == "init" then
    .ok (base ++ [b "init", b "-q"])
  else if g.op == "initBare" then
    .ok (base ++ [b "init", b "--bare", b "-q"])
  else if g.op == "addAll" then
    .ok (base ++ [b "add", b "-A"])
  else if g.op == "commit" then
    let msg := if g.arg1.isEmpty then "fixture commit" else g.arg1
    .ok (base ++ [b "-c", b "user.name=Lojita", b "-c", b "user.email=lojita@local",
                  b "commit", b "-q", b "--allow-empty", b "-m", b msg])
  else if g.op == "branch" then
    if !isSafeGitRefToken g.arg1 then .error (b "UNSAFE_GIT_BRANCH: " ++ b g.arg1)
    else .ok (base ++ [b "branch", b "-f", b g.arg1])
  else if g.op == "checkout" then
    if !isSafeGitRefToken g.arg1 then .error (b "UNSAFE_GIT_CHECKOUT: " ++ b g.arg1)
    else .ok (base ++ [b "checkout", b "-q", b g.arg1])
  else if g.op == "tag" then
    if !isSafeGitRefToken g.arg1 then .error (b "UNSAFE_GIT_TAG: " ++ b g.arg1)
    else .ok (base ++ [b "tag", b "-f", b g.arg1])
  else if g.op == "remoteAdd" then
    if !isSafeGitRefToken g.arg1 then .error (b "UNSAFE_GIT_REMOTE_NAME: " ++ b g.arg1)
    else
      match resolveSafeWorkPath g.arg2 with
      | .error e => .error e
      | .ok remoteAbs => .ok (base ++ [b "remote", b "add", b g.arg1, remoteAbs])
  else if g.op == "push" then
    if !isSafeGitRefToken g.arg1 || !isSafeGitRefToken g.arg2 then
      .error (b "UNSAFE_GIT_PUSH_ARGS")
    else .ok (base ++ [b "push", b "-q", b g.arg1, b g.arg2])
  else
    .error (b "UNSUPPORTED_GIT_OP: " ++ b g.op)

private def mergeEnvPairs (base ov : List (Bytes × Bytes)) : List (Bytes × Bytes) :=
  ov.foldl (fun acc (k, v) => (k, v) :: acc.filter (fun p => p.1 != k)) base

private def runGitOpsMachine (ops : List GitFixtureOp) :=
  (PosixMachine.ofFree (A := List (Bytes × Bytes)) do
    let eR : Ret (List (Bytes × Bytes)) ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
    let base := match eR with | .ok xs => xs | _ => []
    let gitEnv : List (Bytes × Bytes) := [
      (b "GIT_AUTHOR_NAME",     b "Lojita"),
      (b "GIT_AUTHOR_EMAIL",    b "lojita@local"),
      (b "GIT_AUTHOR_DATE",     b "2024-01-01T00:00:00Z"),
      (b "GIT_COMMITTER_NAME",  b "Lojita"),
      (b "GIT_COMMITTER_EMAIL", b "lojita@local"),
      (b "GIT_COMMITTER_DATE",  b "2024-01-01T00:00:00Z"),
      (b "GIT_TERMINAL_PROMPT", b "0")
    ]
    return mergeEnvPairs base gitEnv
  ).bind fun gitEnv =>
    PosixMachine.loop (ops, ([] : Bytes)) fun (rem, logAcc) =>
      PosixMachine.doneOr (A := (List GitFixtureOp × Bytes) ⊕ Bytes) <|
        match rem with
        | [] => .inl (.inr logAcc)
        | g :: rest =>
          match buildGitArgv g with
          | .error e =>
            .inl (.inl (rest, logAcc ++ b "[GIT_ERR] " ++ b g.op ++ b ": " ++ e ++ [10]))
          | .ok argv =>
            .inr <|
              (PosixMachine.ofFree (ensureRelDirFree g.dirRel)).bind fun dRes =>
                PosixMachine.doneOr (A := (List GitFixtureOp × Bytes) ⊕ Bytes) <|
                  match dRes with
                  | .error e =>
                    .inl (.inl (rest, logAcc ++ b "[GIT_ERR] " ++ b g.op ++ b ": " ++ e ++ [10]))
                  | .ok cwdDir =>
                    .inr <|
                      (runChildDuplexBoundedMachine (b "/usr/bin/git") argv (some cwdDir) (some gitEnv) none 15000 8192).map fun r =>
                        match r with
                        | .ok (0, _, _) =>
                          .inl (rest, logAcc ++ b "[GIT_OK] " ++ b g.op ++ b " dir=" ++ b g.dirRel ++ [10])
                        | .ok (rc, out, _) =>
                          .inl (rest, logAcc ++ b "[GIT_ERR] " ++ b g.op ++ b " rc=" ++ natBytes rc ++
                                      b " " ++ out.take 240 ++ [10])
                        | .error e =>
                          .inl (rest, logAcc ++ b "[GIT_ERR] " ++ b g.op ++ b " " ++ e ++ [10])

/- ## 3. Loopback-Only Mock HTTP/1.1 Server Helpers -/

private def httpReason (code : Nat) : String :=
  match code with
  | 200 => "OK"
  | 201 => "Created"
  | 204 => "No Content"
  | 301 => "Moved Permanently"
  | 302 => "Found"
  | 400 => "Bad Request"
  | 401 => "Unauthorized"
  | 403 => "Forbidden"
  | 404 => "Not Found"
  | 405 => "Method Not Allowed"
  | 500 => "Internal Server Error"
  | 503 => "Service Unavailable"
  | _   => "OK"

private def routeMatches (r : MockHttpRoute) (meth path : String) : Bool :=
  let mOk := r.method.isEmpty || r.method.toUpper == meth.toUpper
  let pOk :=
    if r.path == "*" then true
    else if r.path.endsWith "*" then
      let pre := (r.path.take (r.path.length - 1)).toString
      path.startsWith pre
    else
      path == r.path || (path.splitOn "?").headD "" == r.path
  mOk && pOk

private def parseHttpReqLine (raw : Bytes) : String × String :=
  let firstLine := bytesToStr (raw.takeWhile fun c => c != 13 && c != 10)
  match firstLine.splitOn " " with
  | m :: p :: _ => (m, p)
  | _           => ("GET", "/")

private def buildHttpResponseBytes (r : MockHttpRoute) : Bytes :=
  let bodyBs : Bytes :=
    if r.isBase64 then (decodeBase64Bytes r.body).toOption.getD []
    else b r.body
  let st := if r.status == 0 then 200 else r.status
  let ct := if r.contentType.isEmpty then "text/plain" else r.contentType
  let extraHdrs := r.headers.foldl (fun acc h => acc ++ b h ++ b "\r\n") []
  b "HTTP/1.1 " ++ natBytes st ++ b " " ++ b (httpReason st) ++ b "\r\n" ++
  b "Content-Type: " ++ b ct ++ b "\r\n" ++
  b "Content-Length: " ++ natBytes bodyBs.length ++ b "\r\n" ++
  b "Connection: close\r\n" ++
  extraHdrs ++ b "\r\n" ++ bodyBs

private def notFoundResponseBytes : Bytes :=
  let msg := b "404 Not Found\n"
  b "HTTP/1.1 404 Not Found\r\nContent-Type: text/plain\r\nContent-Length: " ++
  natBytes msg.length ++ b "\r\nConnection: close\r\n\r\n" ++ msg

private def startMockHttpListenerFree (port : Nat) : FreeSys CoreCaps (Except Bytes Fd) := do
  let sR : Ret Fd ← FreeSys.call (PolyOp.acquire (.socket .inet .stream true true)).toSys hNet
  match sR with
  | .ok fd =>
    let bR : Ret Unit ← FreeSys.call (PolyOp.setAttr (.sockBind fd (.loopback port))).toSys hNet
    match bR with
    | .ok () =>
      let lR : Ret Unit ← FreeSys.call (PolyOp.setAttr (.sockListen fd 32)).toSys hNet
      match lR with
      | .ok () => return .ok fd
      | _ =>
        let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
        return .error (b "MOCK_HTTP_LISTEN_FAILED")
    | _ =>
      let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
      return .error (b "MOCK_HTTP_BIND_FAILED")
  | _ => return .error (b "MOCK_HTTP_SOCKET_FAILED")

private def writeAllShortFree (fd : Fd) (data : Bytes) (deadlineMs : Nat) : FreeSys CoreCaps Unit := do
  let mut rem := data
  let mut steps : Nat := 0
  while steps < 256 && !rem.isEmpty do
    steps := steps + 1
    let now ← clockMsFree
    if now >= deadlineMs then break
    let chunk := rem.take 16384
    let wr : Ret Nat ← FreeSys.call (PolyOp.mutate (.stream fd chunk.toByteArray none)).toSys hIo
    match wr with
    | .ok n =>
      if n == 0 then break
      rem := rem.drop n
    | other =>
      if isWouldBlockErr other || other == .err .EINTR then
        let _ ← FreeSys.call (PolyOp.await (.poll [{ fd := fd, events := 4 }] (some (min 50 (deadlineMs - now))) false)).toSys hIo
        pure ()
      else break

private def serveOneMockHttpClientFree (lfd : Fd) (routes : List MockHttpRoute) (globalDl : Nat) :
    FreeSys CoreCaps Bytes := do
  let accR : Ret Fd ← FreeSys.call (PolyOp.acquire (.accept lfd true true)).toSys hNet
  match accR with
  | .ok cfd =>
    let now0 ← clockMsFree
    let rdDl := min globalDl (now0 + 300)
    let mut reqBs : Bytes := []
    let mut steps : Nat := 0
    while steps < 32 && reqBs.length < 32768 do
      steps := steps + 1
      let now ← clockMsFree
      if now >= rdDl then break
      let rd : Ret ByteArray ← FreeSys.call (PolyOp.observe (.stream cfd 8192 none)).toSys hIo
      match rd with
      | .ok ba =>
        if ba.size == 0 then break
        reqBs := reqBs ++ ba.data.toList
        -- Stop once we have full HTTP headers (\r\n\r\n) for typical requests
        let s := bytesToStr reqBs
        if (s.splitOn "\r\n\r\n").length >= 2 then break
      | other =>
        if isWouldBlockErr other || other == .err .EINTR then
          let _ ← FreeSys.call (PolyOp.await (.poll [{ fd := cfd, events := 1 }] (some (min 30 (rdDl - now))) false)).toSys hIo
          pure ()
        else break
    let (meth, path) := parseHttpReqLine reqBs
    let matched? := routes.find? (fun r => routeMatches r meth path)
    let (respBs, statusCode, delay) : Bytes × Nat × Nat :=
      match matched? with
      | some r => (buildHttpResponseBytes r, if r.status == 0 then 200 else r.status, min r.delayMs 5000)
      | none   => (notFoundResponseBytes, 404, 0)
    if delay > 0 then
      let ns : Nat := delay * 1000000
      let _ : Ret Unit ← FreeSys.call (PolyOp.await (.sleep ns)).toSys hClock
      pure ()
    let now1 ← clockMsFree
    writeAllShortFree cfd respBs (min globalDl (now1 + 1500))
    let _ ← FreeSys.call (PolyOp.release (.fd cfd)).toSys hIo
    return b "[HTTP_REQ] " ++ b meth ++ b " " ++ b path ++ b " -> " ++ natBytes statusCode ++
           b " (req=" ++ natBytes reqBs.length ++ b "B)\n"
  | _ => return []

/- ## 4. Concurrent Timed FS Event & Loopback TCP/HTTP Probe Helpers -/

private def execTimedFsEventFree (ev : TimedFsEvent) : FreeSys CoreCaps Bytes := do
  match resolveSafeWorkPath ev.path with
  | .error e => return b "[FS_EVENT_ERR] " ++ e ++ [10]
  | .ok absP =>
    let payloadRes : Except Bytes Bytes :=
      if ev.isBase64 then decodeBase64Bytes ev.content else .ok (b ev.content)
    if ev.op == "write" || ev.op == "append" then
      match payloadRes with
      | .error e => return b "[FS_EVENT_ERR] " ++ e ++ [10]
      | .ok bs =>
        let fl : OpenFlags :=
          if ev.op == "append" then { access := .writeOnly, create := true, append := true, cloexec := true }
          else { access := .writeOnly, create := true, trunc := true, cloexec := true }
        match ← FreeSys.call (PolyOp.acquire (.openFile none absP fl 0o644)).toSys hFs with
        | .ok fd =>
          let _ ← FreeSys.call (PolyOp.mutate (.stream fd bs.toByteArray none)).toSys hIo
          let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
          return b "[FS_EVENT_OK] " ++ b ev.op ++ b " " ++ b ev.path ++ b " (" ++ natBytes bs.length ++ b "B)\n"
        | _ => return b "[FS_EVENT_ERR] open " ++ b ev.path ++ [10]
    else if ev.op == "unlink" then
      let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none absP false))).toSys hFs
      return b "[FS_EVENT_OK] unlink " ++ b ev.path ++ [10]
    else if ev.op == "mkdir" then
      mkdirIfMissingFree absP
      return b "[FS_EVENT_OK] mkdir " ++ b ev.path ++ [10]
    else if ev.op == "rename" then
      match resolveSafeWorkPath ev.destPath with
      | .error e => return b "[FS_EVENT_ERR] " ++ e ++ [10]
      | .ok dstAbs =>
        let rR ← FreeSys.call (PolyOp.mutate (.graph (.rename none absP none dstAbs false false))).toSys hFs
        match rR with
        | .ok () => return b "[FS_EVENT_OK] rename " ++ b ev.path ++ b " -> " ++ b ev.destPath ++ [10]
        | _      => return b "[FS_EVENT_ERR] rename " ++ b ev.path ++ [10]
    else
      return b "[FS_EVENT_ERR] unknown op " ++ b ev.op ++ [10]

/-- Try connecting to `127.0.0.1:<port>` non-blockingly. Returns `some log` if completed/timed-out,
    or `none` if connection refused and we should retry on next poll tick while target is still booting! -/
private def tryRunLoopbackProbeFree (p : LoopbackProbe) (probeDl : Nat) (targetExited : Bool) :
    FreeSys CoreCaps (Option Bytes) := do
  let now0 ← clockMsFree
  if now0 >= probeDl then
    return some (b "[LOOPBACK_PROBE_TIMEOUT] port=" ++ natBytes p.port ++ [10])
  let sR : Ret Fd ← FreeSys.call (PolyOp.acquire (.socket .inet .stream true true)).toSys hNet
  match sR with
  | .ok fd =>
    let cR : Ret Unit ← FreeSys.call (PolyOp.setAttr (.sockConnect fd (.loopbackPort p.port))).toSys hNet
    let connected ←
      match cR with
      | .ok () => pure true
      | other =>
        if isWouldBlockErr other then
          let nowC ← clockMsFree
          let sl := min 150 (if probeDl > nowC then probeDl - nowC else 1)
          let pR : Ret (List Nat) ← FreeSys.call (PolyOp.await (.poll [{ fd := fd, events := 4 }] (some sl) false)).toSys hIo
          match pR with
          | .ok (m :: _) =>
            if m != 0 then
              let seR : Ret Nat ← FreeSys.call (PolyOp.observe (.sockError fd)).toSys hNet
              match seR with
              | .ok 0 => pure true
              | _     => pure false
            else pure false
          | _ => pure false
        else pure false
    if !connected then
      let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
      if targetExited then
        return some (b "[LOOPBACK_PROBE_REFUSED] port=" ++ natBytes p.port ++ b " (target exited)\n")
      else
        return none -- retry on next tick while server finishes binding!
    else
      let reqBs : Bytes :=
        if p.isBase64 then (decodeBase64Bytes p.request).toOption.getD []
        else b p.request
      if !reqBs.isEmpty then
        writeAllShortFree fd reqBs probeDl
      -- Read response until EOF or probeDl (up to 64 KiB)
      let mut resp : Bytes := []
      let mut steps : Nat := 0
      while steps < 128 && resp.length < 65536 do
        steps := steps + 1
        let now ← clockMsFree
        if now >= probeDl then break
        let rd : Ret ByteArray ← FreeSys.call (PolyOp.observe (.stream fd 8192 none)).toSys hIo
        match rd with
        | .ok ba =>
          if ba.size == 0 then break
          resp := resp ++ ba.data.toList
        | other =>
          if isWouldBlockErr other || other == .err .EINTR then
            let _ ← FreeSys.call (PolyOp.await (.poll [{ fd := fd, events := 1 }] (some (min 50 (probeDl - now))) false)).toSys hIo
            pure ()
          else break
      let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
      let bodyFmt :=
        if isLikelyUtf8Text resp then resp
        else b "BASE64:" ++ encodeBase64Bytes (resp.take 16384)
      return some (b "[LOOPBACK_PROBE_OK] port=" ++ natBytes p.port ++ b " (" ++ natBytes resp.length ++ b "B):\n" ++
                   bodyFmt ++ b "\n[/LOOPBACK_PROBE]\n")
  | _ => return some (b "[LOOPBACK_PROBE_SOCKET_ERR] port=" ++ natBytes p.port ++ [10])

/- ## 5. Main Bounded In-Container Supervisor Loop -/

private structure PendingFs where
  atMs : Nat
  ev   : TimedFsEvent
  deriving Inhabited

private structure PendingProbe where
  atMs    : Nat
  endMs   : Nat
  probe   : LoopbackProbe
  deriving Inhabited

private structure SupState where
  targetExited : Bool := false
  exitCode     : Nat := 0
  termSent     : Bool := false
  fsQueue      : List PendingFs := []
  probeQueue   : List PendingProbe := []
  logAcc       : Bytes := []
  deriving Inhabited

private def eitherM {Δ : List Cap} {S₁ S₂ A : Type} :
    PosixMachine Δ S₁ A ⊕ PosixMachine Δ S₂ A → PosixMachine Δ (S₁ ⊕ S₂) A
  | .inl m =>
    { init := .inl m.init
      step := fun
        | .inl s => (m.step s).bind fun | .inl s' => .pure (.inl (.inl s')) | .inr a => .pure (.inr a)
        | .inr _ => .pure (.inl (.inl m.init)) }
  | .inr m =>
    { init := .inr m.init
      step := fun
        | .inr s => (m.step s).bind fun | .inl s' => .pure (.inl (.inr s')) | .inr a => .pure (.inr a)
        | .inl _ => .pure (.inl (.inr m.init)) }

def app :=
  (readFileRawMachine planFilePath).bind fun pRes =>
    PosixMachine.doneOr (A := UInt32) <|
      match pRes with
      | .error _ => .inl (125 : UInt32)
      | .ok rawPlan =>
        match parseProbePlan rawPlan with
        | none => .inl (126 : UInt32)
        | some plan =>
          .inr <|
            (runGitOpsMachine plan.gitOps).bind fun gitLog =>
              (PosixMachine.ofFree (A := Except Bytes (Option Fd × Fd × Nat × Nat × Bytes)) do
                let mut log0 := gitLog
                let lfd? ←
                  if plan.mockHttpPort > 0 && !plan.mockHttpRoutes.isEmpty then
                    match ← startMockHttpListenerFree plan.mockHttpPort with
                    | .ok lfd =>
                      log0 := log0 ++ b "[MOCK_HTTP_LISTENING] 127.0.0.1:" ++ natBytes plan.mockHttpPort ++ [10]
                      pure (some lfd)
                    | .error e =>
                      log0 := log0 ++ b "[MOCK_HTTP_ERR] " ++ e ++ [10]
                      pure none
                  else pure none
                let t0 ← clockMsFree
                let cap := if plan.timeoutMs == 0 then 30000 else min plan.timeoutMs 120000
                let spec : SpawnSpec := {
                  program         := plan.targetExe
                  argv            := plan.targetExe :: plan.targetArgs
                  envOverride     := none
                  cwd             := some workRoot
                  fdMap           := [(0, 0), (1, 1), (2, 2)]
                  newProcessGroup := true
                }
                match ← FreeSys.call (PolyOp.acquire (.spawnChild spec)).toSys hProc with
                | .ok cfd => return .ok (lfd?, cfd, t0, t0 + cap, log0)
                | _ =>
                  match lfd? with
                  | some lfd => let _ ← FreeSys.call (PolyOp.release (.fd lfd)).toSys hIo; pure ()
                  | none     => pure ()
                  return .error (log0 ++ b "[TARGET_SPAWN_FAILED]\n")
              ).bind fun spRes =>
                eitherM <|
                  match spRes with
                  | .error errLog =>
                    .inl <| (writeFileRawMachine eventsFilePath errLog 0o666).map fun _ => (127 : UInt32)
                  | .ok (lfd?, cfd, t0, dl, log0) =>
                    let fsQ : List PendingFs :=
                      plan.timedFsEvents.map fun e => { atMs := t0 + e.delayMs, ev := e }
                    let prQ : List PendingProbe :=
                      plan.loopbackProbes.map fun p =>
                        let capRd := if p.readTimeoutMs == 0 then 2000 else min p.readTimeoutMs 15000
                        { atMs := t0 + p.delayMs, endMs := t0 + p.delayMs + capRd, probe := p }
                    let st0 : SupState := {
                      fsQueue    := fsQ
                      probeQueue := prQ
                      logAcc     := log0
                    }
                    .inr <|
                      (PosixMachine.loop st0 fun st =>
                        PosixMachine.ofFree (A := SupState ⊕ (Nat × Bytes)) do
                          let now ← clockMsFree
                          -- 1. Check target exit non-blockingly
                          let (exited1, code1) ←
                            if st.targetExited then pure (true, st.exitCode)
                            else
                              let rr : Ret (Option ChildReap) ← FreeSys.call (PolyOp.observe (.childReap cfd true)).toSys hProc
                              match rr with
                              | .ok (some cr) =>
                                let c := match cr.status with | .exited x => x | .signaled s => 128 + s
                                pure (true, c)
                              | .err .ECHILD => pure (true, 1)
                              | _ => pure (false, st.exitCode)
                          if exited1 then
                            let _ ← FreeSys.call (PolyOp.release (.fd cfd)).toSys hIo
                            match lfd? with
                            | some lfd => let _ ← FreeSys.call (PolyOp.release (.fd lfd)).toSys hIo; pure ()
                            | none     => pure ()
                            return .inr (code1, st.logAcc)
                          -- 2. Enforce deadline (SIGTERM -> 250ms grace -> -SIGKILL pgrp)
                          if now >= dl then
                            if !st.termSent then
                              let _ ← FreeSys.call (PolyOp.mutate (.signalChild cfd 15 true)).toSys hProc
                              let _ ← FreeSys.call (PolyOp.await (.poll [{ fd := cfd, events := 1 }] (some 250) false)).toSys hIo
                              return .inl { st with termSent := true }
                            else
                              let _ ← FreeSys.call (PolyOp.mutate (.signalChild cfd 9 true)).toSys hProc
                              let _ ← FreeSys.call (PolyOp.observe (.childReap cfd false)).toSys hProc
                              let _ ← FreeSys.call (PolyOp.release (.fd cfd)).toSys hIo
                              match lfd? with
                              | some lfd => let _ ← FreeSys.call (PolyOp.release (.fd lfd)).toSys hIo; pure ()
                              | none     => pure ()
                              return .inr (124, st.logAcc ++ b "[INIT_TIMEOUT_KILLED]\n")
                          -- 3. Fire due timed FS events
                          let mut nextFs : List PendingFs := []
                          let mut curLog := st.logAcc
                          for f in st.fsQueue do
                            if now >= f.atMs then
                              let msg ← execTimedFsEventFree f.ev
                              curLog := curLog ++ msg
                            else
                              nextFs := nextFs ++ [f]
                          -- 4. Fire due loopback probes
                          let mut nextProbes : List PendingProbe := []
                          for pr in st.probeQueue do
                            if now >= pr.atMs then
                              match ← tryRunLoopbackProbeFree pr.probe (min dl pr.endMs) false with
                              | some msg =>
                                curLog := curLog ++ msg
                                if pr.probe.stopTargetAfter then
                                  let _ ← FreeSys.call (PolyOp.mutate (.signalChild cfd 2 true)).toSys hProc
                                  curLog := curLog ++ b "[TARGET_SIGINT_SENT]\n"
                              | none =>
                                nextProbes := nextProbes ++ [pr]
                            else
                              nextProbes := nextProbes ++ [pr]
                          -- 5. Poll target childFd + optional mock HTTP listener
                          let slice := max 1 (min 50 (dl - now))
                          let reqs : List PollReq :=
                            [{ fd := cfd, events := 1 }] ++
                            match lfd? with | some lfd => [{ fd := lfd, events := 1 }] | none => []
                          let pR : Ret (List Nat) ← FreeSys.call (PolyOp.await (.poll reqs (some slice) false)).toSys hIo
                          let masks := match pR with | .ok ms => ms | _ => []
                          match lfd? with
                          | some lfd =>
                            if masks.getD 1 0 != 0 then
                              let hLog ← serveOneMockHttpClientFree lfd plan.mockHttpRoutes dl
                              curLog := curLog ++ hLog
                          | none => pure ()
                          return .inl {
                            targetExited := false
                            exitCode     := code1
                            termSent     := st.termSent
                            fsQueue      := nextFs
                            probeQueue   := nextProbes
                            logAcc       := curLog
                          }
                      ).bind fun (code, finalLog) =>
                        (writeFileRawMachine eventsFilePath finalLog 0o666).map fun _ =>
                          UInt32.ofNat code

end LojitaSys.Catalog.ProbeInitMain

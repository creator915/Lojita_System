import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Oracle.Spec
import LojitaSys.Chassis.JsonRpc
import LojitaSys.Chassis.LedgerSpec
import LojitaSys.Chassis.LedgerProofs
import LojitaSys.Closure.Spec
import LojitaSys.Closure.CodecImpl
import LojitaSys.Scope.ScopedPath
import LojitaSys.Frontend.Protocol
import LojitaSys.Frontend.Store
namespace LojitaSys.Frontend.Backend

open LojitaCtx.Posix LojitaSys.Scope.ScopedPath LojitaSys.Chassis.JsonRpc
open LojitaSys.Chassis.LedgerSpec LojitaSys.Chassis.LedgerProofs
open LojitaSys.Frontend.Protocol LojitaSys.Frontend.Store

-- Parent identity belongs to the wake protocol, not the adapter's ambient environment.
structure ParentIdentity where
  role : String
  closureHash : String

structure WakeEnvironment where
  entries : List (Bytes × Bytes)
  parent : Option ParentIdentity

def WakeEnvironment.parentArgs (e : WakeEnvironment) : List String :=
  match e.parent with
  | none => []
  | some p => ["--parent-closure",p.closureHash,"--parent-role",p.role]

structure Config where
  port : Nat
  workspace : String
  nodesRoot : String
  closureHash : String
  orchBin : String
  kernelSock : String
  roles : List String
  wakeEnv : WakeEnvironment

def installedRoles (ws hash : String) : Act (List String) := do
  let path := utf8Bytes (pathJoin ws (".lojita/active-closures/" ++ hash ++ "/closure.manifest"))
  let .ok raw ← (readAt none path 65536).run | return ["sys_integrator"]
  let some m := LojitaSys.Closure.CodecImpl.decodeClosureManifest raw | return ["sys_integrator"]
  return (m.roleIds.map bytesToString).filter (fun s => (slug? s).isSome)

def kernelOnline (path : String) : Act Bool := do
  let .ok fd ← FreeSys.call (PolyOp.acquire (.socket .unix .stream true true)).toSys hNet | return false
  let r ← FreeSys.call (PolyOp.setAttr (.sockConnect fd (.addr (.unix (utf8Bytes path))))).toSys hNet
  close fd
  return match r with | .ok _ | .err .EISCONN => true | _ => false

structure Job where
  root : Fd
  node : Slug
  taskKey : String
  role : String
  backend : String
  closureHash : String
  child : Fd
  logFd : Fd

def Job.name (j : Job) := j.node.val.toString

abbrev Jobs := List Job

def jobJson (j : Job) := obj [("name",js j.name),("taskKey",js j.taskKey),
  ("role",js j.role),("backend",js j.backend)]

def status (cfg : Config) (jobs : Jobs) : X Reply := do
  let online ← liftM (kernelOnline cfg.kernelSock)
  return json 200 (obj [("ok",.bool true),("kernelOnline",.bool online),
    ("workspace",js cfg.workspace),("nodesRoot",js cfg.nodesRoot),("closureHash",js cfg.closureHash),
    ("roles",.arr (cfg.roles.map js)),("activeRuns",.arr (jobs.map jobJson))])

-- wake persists its final seal on the host node, not necessarily in the
-- child's own ledger. Index successful task keys, never synthesize seal rows
-- from output text. The authoritative ledger is re-read at display time.
private def rememberTask (j : Job) : X Unit :=
  withDirs j.root [j.node.val.head.bytes,utf8Bytes ".node"] fun d => do
    let old ← optionalBytes (readAt (some d) (utf8Bytes "web_tasks") 1048576)
    let key := utf8Bytes j.taskKey
    if !(((bytesToString old).splitOn "\n").contains j.taskKey) then
      if old.length + key.length + 1 > 1048576 then throw (413,"task index limit")
      publish d (utf8Bytes "web_tasks") (old ++ key ++ [10])

private def finishJob (j : Job) (status : Option ChildReap) : Act Unit := do
  let indexed ← match status with
    | some {status := .exited code, ..} =>
      if code == 0 || code == 2 then (rememberTask j).run else pure (.ok ())
    | _ => pure (.ok ())
  let suffix := match indexed with | .ok _ => "" | .error (_,m) => " (task index: " ++ m ++ ")"
  let msg := match status with
    | some {status := .exited code, ..} => "exit " ++ toString code
    | some {status := .signaled sig, ..} => "signal " ++ toString sig
    | none => "reaped"
  let _ ← FreeSys.call (PolyOp.mutate (.stream j.logFd ("\n[wake] " ++ msg ++ suffix ++ "\n").toUTF8 none)).toSys hIo
  close j.logFd
  close j.child

def collect (jobs : Jobs) : Act Jobs :=
  jobs.filterM fun j => do
    let r ← FreeSys.call (PolyOp.observe (.childReap j.child true)).toSys hProc
    match r with
    | .ok (some s) => finishJob j (some s); return false
    | .err .ECHILD => finishJob j none; return false
    | _ => return true

def killGroup (j : Job) : X Unit := do
  let r ← liftM (FreeSys.call (PolyOp.mutate (.signalChild j.child 9 true)).toSys hProc : Act (Ret Unit))
  match r with
  | .ok () | .err .ESRCH => return ()
  | .err e => throw (ioFail "stop process group" e)
  | .wouldBlock _ => throw (503,"cannot stop child yet")

def reap (j : Job) : Nat → X Unit
  | 0 => throw (503,"interrupted wait; child still tracked")
  | k+1 => do
    let r ← liftM (FreeSys.call (PolyOp.observe (.childReap j.child false)).toSys hProc : Act (Ret (Option ChildReap)))
    match r with
    | .ok (some s) => liftM (finishJob j (some s))
    | .err .ECHILD => liftM (finishJob j none)
    | .err .EINTR | .ok none => reap j k
    | .err e => throw (ioFail "wait" e)
    | .wouldBlock _ => throw (503,"child still stopping")

def launch (cfg : Config) (root : Fd) (n : Slug) (r : RunInput) : X Job := do
  let name := n.val.toString
  let dir := pathJoin cfg.nodesRoot name
  let stamp ← liftM nowNs
  let key := if r.taskKey.isEmpty then "web-" ++ toString stamp else r.taskKey
  withDirs root [n.val.head.bytes,utf8Bytes ".node"] fun stateDir => do
    let prompt := "wake_prompt.txt"
    let args := [cfg.orchBin,"wake"] ++ cfg.wakeEnv.parentArgs ++ ["--closure",r.closureHash,"--child-role",r.role,
      "--child-dir",dir,"--mode",r.sessionMode,"--branch-mode",r.branchMode,
      "--backend",r.backend,cfg.nodesRoot,key,pathJoin (pathJoin dir ".node") prompt]
    withFd (opened none (utf8Bytes "/dev/null") { cloexec := true }) fun nullFd => do
      let access : Ret Unit ← liftM (FreeSys.call (PolyOp.getAttr (.access none (utf8Bytes cfg.orchBin) 1 true)).toSys hFs : Act (Ret Unit))
      if access != .ok () then throw (503,"Orchestrator unavailable; check --orch-bin.")
      publish stateDir (utf8Bytes prompt) (utf8Bytes r.prompt)
      let logFd ← publishFd stateDir (utf8Bytes "web_run.log") (utf8Bytes ("[wake] " ++ key ++ " · " ++ r.role ++ " · " ++ r.backend ++ "\n"))
      do
        let spec : SpawnSpec := {
          program := utf8Bytes cfg.orchBin
          argv := args.map utf8Bytes
          cwd := some (utf8Bytes cfg.workspace)
          envOverride := some cfg.wakeEnv.entries
          fdMap := [(nullFd,0),(logFd,1),(logFd,2)]
          newProcessGroup := true }
        let rfd : Ret Fd ← liftM (FreeSys.call (PolyOp.acquire (.spawnChild spec)).toSys hProc : Act (Ret Fd))
        match rfd with
        | .ok c => return ⟨root,n,key,r.role,r.backend,r.closureHash,c,logFd⟩
        | _ =>
          liftM (close logFd)
          throw (503,"Cannot launch orchestrator; check --orch-bin.")

structure Snapshot where
  session : JVal
  role : String
  ref : String
  ledger : NodeLedger
  lastSeal : String
  prompt : String

private def loadLedger (dir : Fd) : X (NodeLedger × String) := do
  let bs ← optionalBytes (readAt (some dir) (utf8Bytes "ledger") 1048576)
  let some s := String.fromUTF8? bs.toByteArray | throw (500,"ledger is not UTF-8")
  let mut l : NodeLedger := {}
  let mut state := "idle"
  -- Use the chassis row codec without recursing on an entire multi-MB list of bytes.
  for line in s.splitOn "\n" do
    if line.utf8ByteSize > 8192 then throw (413,"oversized ledger row")
    let row := parseLedger (utf8Bytes line)
    if let [e] := row.solved then
      l := { l with solved := e :: l.solved }
      state := "solved"
    if let [e] := row.refuted then
      l := { l with refuted := e :: l.refuted }
      state := "refuted"
  return (l,state)

private def hostLedger (root : Fd) : X NodeLedger := do
  match ← liftM ((withDirs root [utf8Bytes ".node"] loadLedger).run) with
  | .ok (l,_) => return l
  | .error (404,_) => return {}
  | .error e => throw e

private def issuedSeals (parent : NodeLedger) (localRows : NodeLedger × String) (ks : Bytes) :
    NodeLedger × String :=
  ((bytesToString ks).splitOn "\n").foldl (fun acc s =>
    let key := utf8Bytes s
    if key.isEmpty || (lookupEntry key acc.1.solved).isSome || (lookupEntry key acc.1.refuted).isSome then acc
    else match lookupEntry key parent.solved, lookupEntry key parent.refuted with
      | some ms, none => ({acc.1 with solved := ⟨key,ms⟩ :: acc.1.solved},"solved")
      | none, some ms => ({acc.1 with refuted := ⟨key,ms⟩ :: acc.1.refuted},"refuted")
      | _, _ => acc) localRows

private def snapshot (parent : NodeLedger) (stateDir : Fd) (job : Option Job) (preview : Bool) : X Snapshot := do
  let localRows ← loadLedger stateDir
  let ks ← optionalBytes (readAt (some stateDir) (utf8Bytes "web_tasks") 1048576)
  let (l,state) := issuedSeals parent localRows ks
  let raw ← optionalBytes (readAt (some stateDir) (utf8Bytes "session") 8192)
  let (bk,ref,ch,rl) := parseSession raw
  let role := job.map Job.role |>.getD (if rl.isEmpty then "sys_integrator" else bytesToString rl)
  let sess := obj [("backend",js ((job.map Job.backend).getD (bytesToString bk))),
    ("ref",js (bytesToString ref)),("closure",js ((job.map Job.closureHash).getD (bytesToString ch))),
    ("role",js role)]
  let rawPrompt ← optionalBytes (readAt (some stateDir) (utf8Bytes "wake_prompt.txt")
    (if preview then 320 else 1048576) (if preview then .first else .whole))
  return ⟨sess,role,bytesToString ref,l,state,windowText rawPrompt⟩

private def sealJson (e : LedgerEntry) : JVal :=
  obj [("key", js (bytesToString e.key)), ("modName", js (bytesToString e.modSeal.modName)), ("snapHash", js (bytesToString e.modSeal.snapHash))]

def summaries (root : Fd) (jobs : Jobs) : X Reply := do
  let parent ← hostLedger root
  let mut rows : List JVal := []
  let names := ((← entries root).filter (fun e => e.kind == .directory)).map (bytesToString ·.name)
  for name in names.mergeSort do
    if let some n := slug? name then
      let job := jobs.find? (fun j => j.name == name)
      let result ← liftM ((withDirs root [n.val.head.bytes,utf8Bytes ".node"] fun d =>
        snapshot parent d job true).run)
      match result with
      | .error (404,_) | .error (403,_) => pure ()
      | .error e => throw e
      | .ok s =>
        rows := obj [("name",js name),("status",js (if job.isSome then "running" else s.lastSeal)),
          ("role",js s.role),("sessionRef",js s.ref),("solvedCount",jn s.ledger.solved.length),
          ("refutedCount",jn s.ledger.refuted.length),("lastPromptPreview",js s.prompt)] :: rows
  return json 200 (obj [("threads",.arr rows.reverse)])

private def mtime (d : Fd) (file : String) : Act Nat := do
  let .ok s ← FreeSys.call (PolyOp.getAttr (.stat (.atPath (some d) (utf8Bytes file) false))).toSys hFs
    | return 0
  return s.mtimeNs

private def recentText (d : Fd) (start : Nat) (file : String) (limit : Nat) (part : Portion) : X String := do
  if (← liftM (mtime d file)) < start then return ""
  return windowText (← optionalBytes (readAt (some d) (utf8Bytes file) limit part))

def detail (root : Fd) (n : Slug) (job : Option Job) : X Reply :=
  withDirs root [n.val.head.bytes] fun node => do
    let files ← sourceFiles node
    withDirs node [utf8Bytes ".node"] fun d => do
      let s ← snapshot (← hostLedger root) d job false
      let start ← liftM (mtime d "wake_prompt.txt")
      let agyMsg ← recentText d 0 "agy_last_msg.txt" 1048576 .whole
      let lastMsg ← if agyMsg.isEmpty then recentText d 0 "codex_last_msg.txt" 1048576 .whole else pure agyMsg
      let lastCurrent :=
        ((← liftM (mtime d "agy_last_msg.txt")) >= start) ||
        ((← liftM (mtime d "codex_last_msg.txt")) >= start)
      let ev ← recentText d start "agy_events.jsonl" 8192 .last
      let ev ← if ev.isEmpty then recentText d start "codex_events.jsonl" 8192 .last else pure ev
      let ev ← if ev.isEmpty then recentText d start "last.log" 8192 .last else pure ev
      let log ← recentText d start "web_run.log" 4096 .last
      let events := String.intercalate "\n" ([ev,log].filter (fun v => !v.isEmpty))
      return json 200 (obj [("name",js n.val.toString),("running",.bool job.isSome),
        ("session",s.session),("prompt",js s.prompt),("lastMessage",js lastMsg),("lastMessageCurrent",.bool lastCurrent),
        ("ledger",obj [("solved",.arr (s.ledger.solved.map sealJson)),("refuted",.arr (s.ledger.refuted.map sealJson))]),
        ("eventsTail",js events),("srcFiles",.arr (files.map js))])

def handle (cfg : Config) (root : Fd) (jobs : Jobs) (route : Route) (body : Bytes) : X (Reply × Jobs) := do
  match route with
  | .page => throw (404,"not an API path")
  | .status => return (← status cfg jobs,jobs)
  | .threads => return (← summaries root jobs,jobs)
  | .create =>
    let some f := dictionary body | throw (400,"expected a JSON object")
    let some n := (field? f "name").bind slug? | throw (400,"invalid thread name")
    createThread root n
    return (json 201 (obj [("name",js n.val.toString),("status",js "idle")]),jobs)
  | .file n p =>
    let bs ← fileBytes root n p
    let some s := String.fromUTF8? bs.toByteArray | throw (415,"not a UTF-8 source file")
    return (json 200 (obj [("path",js p.val.toString),("content",js s)]),jobs)
  | .thread n => return (← detail root n (jobs.find? (fun j => j.name == n.val.toString)),jobs)
  | .run n =>
    if jobs.any (fun j => j.name == n.val.toString) then throw (409,"thread is already running")
    let some r := runInput? body cfg.closureHash | throw (400,"invalid run configuration or prompt")
    let j ← launch cfg root n r
    return (json 202 (jobJson j),j :: jobs)
  | .abort n =>
    let some j := jobs.find? (fun j => j.name == n.val.toString) | throw (409,"thread is not running")
    killGroup j
    reap j 32
    return (json 200 (obj [("name",js j.name),("stopped",.bool true)]),
      jobs.filter (fun x => x.child != j.child))

end LojitaSys.Frontend.Backend

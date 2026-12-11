import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import RunKit.Types
import RunKit.Host
namespace RunKit.Process
open LojitaCtx.Posix LojitaCtx.Io RunKit.Types RunKit.Host

structure InputFds where
  childEnd : Option Fd := none
  sendEnd : Option Fd := none

def openInput : StdinMode → Round (Option InputFds)
  | .inheritFd => pure (some {})
  | .sourceText => do
    let .ok (r,w) ← FreeSys.call (PolyOp.acquire (.pipe false true)).toSys hIo | return none
    return some ⟨some r, some w⟩
  | .empty => do
    let .ok r ← FreeSys.call
      (PolyOp.acquire (.openFile none (bytes "/dev/null") {cloexec := true} 0)).toSys hFs | return none
    return some ⟨some r, none⟩

/-- Unnamed after opening, so scratch output cannot collide with a later stage. -/
def captureFile (dir : Fd) (name : String) : Round (Option Fd) := do
  let fl : OpenFlags := {access := .readWrite, create := true, excl := true,
                         nofollow := true, cloexec := true}
  let .ok fd ← FreeSys.call
    (PolyOp.acquire (.openFile (some dir) (bytes name) fl 0o600)).toSys hFs | return none
  let r ← FreeSys.call
    (PolyOp.mutate (.graph (.unlink (some dir) (bytes name) false))).toSys hFs
  match r with
  | .ok () => return some fd
  | _ => close fd; return none

structure Started where
  child : Fd
  sendEnd : Option Fd
  cout : Option Fd
  cerr : Option Fd

def start (dirs : List String) (dir : Fd) (buffered : Bool) (cmd : Cmd) :
    Round (Except String Started) := do
  let some exe ← findProgram dirs cmd.programs | do
    -- access(X_OK) can also fail on an otherwise executable file, e.g.
    -- when the temporary tree lives on a noexec mount.
    if let [path] := cmd.programs then
      if path.contains '/' then
        let r ← FreeSys.call (PolyOp.getAttr (.access none (bytes path) 1 false)).toSys hFs
        if let .err e := r then
          return .error (cmd.missing.replace "No such file or directory (os error 2)"
            (FileIssue.reason false (.syscall e)))
    return .error cmd.missing
  if let some wd := cmd.cwd then
    let r ← FreeSys.call (PolyOp.getAttr (.stat (.atPath none (bytes wd) true))).toSys hFs
    let .ok st := r | return .error cmd.missing
    if st.kind != .directory then return .error cmd.missing
  let some inf ← openInput cmd.stdinMode | return .error cmd.missing
  let outFd ← if buffered then captureFile dir ".run-stdout" else pure none
  let errFd ← if buffered then captureFile dir ".run-stderr" else pure none
  if buffered && (outFd.isNone || errFd.isNone) then
    closeOpt inf.childEnd; closeOpt inf.sendEnd; closeOpt outFd; closeOpt errFd
    return .error "Error: could not capture compiler output\n"
  let m0 := [(inf.childEnd.getD 0, 0)]
  let m1 := [(outFd.getD 1, 1)]
  let m2 := [(errFd.getD 2, 2)]
  -- Runtime control-plane variables are not part of the guest environment.
  -- All user environment (including PATH, locale, and language settings) passes through.
  let env : Ret (List (Bytes × Bytes)) ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
  let childEnv := match env with
    | .ok entries =>
      let updates := cmd.env.map fun (k,v) => (bytes k, bytes v)
      some (updates ++ entries.filter fun kv =>
        !(bytes "LOJITA_").isPrefixOf kv.1 && !updates.any (fun p => p.1 == kv.1))
    | _ => some []
  let spec : SpawnSpec := {
    program := bytes exe, argv := (exe :: cmd.args).map bytes, envOverride := childEnv,
    cwd := cmd.cwd.map bytes, fdMap := m0 ++ m1 ++ m2, newProcessGroup := false
  }
  let r ← FreeSys.call (PolyOp.acquire (.spawnChild spec)).toSys hProc
  closeOpt inf.childEnd
  match r with
  | .ok child => return .ok ⟨child, inf.sendEnd, outFd, errFd⟩
  | _ =>
    closeOpt inf.sendEnd; closeOpt outFd; closeOpt errFd
    return .error cmd.missing

/-- A failed compile gets its buffered diagnostics back. A successful one is quiet. -/
inductive RelayState where
  | beginCopy
  | reading
  | writing (pending : Bytes)

def relay (fd? : Option Fd) (dest : Fd) (emit : Bool) : Machine RelayState Unit :=
  ⟨.beginCopy, fun state => do
    let some fd := fd? | return .inr ()
    match state with
    | .beginCopy =>
      if emit then
        let r ← FreeSys.call (PolyOp.setAttr (.seek fd 0 .set)).toSys hIo
        if let .ok _ := r then return .inl .reading
      close fd; return .inr ()
    | .reading =>
      match ← FreeSys.call (PolyOp.observe (.stream fd 65536 none)).toSys hIo with
      | .ok b =>
        if b.isEmpty then close fd; return .inr ()
        return .inl (.writing b.data.toList)
      | .err .EINTR => return .inl .reading
      | _ => close fd; return .inr ()
    | .writing bs =>
      let written : Ret Nat ← FreeSys.call (PolyOp.mutate (.stream dest bs.toByteArray none)).toSys hIo
      match written with
      | .ok n =>
        if n == 0 then close fd; return .inr ()
        if n >= bs.length then return .inl .reading
        return .inl (.writing (bs.drop n))
      | .err .EINTR => return .inl (.writing bs)
      | _ => close fd; return .inr ()⟩

def waitCode (fd : Fd) : Machine Unit UInt32 :=
  ⟨(), fun _ => do
    let r ← FreeSys.call (PolyOp.observe (.childReap fd false)).toSys hProc
    match r with
    | .err .EINTR | .ok none => return .inl ()
    | .ok (some child) =>
      close fd
      -- The runner treats a signal as absence of a numeric exit code.
      return .inr (match child.status with | .exited n => UInt32.ofNat n | .signaled _ => 0)
    | _ => close fd; return .inr 1⟩

def finish (ch : Started) (input : Bytes) :=
  let data := if ch.sendEnd.isSome then input else []
  (writeAll hIo {fd := ch.sendEnd.getD 1, remaining := data}).bind fun (r, _) =>
    let err := match r with
      | .ok () => ""
      | .err .EPIPE => "Error: Broken pipe (os error 32)\n"
      | _ => "Error: failed to write to child stdin\n"
    (liftR (closeOpt ch.sendEnd)).andThen <|
    (waitCode ch.child).bind fun rc =>
      (relay ch.cout 1 (rc != 0)).andThen <|
      (relay ch.cerr 2 (rc != 0)).andThen <|
      (writeAll hIo {fd := 2, remaining := bytes err}).map fun _ => if err.isEmpty then rc else 1

def runCommand (dirs : List String) (dir : Fd) (input : Bytes) (buffered : Bool) (cmd : Cmd) :=
  (liftR (start dirs dir buffered cmd)).bind fun r => route <| match r with
    | .error e => .inl (message 1 "" e)
    | .ok child => .inr (finish child input)

/-- Sequence a finite list of commands; every individual step may itself stream. -/
def series {I S : Type} (is : List I) (f : I → Bool → Machine S UInt32) :
    Machine (List I × Option S) UInt32 :=
  ⟨(is, none), fun (items, state) => do
    match items with
    | [] => return .inr 0
    | i :: rest =>
      let m := f i (!rest.isEmpty)
      match ← m.step (state.getD m.init) with
      | .inl n => return .inl (items, some n)
      | .inr code =>
        if code != 0 then return .inr code
        return .inl (rest, none)⟩

def runCommands (dirs : List String) (dir : Fd) (src : String) (cmds : List Cmd) :=
  let input := if cmds.any (fun c => match c.stdinMode with | .sourceText => true | _ => false)
               then bytes src else []
  series cmds (fun c mid => runCommand dirs dir input mid c)

end RunKit.Process

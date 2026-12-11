import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import Hush.Types
import Hush.CmdFS
import Hush.CmdPlan
namespace Hush.CmdExec
open LojitaCtx.Posix Hush.Types Hush.CmdFS Hush.CmdPlan

def osProblem (p : Pos) (e : Errno) (status : Nat := 1) : Problem := ⟨status, errorText e, p, false⟩

-- Keys are *logical* descriptor numbers, never private parent descriptors.
abbrev Ports := List (Nat × Fd)

def setPort (ps : Ports) (n fd : Nat) : Ports := (n,fd) :: ps.filter (fun p => p.1 != n)

def bindPort (ps : Ports) (b : Binding) (src : Fd) : Ports :=
  let ps := setPort ps b.dst src
  if b.both then setPort ps 2 src else ps

private def openTarget : Redirect → Act (Except Errno Fd)
  | .input s => openFd s {}
  | .output s append =>
    openFd s { access := .writeOnly, create := true, append, trunc := !append } 0o666
  | .readWrite s => openFd s { access := .readWrite, create := true } 0o666
  | .literal s => hereFile s
  | .copyFd _ => pure (.error .EBADF)

-- A dup snapshots the current binding, so "2>&1 >f" and ">f 2>&1" differ.
private def withBindings {α : Type} (ps : Ports) (k : Ports → Act (Except Problem α)) :
    List Binding → Act (Except Problem α)
  | [] => k ps
  | b :: bs => do
    if b.dst >= 2147483647 then return .error (osProblem b.pos .EBADF)
    match b.how with
    | .copyFd src =>
      match ps.lookup src with
      | none => return .error (osProblem b.pos .EBADF)
      | some host => withBindings (bindPort ps b host) k bs
    | how =>
      match ← openTarget how with
      | .error e => return .error (osProblem b.pos e 127)
      | .ok fd =>
        let r ← withBindings (bindPort ps b fd) k bs
        closeFd fd
        return r

-- spawn's fdMap is (host,child). If a later dup2 could read an already
-- clobbered source, first duplicate that source above all child destinations.
private def withMap {α : Type} (dests : List Nat) (minSafe : Nat)
    (acc : List (Fd × Fd)) (k : List (Fd × Fd) → Act (Except Errno α)) :
    Ports → Act (Except Errno α)
  | [] => k acc.reverse
  | (dst,src) :: rest => do
    if (src != dst || src >= 3) && dests.contains src then
      match ← syscall (α := Nat) (FreeSys.call (PolyOp.acquire (.dupFrom src minSafe true)).toSys ioCap) with
      | .error e => return .error e
      | .ok tmp =>
        let r ← withMap dests minSafe ((tmp,dst) :: acc) k rest
        closeFd tmp
        return r
    else withMap dests minSafe ((src,dst) :: acc) k rest

private def spawnAt (spec : SpawnSpec) (path : String) : Act (Except Errno Fd) := do
  match ← statPath path with
  | .error e => return .error e
  | .ok st =>
    if st.kind = .directory then return .error .EACCES
    match ← accessPath path 1 with
    | .error e => return .error e
    | .ok () =>
      syscall (FreeSys.call (PolyOp.acquire (.spawnChild {spec with program := bytes path})).toSys procCap)

private def searchPath (spec : SpawnSpec) (exe : String) (denied : Bool) :
    List String → Act (Except Errno Fd)
  | [] => pure (.error (if denied then .EACCES else .ENOENT))
  | dir :: dirs => do
    let path := if dir.isEmpty then exe else dir ++ "/" ++ exe
    match ← spawnAt spec path with
    | .error .ENOENT | .error .ENOTDIR => searchPath spec exe denied dirs
    | .error .EACCES => searchPath spec exe true dirs
    | r => return r

private def spawn (s : Ready) (exe : String) (maps : List (Fd × Fd)) : Act (Except Errno Fd) :=
  let spec : SpawnSpec := { program := bytes exe, argv := s.argv.map bytes, envOverride := some s.env,
                            fdMap := maps, newProcessGroup := false }
  if exe.isEmpty then pure (.error .ENOENT)
  else if exe.contains '/' then spawnAt spec exe
  else searchPath spec exe false (((envVal s.env "PATH").getD "/bin:/usr/bin").splitOn ":")

-- cd is stateful in a sequential block, but a pipeline stage is isolated.
private def cdBuiltin (s : Ready) (args : List String) (isolated : Bool) :
    Act (Except Problem (Option Fd)) := do
  let [dir] := args | return .error (panicAt ⟨s.pos,"argument expansion resulted in " ++ toString args.length ++ " items"⟩)
  let r ← if isolated then do
      match ← statPath dir with
      | .error e => pure (.error e)
      | .ok st => if st.kind = .directory then accessPath dir 1 else pure (.error .ENOTDIR)
    else chdir dir
  match r with
  | .error e => return .error (osProblem s.pos e 127)
  | .ok () => return .ok none

def launchStage (s : Ready) (isolated : Bool) (input output errorFd : Fd) :
    Act (Except Problem (Option Fd)) :=
  if (s.argv.any (·.contains '\x00')) || s.env.any (fun (k,v) => k.contains 0 || v.contains 0) then
    pure (.error ⟨127,if s.builtin == "cd" then "file name contained an unexpected NUL byte" else "nul byte found in provided data",s.pos,false⟩)
  else if s.bindings.any (fun b => match b.how with
    | .input v | .output v _ | .readWrite v => v.contains '\x00' | _ => false) then
    pure (.error ⟨127,"file name contained an unexpected NUL byte",s.pos,false⟩)
  else withBindings [(0,input),(1,output),(2,errorFd)] (fun ps => do
    match s.argv with
    | [] => return .ok none
    | exe0 :: args =>
      if s.builtin == "cd" then return ← cdBuiltin s args isolated
      if s.builtin == "alias" then return .error ⟨101,"\x00alias",s.pos,true⟩
      let (exe,cmd) ← if s.builtin == "exec" then
          match args with
          | [] => return .error (panicAt ⟨s.pos, "argument expansion resulted in 0 items"⟩)
          | v::_ => pure (v,{s with argv := args})
        else pure (exe0,s)
      let ds := ps.map Prod.fst
      let r ← withMap ds (1 + ds.foldl max 2) [] (spawn cmd exe) ps
      match r with
      | .ok fd => return .ok (some fd)
      | .error e => return .error (osProblem s.pos e (if e = .ENOENT || e = .ENOTDIR then 127 else 126))
    ) s.bindings

private def waitClose (fd : Fd) : Act (Except Errno ExitStatus) := do
  let r ← syscall (α := Option ChildReap) (FreeSys.call (PolyOp.observe (.childReap fd false)).toSys procCap)
  closeFd fd
  match r with
  | .ok (some c) => return .ok c.status
  | .ok none => return .error .ECHILD
  | .error e => return .error e

structure Report where
  issues : List Problem := []
  stop : Bool := false
  abortStart : Bool := false
  deriving Inhabited

private def issue (r : Report) (p : Problem) (tolerate : Bool) : Report :=
  {r with issues := p :: r.issues, stop := r.stop || !tolerate || p.isPanic}

private def closeOpt : Option Fd → Act Unit
  | none => pure ()
  | some fd => closeFd fd

private def finishChild (r : Report) (s : Ready) (cfd : Fd) (_piped : Bool) : Act Report := do
  if r.abortStart then
    let _ ← syscall (FreeSys.call (PolyOp.mutate (.signalChild cfd 9 false)).toSys procCap)
    let _ ← waitClose cfd
    return r
  match ← waitClose cfd with
  | .error e => return issue r (osProblem s.pos e) s.tolerate
  | .ok status =>
    let code := match status with
      | .exited c => c
      | .signaled sig => 255 + sig
    if s.builtin == "exec" then return issue r ⟨code,"\x00exec",s.pos,false⟩ false
    if code == 0 then return r
    return issue r ⟨code, "command returned non-zero", s.pos, false⟩ s.tolerate

-- Close each pipe endpoint as soon as both corresponding child mappings are
-- installed. Launch *all* stages before waiting, including upstream producers.
def stages (input : Option Fd) (output errorFd : Fd) : List Ready → Act Report
  | [] => do closeOpt input; return {}
  | s :: rest => do
    let pair ← if rest.isEmpty then pure (.ok none) else do
      let r ← pipeFds
      pure (r.map some)
    match pair with
    | .error e =>
      closeOpt input
      return {issues := [osProblem s.pos e], stop := true, abortStart := true}
    | .ok nextPipe =>
      let dst := (nextPipe.map Prod.snd).getD output
      let src? := nextPipe.map Prod.fst
      let r ← launchStage s (input.isSome || nextPipe.isSome) (input.getD 0) dst
        (if s.pipeErr then dst else errorFd)
      closeOpt input
      closeOpt (nextPipe.map Prod.snd)
      match r with
      | .error issue0 =>
        let e := if issue0.isPanic then issue0 else {issue0 with pos := s.pos, status := 127}
        if !s.tolerate || e.isPanic then
          closeOpt src?
          return {issues := [e], stop := true, abortStart := true}
        let tail ← stages src? output errorFd rest
        return issue tail e true
      | .ok cfd =>
        let tail ← stages src? output errorFd rest
        match cfd with
        | none => return tail
        | some fd => finishChild tail s fd nextPipe.isSome

end Hush.CmdExec


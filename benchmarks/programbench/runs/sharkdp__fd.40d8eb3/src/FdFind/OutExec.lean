import FdFind.Types
import FdFind.OutProc
import FdFind.OutWriter
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
namespace FdFind.OutExec

open FdFind.Types FdFind.OutProc FdFind.OutWriter LojitaCtx.Io LojitaCtx.Posix

structure Queue where
  todo : List (List String)
  active : List Child := []
  width : Nat
  failed : Bool := false

abbrev Chunk := Fd × ByteArray

inductive State where
  | initial (argvs : List (List String))
  | work (q : Queue)
  | writeChunks (q : Queue) (after : List Chunk) (w : WriteProgress)

private def emit (q : Queue) : List Chunk → State
  | [] => .work q
  | (fd,b) :: rest => .writeChunks q rest (writer fd b.data.toList)

private inductive End where
  | stdout | stderr | proc

private structure Watch where
  child : Child
  fd : Fd
  dest : End

private def watchers (c : Child) : List Watch :=
  let a := c.out.fd.toList.map (fun fd => (⟨c,fd,.stdout⟩ : Watch))
  let b := c.err.fd.toList.map (fun fd => (⟨c,fd,.stderr⟩ : Watch))
  match a ++ b with
  | [] => [⟨c,c.handle,.proc⟩]
  | nonempty => nonempty

private def replaceChild (q : Queue) (c : Child) : Queue :=
  {q with active := q.active.filter (fun old => old.handle != c.handle) ++ [c]}

private def drain (q : Queue) (c : Child) (fd : Fd) (isOut : Bool) : Act State := do
  let r ← FreeSys.call (PolyOp.observe (.stream fd 65536 none)).toSys hIo
  let old := if isOut then c.out else c.err
  let set := fun (child : Child) (pipe : PipeRead) =>
    if isOut then {child with out := pipe} else {child with err := pipe}
  match r with
  | .ok b =>
    if b.isEmpty then
      closeFd fd
      return .work (replaceChild q (set c {old with fd := none}))
    return .work (replaceChild q (set c {old with rev := b :: old.rev}))
  | .err .EINTR | .err .EAGAIN | .wouldBlock _ => return .work q
  | .err _ =>
    closeFd fd
    return .work (replaceChild {q with failed := true} (set c {old with fd := none}))

private def reap (q : Queue) (c : Child) : Act State := do
  match ← FreeSys.call (PolyOp.observe (.childReap c.handle false)).toSys hProc with
  | .ok none | .err .EINTR | .wouldBlock _ => return .work q
  | r =>
    closeFd c.handle
    let ok := match r with
      | .ok (some ⟨.exited 0, _, _, _⟩) => true
      | _ => false
    let next := {q with active := q.active.filter (fun x => x.handle != c.handle),
                        failed := q.failed || !ok}
    let chunks := c.out.rev.reverse.map (fun b => (1,b)) ++ c.err.rev.reverse.map (fun b => (2,b))
    return emit next chunks

private def firstReady : List Watch → List Nat → Option Watch
  | w :: ws, m :: ms => if m != 0 then some w else firstReady ws ms
  | _, _ => none

private def abandonReads (cs : List Child) : Act (List Child) :=
  cs.mapM fun c => do
    for fd in c.out.fd.toList ++ c.err.fd.toList do closeFd fd
    return {c with out := {c.out with fd := none}, err := {c.err with fd := none}}

private def waitActive (q : Queue) : Act State := do
  match q.active with
  | [] => return .work q
  | first :: _ =>
    let ws := q.active.flatMap watchers
    if ws.all (fun w => match w.dest with | .proc => true | _ => false) then
      return ← reap q first
    let reqs : List PollReq := ws.map (fun w => {fd := w.fd, events := 1})
    match ← FreeSys.call (PolyOp.await (.poll reqs none false)).toSys hIo with
    | .ok masks =>
      match firstReady ws masks with
      | some ⟨c,fd,.stdout⟩ => return ← drain q c fd true
      | some ⟨c,fd,.stderr⟩ => return ← drain q c fd false
      | some ⟨c,_,.proc⟩ => return ← reap q c
      | none => return .work q
    | .err .EINTR | .wouldBlock _ => return .work q
    | .err _ =>
      let cs ← abandonReads q.active
      return .work {q with active := cs, todo := [], failed := true}

private def schedule (rt : RunEnv) (details batch : Bool) (q : Queue) : Act (State ⊕ UInt32) := do
  match q.todo with
  | argv :: more =>
    if q.active.length < q.width then
      match ← start rt details (q.width > 1) argv with
      | .ok child =>
        return .inl (.work {q with active := q.active ++ [child], todo := more})
      | .error .EINTR => return .inl (.work q)
      | .error err =>
        if err == .EMFILE && !q.active.isEmpty then
          return .inl (.work {q with width := q.active.length})
        let msg := startError (argv.headD "") err
        return .inl (emit {q with todo := if batch || details then [] else more, failed := true} [(2,msg.toUTF8)])
    return .inl (← waitActive q)
  | [] =>
    if q.active.isEmpty then return .inr (if q.failed then 1 else 0)
    return .inl (← waitActive q)

def step (cfg : Config) (rt : RunEnv) : State → Act (State ⊕ UInt32)
  | .initial jobs => do
    if jobs.isEmpty then return .inr 0
    let width ← if cfg.batch || cfg.listDetails then pure 1 else
      if cfg.threads != 0 then pure cfg.threads else do
        match ← FreeSys.call (PolyOp.getAttr .sysInfo).toSys hEnv with
        | .ok info => pure (max 1 info.cpuCount)
        | _ => pure 1
    return .inl (.work {todo := jobs, width})
  | .work q => schedule rt cfg.listDetails cfg.batch q
  | .writeChunks q rest w => do
    match ← pump w with
    | .inl w' => return .inl (.writeChunks q rest w')
    | .inr (.ok _) => return .inl (emit q rest)
    | .inr _ => return .inl (.work {q with todo := [], failed := true})

end FdFind.OutExec

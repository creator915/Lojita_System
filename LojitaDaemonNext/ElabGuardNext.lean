import Lean
import LojitaDaemonNext.KernelLimitsNext
import LojitaDaemonNext.SyntaxTriageNext

namespace LojitaDaemonNext.Kernel
open Lean Lojita.Kernel Elab

/-- Keep anonymous `example` declarations as private definitions so they receive full kernel + axiom audit. -/
private def auditCommand (cmd : Syntax) : Command.CommandElabM Syntax := do
  let d := cmd[1]
  unless cmd.isOfKind ``Parser.Command.declaration && d.isOfKind ``Parser.Command.example do
    return cmd
  let id := mkIdent (← Command.liftCoreM (mkFreshUserName `objectExample))
  let sig : TSyntax ``Parser.Command.optDeclSig := ⟨d[1]⟩
  let rhs : TSyntax ``Parser.Command.declVal := ⟨d[2]⟩
  return (← `(private def $id:ident $sig:optDeclSig $rhs:declVal)).raw

/-- Extract a concise declaration label for blackbox stage progress and error attribution. -/
private def cmdDeclLabel (currNs : Name) (cmd : Syntax) : String := Id.run do
  let mut cur := cmd
  while cur.isOfKind ``Parser.Command.in do
    cur := cur[1]
  if cur.isOfKind ``Parser.Command.declaration then
    let d := cur[1]
    if d.isOfKind ``Parser.Command.example then
      return s!"{currNs}.<example>"
    let id := d[1][0].getId
    if !id.isAnonymous then
      return (currNs ++ id).toString
  else if cur.isOfKind ``Parser.Command.mutual then
    let members := cur[1].getArgs
    let names := members.filterMap fun m =>
      if m.isOfKind ``Parser.Command.declaration then
        let id := m[1][1][0].getId
        if id.isAnonymous then none else some (currNs ++ id).toString
      else none
    if !names.isEmpty then
      return "mutual(" ++ String.intercalate "," names.toList ++ ")"
    return s!"{currNs}.<mutual>"
  else if cur.isOfKind ``Parser.Command.namespace then
    return s!"namespace {cur[1].getId}"
  else if cur.isOfKind ``Parser.Command.end then
    return s!"end {cur[1][0].getId}"
  else if cur.isOfKind ``Parser.Command.open then
    return "open"
  else if cur.isOfKind ``Parser.Command.attribute then
    return "attribute[cbv]"
  return cur.getKind.toString

/-- Classify an elaboration or kernel check failure strictly by objective origin (zero heuristic guesses
    or hardcoded tool prescriptions). -/
private def classifyFailure (decl : String) (line offset : Nat) (msg : String) : KernelFault :=
  let isMem       := msg.contains "excessive memory"
  let isHeartbeat := msg.contains "deterministic timeout" || msg.contains "heartbeats" ||
                     msg.contains "maximum number of steps"
  let isKernel    := msg.contains "(kernel)"
  let isSorry     := msg.contains "sorryAx" || msg.contains "SORRY_AXIOM_VIOLATION"
  let stage := if isKernel then "kernel" else "elab"
  let kind : FaultKind :=
    if isMem then .killedOom
    else if isSorry then .purityRejected
    else if isHeartbeat then .killedTimeout
    else if isKernel then .kernelError
    else .elabError
  { kind, stage, decl, line, offset, detail := msg }

structure ElabGuardedResult where
  env   : Environment
  steps : Array Environment

/-- Elaborate top-level commands sequentially on a dedicated 64 MiB worker thread with standard Lean
    options (`readElabOptions`), per-command C++ `resetRuntimeHeartbeats` (fixing Lean 4.36 cumulative
    `g_heartbeat` drift), external blackbox stage-progress updates, and soft RSS preemption inside
    the worker's hard `cgroup v2` cage. -/
def elabCommandsGuarded (env : Environment) (src : String) (cmds : Array Syntax)
    (stagedData := false) (opts? : Option Options := none) : IO ElabGuardedResult := do
  initKernelLimits
  let opts ← match opts? with
    | some o => pure o
    | none   => readElabOptions
  let fm := src.toFileMap
  let lastDeclRef ← IO.mkRef ("", 0, 0)
  let out ← withRssCancelWatchdog fun tk => do
    let task ← IO.asTask (prio := .dedicated) do
      let ctx : Command.Context := {
        fileName  := env.mainModule.toString
        fileMap   := fm
        snap?     := none
        cancelTk? := some tk
      }
      let state := Command.mkState env {} opts
      let state := {
        state with
        infoState := { enabled := false }
        scopes    := state.scopes.map fun s => { s with isNoncomputable := stagedData }
      }
      let action : Command.CommandElabM (Except KernelFault (Array Environment)) := do
        let mut steps := #[]
        for cmd in cmds do
          let pos := cmd.getPos?.getD 0
          let line := (fm.toPosition pos).line
          let offset := pos.byteIdx
          let curNs ← getCurrNamespace
          let declLabel := cmdDeclLabel curNs cmd
          lastDeclRef.set (declLabel, line, offset)
          recordStageProgress "elab" declLabel line
          if ← tk.isSet then
            return .error {
              kind   := .killedOom
              stage  := "elab"
              decl   := declLabel
              line
              offset
              detail := "preempted by worker soft RSS watchdog"
            }
          -- Fix Lean 4.36 upstream cumulative `thread.cpp:g_heartbeat` drift across commands on the
          -- same worker thread (`lean_add_decl` sets `scope_max_heartbeat` without calling `reset_heartbeat`).
          resetRuntimeHeartbeats
          try
            let cmd' ← auditCommand cmd
            Command.elabCommandTopLevel cmd'
          catch ex =>
            if (← tk.isSet) || ex.isInterrupt then
              return .error {
                kind   := .killedOom
                stage  := "elab"
                decl   := declLabel
                line
                offset
                detail := "preempted by worker soft RSS watchdog during elaboration"
              }
            let emsg ← ex.toMessageData.toString
            return .error (classifyFailure declLabel line offset emsg)
          if ← tk.isSet then
            return .error {
              kind   := .killedOom
              stage  := "elab"
              decl   := declLabel
              line
              offset
              detail := "preempted by worker soft RSS watchdog"
            }
          let log := (← get).messages
          if log.hasErrors then
            let messages ← log.toList.mapM fun m => m.toString
            let joined := String.intercalate "\n" messages
            return .error (classifyFailure declLabel line offset joined)
          if log.toList.any (·.kind == `hasSorry) then
            return .error {
              kind   := .purityRejected
              stage  := "elab"
              decl   := declLabel
              line
              offset
              detail := "SORRY_AXIOM_VIOLATION: elaborated declaration uses sorryAx"
            }
          steps := steps.push (← getEnv)
        return .ok steps
      match ← EIO.toIO' ((action ctx).run state) with
      | .error e =>
        let (declLabel, line, offset) ← lastDeclRef.get
        if (← tk.isSet) || e.isInterrupt then
          return Except.error {
            kind   := .killedOom
            stage  := "elab"
            decl   := declLabel
            line
            offset
            detail := "preempted by worker soft RSS watchdog"
          }
        return Except.error (classifyFailure declLabel line offset (← e.toMessageData.toString))
      | .ok (.error fault, _) =>
        return Except.error fault
      | .ok (.ok steps, st) =>
        return Except.ok { env := st.env, steps }
    IO.ofExcept (← IO.wait task)
  let enrich (f : KernelFault) : KernelFault :=
    { f with
      wallMs      := some out.wallMs
      rssPeakMiB  := some out.rssPeakMiB
      rssDeltaMiB := some out.rssDeltaMiB
      limitMiB    := some out.limitMiB }
  match out.result, out.reason? with
  | .ok (.ok r), none => return r
  | .ok (.error fault), some reason =>
    throw (IO.userError (toString (enrich { fault with kind := .killedOom, detail := reason })))
  | .ok (.error fault), none =>
    throw (IO.userError (toString (enrich fault)))
  | _, some reason =>
    let (declLabel, line, offset) ← lastDeclRef.get
    throw (IO.userError (toString (enrich {
      kind   := .killedOom
      stage  := "elab"
      decl   := declLabel
      line
      offset
      detail := reason
    })))
  | .error e, none =>
    throw e

end LojitaDaemonNext.Kernel

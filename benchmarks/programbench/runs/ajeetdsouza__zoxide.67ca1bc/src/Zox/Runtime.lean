import Zox.Types
import Zox.Modify
import Zox.Storage
import Zox.Console
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Oracle.PosixFunctor
namespace Zox.Runtime
open LojitaCtx.Posix LojitaCtx.Oracle Zox.Types Zox.Storage

abbrev Exclusions := Context → Except String (String → Bool)
abbrev Dispatch (S : Type) := Context → Call → Db → PosixMachine CoreCaps S Reply

private def preflight (ctx : Context) (c : Call) (compile : Exclusions) : Except String Context := do
  if c.cmd != "add" then return ctx
  let excluded ← compile ctx
  let _ ← Zox.Modify.maxAge? ctx
  return {ctx with excluded}

private def persist (c : Call) (dir : String) (r : Reply) :=
  PosixMachine.doneOr (A := Reply) <| match r.save with
    | none => .inl r
    | some db => .inr <| (saveDb dir db).map fun wrote =>
      match wrote with
      | .ok () => r
      | .error e =>
        if r.code != 0 && c.cmd == "query" then r
        else {fail e with out := r.out}

private def operate (ctx : Context) (c : Call) (dir : String) (compile : Exclusions) (dispatch : Dispatch S) :=
  (loadDb dir).bind fun db => PosixMachine.doneOr (A := Reply) <| match db with
    | .error e => .inl (fail e)
    | .ok entries =>
      let filters := if c.cmd == "query" then compile ctx else .ok ctx.excluded
      match filters with
      | .error e => .inl (fail e)
      | .ok excluded =>
        .inr <| (dispatch {ctx with excluded} c entries).bind (persist c dir)

private def runCall (ctx : Context) (c : Call) (shell : Context → Call → Reply)
    (compile : Exclusions) (dispatch : Dispatch S) :=
  PosixMachine.doneOr (A := Reply) <|
    if c.cmd == "init" then .inl (shell ctx c)
    else .inr <| (readImport c).bind fun input => PosixMachine.doneOr (A := Reply) <|
      match input with
      | .error e => .inl (fail e)
      | .ok bs =>
        match preflight {ctx with input := bs} c compile with
        | .error e => .inl (fail e)
        | .ok ctx => match dataDir ctx with
          | .error e => .inl (fail e)
          | .ok dir => .inr (operate ctx c dir compile dispatch)

def launch (parse : List String → Reply ⊕ Call) (shell : Context → Call → Reply)
    (compile : Exclusions) (dispatch : Dispatch S) :=
  startup.bind fun (ctx,args,name) =>
    ((PosixMachine.ofFree (A := Reply ⊕ Call) (do
      match parse args with
      | .inl r => return .inl (← Zox.Console.forCli ctx name r)
      | .inr c => return .inr c)).bind fun invocation =>
      PosixMachine.doneOr <| match invocation with
      | .inl r => .inl r
      | .inr c => .inr (runCall ctx c shell compile dispatch)).bind emit

end Zox.Runtime

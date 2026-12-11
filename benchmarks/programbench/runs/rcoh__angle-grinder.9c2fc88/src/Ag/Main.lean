import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Oracle.PosixFunctor
import Ag.Types
import Ag.System
import Ag.Query
import Ag.Runtime
import Ag.Expr
import Ag.ExprDate
import Ag.Record
import Ag.Regex
import Ag.Alias
import Ag.Filter
import Ag.Aggregate
import Ag.Render
import Ag.Terminal
import LojitaCtx.Posix.Tty
namespace Ag.Main
open LojitaCtx.Posix LojitaCtx.Oracle Ag.Types Ag.Query Ag.Runtime

def hClock : .clockCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))

def stage (compileExpr : ExprCompiler) (s : String) :=
  let e : ExprCompiler := if clockCalls s == 0 then compileExpr else fun arg => do
    let f ← compileExpr arg
    if arg.isEmpty || clockCalls arg == 0 then return f
    let off := clockCalls ((s.splitOn arg).headD "")
    return fun r => f {r with clockBase := r.clockBase + off}
  (Ag.Regex.compile e s).orElse fun _ =>
    (Ag.Record.compile e s).orElse fun _ => Ag.Aggregate.compile e s

def streamEmit (sz : Option Winsize) (fmt : String) (st : Option Ag.Render.StreamState) (rows : List Row) :=
  let beginState := st.getD ((Ag.Render.initStream fmt).toOption.getD default)
  let (last,out) := rows.foldl (fun (now,rev) r =>
    let (n,s) := Ag.Terminal.record (sz.map Winsize.cols) now r
    (n,s::rev)) (beginState,[])
  (some last,String.join out.reverse)

def library (clock : Nat) : Library (Option Ag.Render.StreamState) :=
  let e := Ag.Expr.compileAt (Ag.ExprDate.formatISO (Int.ofNat clock))
  {expr := e, stage := stage e, filt := Ag.Filter.compile
   builtinAliases := Ag.Alias.builtins.map (fun x => (x.keyword,x.template))
   parseAlias := fun txt => ((Ag.Alias.parse txt).mapError (· ++ "\n")).map fun x => (x.keyword,x.template)
   check := Ag.Render.checkFormat, render := Ag.Render.render
   initial := none, emit := streamEmit, ttyTable := Ag.Terminal.table}

def app :=
  (PosixMachine.ofFree (FreeSys.call (PolyOp.getAttr (.clock true)).toSys hClock)).bind fun r =>
    machine (library (match r with | .ok ns => ns | _ => 0))

end Ag.Main

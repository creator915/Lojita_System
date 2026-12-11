import Pls.Types
import Pls.Runtime
import Pls.Dispatch
import Pls.Cli
import Pls.Ui
import Pls.Config
import Pls.ConfigIO
import Pls.Look
import Pls.Filter
import Pls.Grid
import Pls.Detail
import Pls.Birth
import Pls.Vcs
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Oracle.PosixFunctor
namespace Pls.Main
open LojitaCtx.Posix LojitaCtx.Oracle Pls.Types Pls.Runtime

def prepare (cfg : Pls.Config.Data) (n : Node) : Node :=
  let kind := Pls.Look.kindKey n.st.kind
  let face : Pls.Look.Face := if cfg.resetSpecs then
    {icon := (Pls.Look.builtinIcon kind).getD " ", score := if n.name.startsWith "." then -1 else 0,
     style := if n.st.kind == .directory then "blue" else ""} else Pls.Look.describe n
  let fx := Pls.Config.resolve cfg Pls.Filter.«matches» n.name face.icon kind
  {n with
    importance := fx.importance.getD face.score
    glyph := fx.glyph
    paintStyle := String.intercalate " " (face.style :: fx.styles)
    principalName := (fx.collapse.map (Pls.Config.principal n.name)).orElse (fun _ => face.principal) }

def face (n : Node) : Pls.Look.Face :=
  {icon := n.glyph, style := n.paintStyle, score := n.importance, principal := n.principalName}

private def sortFailure (pid : Nat) : Output :=
  {code := 134, err := "\nthread 'main' (" ++ toString pid ++ ") panicked at src/enums/sort_field.rs:236:18:\ninternal error: entered unreachable code: src/enums/sort_fields.rs / impl SortField / cmp_time\nnote: run with `RUST_BACKTRACE=1` environment variable to display a backtrace\n"}

def render (o : Opts) (pid : Nat) (explicitFiles : Bool) (ns : List Node) : Output := Id.run do
  let visible := if explicitFiles then ns else Pls.Filter.select o ns
  if !explicitFiles && Pls.Filter.sortPanics o visible then
    let firstLevel := if !o.collapse || o.grid then visible else
      visible.filter fun n => !n.principalName.any (fun p => visible.any (fun x => x.name == p))
    if !firstLevel.tail.isEmpty then return sortFailure pid
  let rows := Pls.Look.rowsWith face o explicitFiles visible
  return {out := if o.grid then Pls.Grid.render o rows else Pls.Detail.render o rows}

def loadConfig (con : Console) (n : Node) :=
  let global := con.plsConfig.getD (joinPath con.home ".pls.yml")
  Pls.ConfigIO.loadAt global con.cwd (if n.st.kind == .directory then n.path else parentPath n.path) Pls.Filter.regexError?

private def eitherRun {S T : Type} (alt : PosixMachine CoreCaps S UInt32 ⊕ PosixMachine CoreCaps T UInt32) :
    PosixMachine CoreCaps (S ⊕ T) UInt32 :=
  match alt with
  | .inl m => ⟨.inl m.init, fun | .inl s => (m.step s).bind (fun r => pure (r.map Sum.inl id))
                                 | .inr _ => pure (.inr 1)⟩
  | .inr m => ⟨.inr m.init, fun | .inr s => (m.step s).bind (fun r => pure (r.map Sum.inr id))
                                 | .inl _ => pure (.inr 1)⟩

def app :=
  (PosixMachine.ofFree startup).bind fun con =>
    eitherRun <| match Pls.Cli.parse con.args with
    | .error r => .inl (emitOutput (Pls.Ui.decorate con r))
    | .ok raw =>
      let o := {raw with color := con.color, width := con.width, tzShift := con.tzShift,
                         grid := raw.grid && !Pls.Detail.active raw}
      .inr <| Pls.Dispatch.listing o (loadConfig con) prepare (fun ns =>
        (Pls.Vcs.annotate o ns).bind (Pls.Birth.annotate o)) (render o con.pid)

end Pls.Main

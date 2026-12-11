import Ag.Types
import Ag.Session
import Ag.LspStream
import Ag.Files
import Ag.Glob
import Ag.Project
import Ag.Engine
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Oracle.PosixFunctor
namespace Ag.Driver
open Ag.Types Ag.Files Ag.Project Ag.Engine LojitaCtx.Posix LojitaCtx.Oracle

def readPhase (bk : Backend) (o : Opts) (cfg : Config) :=
  (walk (ruleRoots o cfg) true (o.has "follow")).bind fun rl =>
    let needSrc := o.cmd != "scan" || (rulesInput o cfg rl).isOk
    let roots := if needSrc then sourcePaths o else []
    let hidden := (o.values "no-ignore").contains "hidden" || !(o.values "globs").isEmpty || o.cmd == "test" || o.cmd == "new"
    (walk roots hidden (o.has "follow")).bind fun listing =>
      (addParentIgnores (o.get "cwd" ".") roots listing ((o.values "no-ignore").contains "parent")).bind fun pl =>
        let stdin := needSrc && (o.has "stdin" || o.cmd == "lsp" || (o.cmd == "new" && !o.has "yes" && !o.has "tty"))
        (readStdin stdin).bind fun input =>
          PosixMachine.doneOr <| if o.has "interactive" && !o.has "stdin" && !o.has "update-all" && ["run","scan"].contains o.cmd then
            match interactiveGroups bk o cfg pl rl with
            | .error r => .inl (errBefore (traceProject o cfg) r)
            | .ok fs => if fs.any (fun f => !f.hits.isEmpty) then .inr (Ag.Session.session o fs bk.render)
              else .inl (finish bk o cfg pl rl input)
          else .inl (finish bk o cfg pl rl input)


def switch {S T A : Type} (left : Bool) (m : PosixMachine CoreCaps S A) (n : PosixMachine CoreCaps T A) :
    PosixMachine CoreCaps (S ⊕ T) A where
  init := if left then .inl m.init else .inr n.init
  step := fun
    | .inl s => Sum.map Sum.inl id <$> m.step s
    | .inr t => Sum.map Sum.inr id <$> n.step t

def drive (bk : Backend) (parse : List String → Except Reply Opts) :=
  ((PosixMachine.ofFree startup).bind fun st =>
    PosixMachine.doneOr <| match parse st.args with
      | .error reply => .inl reply
      | .ok opt =>
        let o := qualify opt st
        .inr <| (loadConfig st.cwd o).bind fun cfg =>
          PosixMachine.doneOr <| match early bk o cfg with
            | some reply => .inl reply
            | none => .inr (switch (o.cmd == "lsp") Ag.LspStream.session (readPhase bk o cfg))).bind deliver

end Ag.Driver

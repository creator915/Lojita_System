import Pls.Types
import Pls.Runtime
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Program
import LojitaCtx.Oracle.PosixFunctor
namespace Pls.Dispatch
open LojitaCtx.Posix LojitaCtx.Oracle Pls.Types Pls.Runtime

-- Traverse a list of inputs through independently stateful POSIX operations.
-- Once one operation signals completion with a stop value no later one is run.
def foldThrough {A B C S : Type} (xs : List A) (seed : B)
    (f : B → A → PosixMachine CoreCaps S (B ⊕ C)) : PosixMachine CoreCaps (List A × B × Option S) (B ⊕ C) :=
  ⟨(xs, seed, none), fun
    | ([], acc, _) => pure (.inr (.inl acc))
    | (x :: rest, acc, inside) =>
      let m := f acc x
      (m.step (inside.getD m.init)).bind fun
        | .inl s => pure (.inl (x :: rest, acc, some s))
        | .inr (.inl b) => pure (.inl (rest,b,none))
        | .inr (.inr done) => pure (.inr (.inr done))⟩

structure Targets (C : Type) where
  errorsRev : List String := []
  filesRev : List Node := []
  dirsRev : List (String × C) := []

def resolve {C S : Type} (db : Accounts)
    (configAt : Node → PosixMachine CoreCaps S (Except String C)) (path : String) :=
  let name := (path.splitOn "/").getLast?.getD path
  (PosixMachine.ofFree (makeNode db path name)).bind fun
    | .error e => PosixMachine.doneOr (.inl (.error (reason e) : Except String (Node × C)))
    | .ok n => PosixMachine.doneOr <| .inr <| (configAt n).map fun cfg => cfg.map ((n, ·))

def classify {C S : Type} (o : Opts) (db : Accounts)
    (configAt : Node → PosixMachine CoreCaps S (Except String C)) (prep : C → Node → Node) (paths : List String) :=
  let run := foldThrough (C := Unit) paths ({} : Targets C) fun ts p => (resolve db configAt p).map fun
    | .error msg =>
      let diag := sgr o.color "1" p ++ ":\n\t" ++ sgr o.color "1;31" "error:" ++ " " ++ msg ++ "\n"
      .inl {ts with errorsRev := diag :: ts.errorsRev}
    | .ok (n,cfg) =>
      if n.st.kind == .directory then .inl {ts with dirsRev := (p,cfg) :: ts.dirsRev}
      else .inl {ts with filesRev := prep cfg n :: ts.filesRev}
  run.map fun | .inl ts => ts | .inr _ => ({} : Targets C)

def directory {C S : Type} (o : Opts) (db : Accounts) (title : Bool)
    (prep : C → Node → Node)
    (annotate : List Node → PosixMachine CoreCaps S (List Node))
    (render : List Node → Output) (arg : String × C) :=
  let (path,cfg) := arg
  let label := if title then "\n" ++ sgr o.color "1" (path ++ ":") ++ "\n" else ""
  (gatherChildren db path).bind fun res =>
    (annotate ((res.toOption.getD []).map (prep cfg))).bind fun ns =>
      let row : Output := match res with | .error e => {out := diag o.color e} | .ok _ => render ns
      emitOutput {row with out := label ++ row.out}

def listing {C S T : Type} (o : Opts)
    (configAt : Node → PosixMachine CoreCaps S (Except String C)) (prep : C → Node → Node)
    (annotate : List Node → PosixMachine CoreCaps T (List Node)) (render : Bool → List Node → Output) :=
  let paths := if o.paths.isEmpty then ["."] else o.paths
  accounts.bind fun db =>
    (classify o db configAt prep paths).bind fun ts =>
      (emit 1 (String.join ts.errorsRev.reverse)).andThen <|
        ((PosixMachine.doneOr <| if ts.filesRev.isEmpty then .inl (0 : UInt32) else .inr <|
          (annotate ts.filesRev.reverse).bind fun ns => emitOutput (render true ns)).bind fun code =>
            PosixMachine.doneOr <| if code != 0 then .inl code else .inr <|
              (foldThrough ts.dirsRev.reverse () fun _ d =>
                (directory o db (paths.length > 1) prep annotate (render false) d).map fun c =>
                  if c == 0 then .inl () else .inr c).map fun | .inl _ => 0 | .inr c => c)

end Pls.Dispatch

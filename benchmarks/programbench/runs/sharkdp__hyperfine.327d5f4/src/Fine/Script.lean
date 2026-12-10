import LojitaCtx.Posix.Types
namespace Fine.Script

abbrev Env := List (String × String)
inductive Guard where
  | always | onSuccess | onFailure
  deriving Repr, Inhabited, BEq

inductive Redir where
  | readFile (fd : Nat) (path : String)
  | writeFile (fd : Nat) (path : String) (append : Bool)
  | dupFd (toFd fromFd : Nat)
  deriving Repr, Inhabited

structure Cmd where
  args : List String
  env : Env := []
  redirs : List Redir := []
  deriving Repr, Inhabited

structure Chain where
  guard : Guard := .always
  pipeline : List Cmd := []
  deriving Repr, Inhabited

end Fine.Script

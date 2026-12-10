import LojitaCtx.Posix.Types
namespace Repeat.Types

structure Options where
  num : Option String := none
  countBy : String := "1"
  offset : String := "0"
  every : String := "1us"
  forList : Option String := none
  duration : Option String := none
  untilTime : Option String := none
  containsText : Option String := none
  matchText : Option String := none
  errorCode : Option String := none
  errorDuration : Bool := false
  onlyLast : Bool := false
  fromStdin : Bool := false
  summary : Bool := false
  changes : Bool := false
  same : Bool := false
  onFail : Bool := false
  onSuccess : Bool := false
  input : List String := []
  deriving Inhabited, Repr

inductive Parsed where
  | run (opts : Options)
  | done (code : UInt32) (out err : String)
  deriving Inhabited, Repr

abbrev Env := List (String × String)

structure Redir where
  fd : Nat
  op : String
  arg : String
  deriving Inhabited, Repr

inductive Cmd where
  | skip
  | simple (args : List String) (redirects : List Redir)
  | seq (a b : Cmd)
  | andThen (a b : Cmd)
  | orElse (a b : Cmd)
  | pipe (a b : Cmd)
  | branch (cond yes no : Cmd)
  | neg (a : Cmd)
  | group (a : Cmd)
  | redirected (rs : List Redir) (body : Cmd)
  | whileDo (untilZero : Bool) (cond body : Cmd)
  | forIn (name : String) (words : Option (List String)) (body : Cmd)
  | caseOf (word : String) (clauses : List (List String × Cmd))
  | background (child : Cmd)
  | declareFn (name : String) (body : Cmd)
  deriving Inhabited

end Repeat.Types

import LojitaCtx.Posix.Types
namespace Pier.Types

structure Script where
  name : String
  command : String
  description : Option String := none
  tags : Option (List String) := none
  deriving Inhabited, Repr

structure Config where
  scripts : List Script := []
  interpreter : Option (List String) := none
  commandWidth : Option Nat := none
  deriving Inhabited, Repr

structure ListOpts where
  quiet : Bool := false
  full : Bool := false
  width : Option Nat := none
  tags : List String := []
  filterTags : Bool := false
  term : String := ""
  deriving Inhabited, Repr

inductive Action where
  | init
  | list (opts : ListOpts)
  | showScript (name : String)
  | run (name : String) (args : List String)
  | add (name : String) (command description : Option String) (tags : Option (List String)) (force : Bool)
  | edit (name : String)
  | remove (name : String)
  | copy (src dest : String)
  | move (src dest : String) (force : Bool)
  deriving Inhabited, Repr

structure Options where
  file : Option String := none
  verbose : Bool := false
  action : Action
  deriving Inhabited, Repr

structure Report where
  out : String := ""
  err : String := ""
  code : UInt32 := 0
  deriving Inhabited, Repr

def fail (msg : String) : Report :=
  { err := "error: " ++ msg ++ "\n", code := 1 }

def panicReport (location detail : String) : Report :=
  { code := 101, err := "thread 'main' panicked at src/script.rs:" ++ location ++ ":\n" ++ detail ++
                        "\nnote: run with `RUST_BACKTRACE=1` environment variable to display a backtrace\n" }

def sorted (cfg : Config) : List Script :=
  cfg.scripts.mergeSort (fun a b => decide (a.name ≤ b.name))

end Pier.Types

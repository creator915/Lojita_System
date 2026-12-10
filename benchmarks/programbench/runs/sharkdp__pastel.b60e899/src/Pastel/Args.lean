import LojitaCtx.Posix.Types
namespace Pastel.Args

structure Config where
  cmd : String := ""
  pos : List String := []
  opts : List (String × String) := []
  mode : String := "auto"
  picker : String := ""
  deriving Inhabited, Repr

structure Output where
  out : String := ""
  err : String := ""
  rc : UInt32 := 0
  deriving Inhabited, Repr

def Config.get (c : Config) (name : String) (d : String := "") : String :=
  (c.opts.lookup name).getD d

def Config.flag (c : Config) (name : String) : Bool := (c.opts.lookup name).isSome

def fatal (msg : String) : Output := { err := "[pastel error]: " ++ msg ++ "\n", rc := 1 }

end Pastel.Args

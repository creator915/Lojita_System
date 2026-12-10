import LojitaCtx.Posix.Types
namespace Fine.Types

structure Raw where
  commands : List String := []
  options : List (String × List String) := []
  deriving Inhabited, Repr

-- Keys are long option names without dashes. Repeated argument groups
-- remain in command-line order. A valueless switch has an empty value list.
def Raw.vals (r : Raw) (key : String) : List String :=
  (r.options.filter fun p => p.1 == key).flatMap Prod.snd
def Raw.has (r : Raw) (key : String) : Bool :=
  r.options.any fun p => p.1 == key
def Raw.get? (r : Raw) (key : String) : Option String := (r.vals key).head?

structure CliExit where
  code : UInt32
  stdout : String := ""
  stderr : String := ""
  deriving Inhabited, Repr

structure Bench where
  cmd : String
  name : String
  exportName : Option String := none
  params : List (String × String) := []
  setup : Option String := none
  prepare : Option String := none
  conclude : Option String := none
  cleanup : Option String := none
  output : String := "null"
  input : String := "null"
  isRef : Bool := false
  deriving Inhabited, Repr

structure Plan where
  benches : List Bench
  warmup : Nat := 0
  runs : Option Nat := none
  minRuns : Nat := 10
  maxRuns : Option Nat := none
  shell : String := "default"
  ignoreAll : Bool := false
  ignoreCodes : List Int := []
  style : String := "auto"
  sort : String := "auto"
  timeUnit : String := "auto"
  -- Each pair: "json"/"csv"/"markdown"/"orgmode"/"asciidoc", file name.
  exports : List (String × String) := []
  deriving Inhabited, Repr

structure Sample where
  realNs : Nat
  userNs : Nat := 0
  sysNs : Nat := 0
  memoryBytes : Nat := 0
  exitCode : Int := 0
  deriving Inhabited, Repr

structure Result where
  bench : Bench
  samples : List Sample
  deriving Inhabited, Repr

end Fine.Types

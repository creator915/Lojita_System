import Ck.Base
namespace Ck.World
open Ck.Base

-- The driver evaluates pure requests against a monotone set of observations.
-- Unavailable observations suspend the calculation, not the process. A retry
-- never re-reads a file or duplicates an output operation.
inductive Query where
  | load (path : String)
  | stat (path : String)
  | listDir (path : String)
  | stdin
  deriving BEq, Repr

inductive Reply where
  | missing
  | regular (n : Nat)
  | directory
  | listing (names : List String)
  | data (body : String)
  deriving Repr

abbrev Cache := List (Query × Reply)

structure Response where
  code : UInt32 := 0
  out : String := ""
  err : String := ""
  writes : Files := []
  deriving Inhabited, Repr

structure Context where
  cache : Cache
  opts : Opts := {}
  projects : List String := []
  debugLookup : Bool := false
  log : String := ""
  stdinUsed : Bool := false
  deriving Inhabited

inductive Stop where
  | ask (q : Query)
  | exit (r : Response)

abbrev Run := EStateM Stop Context

def ask (q : Query) : Run Reply := do
  match (← get).cache.lookup q with
  | none => throw (.ask q)
  | some res => return res

def logText (s : String) : Run Unit :=
  modify fun st => {st with log := st.log ++ s}

def traceLookup (s : String) : Run Unit := do
  if (← get).debugLookup then logText (s ++ "\n")

def abortText {α : Type} (msg : String) : Run α :=
  throw (.exit {code := 1, out := msg})

def fail {α : Type} (msg : String) : Run α :=
  abortText ("cppcheck: error: " ++ msg ++ "\n")

def runtimeError {α : Type} (why : String) : Run α :=
  let err := "terminate called after throwing an instance of 'std::runtime_error'\n  what():  " ++ why ++ "\n"
  throw (.exit {code := 134, err})

def stat (p : String) : Run Reply := ask (.stat p)
def isDir (p : String) : Run Bool := do
  match ← stat p with
  | .directory => return true
  | _ => return false

def content (p : String) : Run (Option String) := do
  match ← ask (.load p) with
  | .data s => return some s
  | _ => return none

def input : Run String := do
  if (← get).stdinUsed then return ""
  modify fun st => {st with stdinUsed := true}
  match ← ask .stdin with
  | .data s => return s
  | _ => return ""

def options : Run Opts := do return (← get).opts

def update (f : Opts → Opts) : Run Unit :=
  modify fun st => {st with opts := f st.opts}

def add (k : String) (v : String := "") : Run Unit :=
  update fun o => {o with args := o.args ++ [(k, v)]}

def addPath (p : String) : Run Unit :=
  update fun o => {o with paths := o.paths ++ [p]}

def result (program : Run Response) (cache : Cache) : Except Query Response :=
  match program.run {cache} with
  | .error (.ask q) _ => .error q
  | .ok r st | .error (.exit r) st => .ok {r with out := st.log ++ r.out}

end Ck.World

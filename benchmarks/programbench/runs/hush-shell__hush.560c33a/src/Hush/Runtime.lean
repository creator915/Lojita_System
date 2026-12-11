import Hush.Regex
import Hush.Raw
import Hush.Types
import Hush.Number
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Oracle.PosixFunctor
namespace Hush.Runtime
open Hush.Types LojitaCtx.Posix LojitaCtx.Oracle

abbrev Env := List (String × Nat)
inductive Val where
  | nil | bool (v : Bool) | int (v : Int) | float (v : Float)
  | byte (v : UInt8) | str (v : String)
  | arr (id : Nat) | dict (id : Nat)
  | closure (funNode : Node) (captured : Env)
  | native (name : String)
  | iter (name : String) (id : Nat)
  | error (message : String) (context : Val)
  | bound (f receiver : Val)
  deriving Inhabited

structure Obj where
  items : List Val := []
  fields : List (String × Val) := []
  keys : List (String × Val) := []
  deriving Inhabited

structure St where
  heap : Array Obj := #[]
  cells : Array Val := #[]
  env : Env := []
  file : String := "<stdin>"
  argv : List String := []
  argsId : Option Nat := none
  outBuf : String := ""
  seed : Nat := 1
  patterns : Array Hush.Regex.Pattern := #[]
  active : List (Fd × Fd) := []
  modules : List (String × Val) := []
  deriving Inhabited

inductive Stop where
  | panic (msg : String) | quit (code : UInt32)
  | ret (v : Val) | brk
  deriving Inhabited

abbrev R := ExceptT Stop (StateT St (FreeSys CoreCaps))

def typeName : Val → String
  | .nil => "nil" | .bool _ => "bool" | .int _ => "int" | .float _ => "float"
  | .byte _ => "char" | .str _ => "string" | .arr _ => "array" | .dict _ => "dict"
  | .error .. => "error" | _ => "function"

def hIo : .fdIoCap ∈ CoreCaps := .head _
def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hEnv : .envCap ∈ CoreCaps := by decide

def b := Hush.Raw.encode
def unb := Hush.Raw.decode

def alloc (o : Obj) : R Nat := do
  let s ← get
  set {s with heap := s.heap.push o}
  return s.heap.size

def newArray (vs : List Val) : R Val := do return .arr (← alloc {items := vs})
def newDict (xs : List (String × Val)) : R Val := do return .dict (← alloc {fields := xs})
def obj (s : St) (i : Nat) : Obj := s.heap[i]?.getD {}
def putObj (i : Nat) (o : Obj) : R Unit := modify fun s => {s with heap := s.heap.setIfInBounds i o}

def declare (name : String) (v : Val) : R Nat := do
  let s ← get
  let i := s.cells.size
  set {s with cells := s.cells.push v, env := (name,i) :: s.env}
  return i

def lookup (s : St) (name : String) : Val :=
  ((s.env.lookup name).bind fun i => s.cells[i]?).getD .nil

def floatText (v : Float) : String := Hush.Number.format v

def rustQuote (s : String) := "\"" ++ Hush.Raw.escape s ++ "\""
def listing (op : String) (xs : List String) :=
  op ++ " " ++ (if xs.isEmpty then "" else String.intercalate ", " xs ++ " ") ++ "]"

def renderAux : Nat → St → Bool → Val → String
  | 0, _, _, _ => "..."
  | n+1, s, debug, v =>
    match v with
    | .nil => "nil"
    | .bool x => toString x
    | .int x => toString x
    | .float x => floatText x
    | .byte x => String.singleton (Char.ofNat x.toNat)
    | .str x => if debug then rustQuote x else x
    | .arr i => listing "[" ((obj s i).items.map (renderAux n s true))
    | .dict i => listing "@[" ((obj s i).fields.map fun (k,w) => (match (obj s i).keys.lookup k with | some key => renderAux n s true key | none => rustQuote k) ++ ": " ++ renderAux n s true w)
    | .native name => (name.splitOn "\x00").headD name
    | .closure fn _ => "function<" ++ (if fn.val.isEmpty then s.file else fn.val) ++ " (" ++ loc fn.pos ++ ")>"
    | .iter "cmd.join" _ => "<command>.join"
    | .iter name _ => name ++ "<impl>"
    | .error m ctx => "error: " ++ rustQuote m ++ " (" ++ renderAux n s true ctx ++ ")"
    | .bound _ _ => "std.bind<impl>"

def render (s : St) (v : Val) (debug := false) := renderAux 50 s debug v

def failAt {α : Type} (p : Pos) (msg : String) : R α := do
  let s ← get
  throw (.panic ("Panic in " ++ s.file ++ " (" ++ loc p ++ "): " ++ msg))

def typeErr {α : Type} (p : Pos) (v : Val) (expected : String) : R α := do
  let s ← get
  failAt p ("value (" ++ render s v true ++ ") has unexpected type, expected " ++ expected)

def arityErr {α : Type} (p : Pos) (actual expected : Nat) : R α :=
  failAt p ("incorrect amount of function parameters -- supplied " ++ toString actual ++ ", expected " ++ toString expected)

end Hush.Runtime

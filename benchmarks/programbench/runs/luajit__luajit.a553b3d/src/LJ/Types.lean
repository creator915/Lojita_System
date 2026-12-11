import LojitaCtx.Posix.Types
namespace LJ.Types

-- A Lua string is an octet string. Inside the VM one Char always represents one byte.
def bytes (s : String) : List UInt8 := s.toList.map fun x => x.toNat.toUInt8
def strBytes (b : List UInt8) : String := String.ofList (b.map fun x => Char.ofNat x.toNat)

inductive V where
  | nil
  | bool (b : Bool)
  | num (n : Float)
  | str (s : String)
  | tbl (id : Nat)
  | func (id : Nat)
  | builtin (name : String)
  | thread (id : Nat)
  | cdata (id : Nat)
  | int64 (n : Int) (unsigned : Bool)
  | complex (re im : Float)
  deriving Inhabited, BEq, Repr

def V.ty : V → String
  | .nil => "nil" | .bool _ => "boolean" | .num _ => "number"
  | .str _ => "string" | .tbl _ => "table" | .thread _ => "thread"
  | .func _ | .builtin _ => "function"
  | _ => "cdata"

def V.truth : V → Bool
  | .nil | .bool false => false
  | _ => true

def V.nat (n : Nat) := V.num (Float.ofNat n)
def V.int (n : Int) := V.num (Float.ofInt n)

abbrev Vs := List V
def arg (vs : Vs) (i : Nat := 0) : V := vs[i]?.getD .nil

-- Expressions and commands share nodes so that lvalues and function calls need no casts.
-- Each node carries the (one-based) line number of its operation.
inductive Node where
  | lit (line : Nat) (v : V)
  | var (line : Nat) (name : String)
  | dots (line : Nat)
  | single (line : Nat) (e : Node)
  | index (line : Nat) (obj key : Node)
  | call (line : Nat) (fn : Node) (args : List Node)
  | method (line : Nat) (obj : Node) (name : String) (args : List Node)
  | fn (line : Nat) (params : List String) (vararg : Bool) (body : List Node) (endLine : Nat)
  | table (line : Nat) (fields : List (Option Node × Node))
  | un (line : Nat) (op : String) (x : Node)
  | bin (line : Nat) (op : String) (x y : Node)
  | decl (line : Nat) (names : List String) (es : List Node)
  | localfn (line : Nat) (name : String) (f : Node)
  | assign (line : Nat) (xs es : List Node)
  | ret (line : Nat) (es : List Node)
  | scope (line : Nat) (body : List Node)
  | cond (line : Nat) (test : Node) (yes no : List Node)
  | loop (line : Nat) (test : Node) (body : List Node)
  | rep (line : Nat) (body : List Node) (test : Node)
  | fornum (line : Nat) (name : String) (lo hi step : Node) (body : List Node)
  | forin (line : Nat) (names : List String) (es body : List Node)
  | brk (line : Nat)
  | jump (line : Nat) (name : String)
  | label (line : Nat) (name : String)
  deriving Inhabited

def Node.line : Node → Nat
  | .lit l _ | .var l _ | .dots l | .single l _ | .index l .. | .call l .. | .method l ..
  | .fn l .. | .table l .. | .un l .. | .bin l .. | .decl l .. | .localfn l .. | .assign l ..
  | .ret l .. | .scope l .. | .cond l .. | .loop l .. | .rep l .. | .fornum l .. | .forin l ..
  | .brk l | .jump l .. | .label l .. => l

abbrev Block := List Node
abbrev Result := Except String Vs

end LJ.Types

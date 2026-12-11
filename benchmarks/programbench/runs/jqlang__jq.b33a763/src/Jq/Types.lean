import Std
namespace Jq.Types

inductive J where
  | null
  | bool (value : Bool)
  | num (value : String)
  | str (value : String)
  | arr (values : List J)
  | obj (entries : List (String × J))
  deriving Inhabited

def jnat (n : Nat) := J.num (toString n)
def jint (n : Int) := J.num (toString n)

def J.asStr : J → String
  | .str s | .num s => s
  | _ => ""

def J.items : J → List J
  | .arr xs => xs
  | .obj xs => xs.map Prod.snd
  | _ => []

def J.fields : J → List (String × J)
  | .obj xs => xs
  | _ => []

def J.get (j : J) (k : String) : J := (j.fields.lookup k).getD .null

def putField (xs : List (String × J)) (k : String) (v : J) : List (String × J) :=
  if xs.any (·.1 == k) then xs.map fun p => if p.1 == k then (k,v) else p
  else xs ++ [(k,v)]

def J.put (j : J) (k : String) (v : J) : J := .obj (putField j.fields k v)

def J.kind : J → String
  | .null => "null"
  | .num _ => "number"
  | .bool _ => "boolean"
  | .str _ => "string"
  | .arr _ => "array"
  | .obj _ => "object"

def J.truth : J → Bool
  | .null | .bool false => false
  | _ => true

def J.isNull : J → Bool
  | .null => true
  | _ => false

def J.isContainer : J → Bool
  | .arr _ | .obj _ => true
  | _ => false

inductive F where
  | mk (tag : String) (s : String) (xs : List F) (v : J) (pos : Nat)
  deriving Inhabited

def F.tag : F → String | .mk t _ _ _ _ => t
def F.s : F → String | .mk _ s _ _ _ => s
def F.xs : F → List F | .mk _ _ xs _ _ => xs
def F.v : F → J | .mk _ _ _ v _ => v
def F.pos : F → Nat | .mk _ _ _ _ p => p
def F.atN (f : F) (i : Nat) : F := f.xs[i]?.getD default
def node (tag : String) (s : String := "") (xs : List F := []) (pos : Nat := 0) : F :=
  .mk tag s xs .null pos
def lit (v : J) (pos : Nat := 0) : F := .mk "lit" "" [] v pos

structure PrintOpts where
  compact : Bool := false
  ascii : Bool := false
  sortKeys : Bool := false
  color : Bool := false
  indent : String := "  "
  colors : String := ""
  deriving Inhabited

structure Input where
  val : J := .null
  file : String := "<stdin>"
  line : Nat := 1
  err : String := ""
  deriving Inhabited

def buildConfig := "--disable-docs --with-oniguruma=builtin --enable-static --enable-all-static --prefix=/usr/local"
def version := "jq-build-f77602d"

end Jq.Types

import LojitaCtx.Posix.Types
namespace Ty.Types

abbrev Pairs := List (String × String)
structure Config where
  cmd : String := ""
  pos : List String := []
  opts : Pairs := []
  env : Pairs := []
  deriving Inhabited

def Config.get (c : Config) (key : String) (d : String := "") : String :=
  (c.opts.lookup key).getD d

def Config.has (c : Config) (key : String) : Bool := (c.opts.lookup key).isSome

def Config.all (c : Config) (key : String) : List String :=
  (c.opts.filterMap fun (k,v) => if k == key then some v else none).reverse

structure Output where
  out : String := ""
  err : String := ""
  code : UInt32 := 0
  files : Pairs := []
  deriving Inhabited

inductive Val where
  | nil
  | bool (b : Bool)
  | int (i : Int)
  | float (f : Float)
  | str (s : String)
  | arr (xs : List Val)
  | dict (xs : List (String × Val))
  | obj (kind repr : String) (fields : List (String × Val))
  | fn (params body : List String) (closure : List (String × Val))
  deriving Inhabited

abbrev Fields := List (String × Val)
abbrev Result := Except String Val

def Val.kind : Val → String
  | .nil => "none"
  | .bool _ => "bool"
  | .int _ => "int"
  | .float _ => "float"
  | .str _ => "str"
  | .arr _ => "array"
  | .dict _ => "dictionary"
  | .obj k _ _ => k
  | .fn .. => "function"

def Val.fields : Val → Fields
  | .dict fs | .obj _ _ fs => fs
  | _ => []

def Val.get (v : Val) (key : String) (d : Val := .nil) : Val :=
  (v.fields.lookup key).getD d

def Val.num : Val → Float
  | .int i => Float.ofInt i
  | .float f => f
  | _ => 0

def Val.string : Val → String
  | .str s | .obj _ s _ => s
  | .int i => toString i
  | .bool b => toString b
  | _ => ""

def Val.list : Val → List Val
  | .arr xs => xs
  | _ => []

def content (name : String) (fs : Fields := []) : Val :=
  .obj "content" name (("func", .obj "function" name []) :: fs)

def txt (s : String) := content "text" [("text",.str s)]

structure Context where
  cfg : Config := {}
  files : Pairs := []
  doc : List Val := []
  pageCount : Nat := 1
  deriving Inhabited


end Ty.Types

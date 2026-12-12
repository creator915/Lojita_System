import Solar.Types
namespace Solar.Ast
open Solar.Types

structure Param where
  ty : Tok := {}  -- qualified type name, without array suffixes
  dims : List String := [] -- innermost to outermost (empty string for dynamic)
  name : Tok := {}
  loc : String := ""
  indexed : Bool := false
  deriving Inhabited, Repr

structure Member where
  kind : String := "" -- variable, function, constructor, receive, fallback, modifier, event, error, struct, enum, type, using
  name : Tok := {}
  span : Span
  inputs : List Param := [] -- struct fields, enum members as names, or mapping keys for variable
  outputs : List Param := [] -- variable type, underlying type for "type", function returns
  mods : List Tok := []
  body : Option (List Tok) := none  -- function statements or variable initializer without delimiters
  deriving Inhabited, Repr

def Member.has (m : Member) (k : String) := m.mods.any (·.val == k)
def Member.vis (m : Member) := ((m.mods.find? fun t => ["public","external","private","internal"].contains t.val).getD {}).val
def Member.mutability (m : Member) := ((m.mods.find? fun t => ["pure","view","payable"].contains t.val).getD {val:="nonpayable"}).val

structure Contract where
  kind : String := "contract" -- contract, interface, library, abstract contract
  name : Tok
  span : Span
  bases : List Tok := []
  members : List Member := []
  deriving Inhabited, Repr

structure ImportDir where
  path : Tok  -- value with quotes stripped, offsets include quotes
  aliasName : Tok := {}
  names : List (Tok × Tok) := []
  target : String := "" -- resolved file name
  deriving Inhabited, Repr

structure UnitAst where
  src : Source
  toks : List Tok := []
  imports : List ImportDir := []
  contracts : List Contract := []
  globals : List Member := []
  deriving Inhabited, Repr

def between (src : Source) (a b : Tok) : Span := ⟨src,a.start,b.stop⟩
def findTok (ts : List Tok) (k : String) : Tok := (ts.find? (·.val == k)).getD {}
def unnamed : Param := {}
def varsOf (ms : List Member) := ms.filter (·.kind == "variable")

end Solar.Ast

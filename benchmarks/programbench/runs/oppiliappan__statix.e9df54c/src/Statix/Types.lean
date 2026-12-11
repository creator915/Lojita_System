import Std.Data.HashMap
namespace Statix.Types

/-- All spans use Unicode scalar offsets, with an exclusive end. -/
structure Span where
  lo : Nat := 0
  hi : Nat := 0
  deriving Inhabited, Repr, BEq

/-- A lossless source-indexed Nix syntax tree; tags and children follow
    expression order. Trivia belongs to the original source, not the tree. -/
inductive Node where
  | mk (tag : String) (span : Span) (val : String) (kids : List Node)
  deriving Inhabited

def Node.tag : Node → String | .mk t _ _ _ => t
def Node.sp : Node → Span | .mk _ s _ _ => s
def Node.val : Node → String | .mk _ _ v _ => v
def Node.kids : Node → List Node | .mk _ _ _ k => k
/-- A zero-width recovery placeholder is not an expression in the syntax tree. -/
def Node.present (n : Node) : Bool := n.tag != "error" || n.sp.lo < n.sp.hi
def Node.kid (n : Node) (i : Nat) := n.kids[i]?.getD default
def slice (s : String) (sp : Span) : String := ((s.drop sp.lo).take (sp.hi - sp.lo)).toString
def Node.txt (n : Node) (s : String) := slice s n.sp

structure Label where
  sp : Span
  msg : String
  deriving Inhabited, Repr
structure Edit where
  sp : Span
  newText : String
  deriving Inhabited, Repr
structure Report where
  code : Nat
  title : String
  labels : List Label
  edits : List Edit := []
  deriving Inhabited, Repr

def warn (code : Nat) (title msg : String) (sp : Span) (fix : Option String := none) : Report :=
  ⟨code, title, [⟨sp,msg⟩], (fix.map fun s => [⟨sp,s⟩]).getD []⟩

structure Opts where
  cmd : String := "check"
  target : String := "."
  stream : Bool := false
  dry : Bool := false
  unrestricted : Bool := false
  format : String := "stderr"
  config : String := "."
  ignore : List String := []
  pos : String := ""
  deriving Inhabited, Repr

structure Result where
  rc : UInt32 := 0
  out : String := ""
  err : String := ""
  deriving Inhabited, Repr

def codeNames : List (Nat × String) :=
  [(1,"bool_comparison"),(2,"empty_let_in"),(3,"manual_inherit"),(4,"manual_inherit_from"),
   (5,"legacy_let_syntax"),(6,"collapsible_let_in"),(7,"eta_reduction"),(8,"useless_parens"),
   (10,"empty_pattern"),(11,"redundant_pattern_bind"),(12,"unquoted_uri"),(14,"empty_inherit"),
   (17,"deprecated_to_path"),(18,"bool_simplification"),(19,"useless_has_attr"),
   (20,"repeated_keys"),(23,"empty_list_concat")]

end Statix.Types


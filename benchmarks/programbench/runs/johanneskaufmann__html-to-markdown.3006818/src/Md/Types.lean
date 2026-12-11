import Std.Data.HashMap
namespace Md.Types

abbrev Attrs := List (String × String)

inductive Node where
  | txt (value : String)
  | el (tag : String) (attrs : Attrs) (children : List Node)
  deriving Inhabited

def attr? (a : Attrs) (key : String) : Option String := (a.find? (fun p => p.1 == key)).map Prod.snd
def attr (a : Attrs) (key : String) : String := (attr? a key).getD ""

def Node.tag : Node → String | .el t _ _ => t | .txt _ => ""
def Node.attrs : Node → Attrs | .el _ a _ => a | .txt _ => []
def Node.kids : Node → List Node | .el _ _ ns => ns | .txt _ => []

structure Options where
  domain : String := ""
  strong : String := "**"
  strike : Bool := false
  table : Bool := false
  padding : String := "aligned"
  promote : Bool := false
  newlines : String := "skip"
  presentation : Bool := false
  skipEmpty : Bool := false
  spanMode : String := "empty"
  includeSel : String := ""
  excludeSel : String := ""
  deriving Inhabited

structure Ctx where
  opt : Options
  rawCell : Bool := false
  marker : String := ""
  parents : List String := []
  prev : Option Node := none
  next : Option Node := none
  deriving Inhabited

abbrev RenderKids := Ctx → List Node → String
abbrev Convert := Options → String → Except String String

def plainText (n : Node) : String :=
  match n with
  | .txt s => s
  | .el _ _ ns => String.join (ns.map plainText)
  termination_by sizeOf n

end Md.Types

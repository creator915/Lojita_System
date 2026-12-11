import Std.Data.HashMap.Basic
namespace Htmlq.Types

inductive Kind where
  | document | doctype | element | text | comment | processing
  deriving Inhabited, BEq, Repr

structure Node where
  kind : Kind := .document
  tag : String := ""
  data : String := ""
  ns : String := "html"
  attrs : List (String × String) := []
  parent : Nat := 0
  children : Array Nat := #[]
  deriving Inhabited, Repr

abbrev Doc := Array Node

def node (d : Doc) (i : Nat) : Node := d[i]?.getD default

def attr? (n : Node) (key : String) : Option String :=
  (n.attrs.find? (fun p => p.1 == key)).map Prod.snd

/-- Foreign attributes adjusted to nonempty namespaces by the HTML tree builder.
    All other colons, e.g. xlink:custom, remain literal name characters. -/
def adjustedLocal? (name : String) : Option String :=
  if name == "xmlns" then some name
  else if name == "xmlns:xlink" then some "xlink"
  else if ["xml:base","xml:lang","xml:space"].contains name then some (name.drop 4).toString
  else if ["xlink:actuate","xlink:arcrole","xlink:href","xlink:role","xlink:show","xlink:title","xlink:type"].contains name then some (name.drop 6).toString
  else none

def asciiWhite (c : Char) : Bool :=
  c == ' ' || c == '\n' || c == '\r' || c == '\t' || c.toNat == 12

def lower (s : String) : String := s.map Char.toLower

def preorderLoop (d : Doc) : Nat → List Nat → List Nat → List Nat
  | 0, _, acc => acc.reverse
  | _+1, [], acc => acc.reverse
  | f+1, i :: is, acc => preorderLoop d f ((node d i).children.toList ++ is) (i::acc)

def subtree (d : Doc) (i : Nat) : List Nat := preorderLoop d d.size [i] []

def elementIds (d : Doc) : List Nat :=
  (subtree d 0).filter fun i => (node d i).kind == .element

def emptyDoc : Doc := #[{}]

end Htmlq.Types


import LojitaCtx.Posix.Types
namespace Ws.Core

def wsdlNS := "http://schemas.xmlsoap.org/wsdl/"
def xsdNS := "http://www.w3.org/2001/XMLSchema"
def soapNS := "http://schemas.xmlsoap.org/wsdl/soap/"

def unqual (s : String) : String := (s.splitOn ":").getLast?.getD ""

abbrev Attrs := List (String × String)

-- Element name is local, namespace resolved against in-scope xmlns.
-- Attributes retain qualified names. Value is direct character data.
inductive Node where
  | mk (tag ns : String) (attrs : Attrs) (value : String) (children : List Node)
  deriving Inhabited

def Node.tag : Node → String | .mk s _ _ _ _ => s
def Node.ns : Node → String | .mk _ s _ _ _ => s
def Node.attrs : Node → Attrs | .mk _ _ a _ _ => a
def Node.value : Node → String | .mk _ _ _ v _ => v
def Node.children : Node → List Node | .mk _ _ _ _ c => c

def Node.attr (n : Node) (key : String) : String :=
  n.attrs.foldl (fun val (k,v) =>
    if k == key || (k.contains ':' && !k.startsWith "xmlns:" && unqual k == key) then v else val) ""
def Node.name (n : Node) : String := n.attr "name"
def Node.typ (n : Node) : String := n.attr "type"
def Node.has (n : Node) (tag : String) (ns : String := xsdNS) : Bool :=
  n.tag == tag && n.ns == ns

def Node.kids (n : Node) (tag : String) (ns : String := xsdNS) : List Node :=
  n.children.filter (·.has tag ns)

def Node.kid (n : Node) (tag : String) (ns : String := xsdNS) : Node :=
  (n.kids tag ns).getLast?.getD default

def Node.ws (n : Node) (tag : String) := n.kids tag wsdlNS
def Node.w (n : Node) (tag : String) := n.kid tag wsdlNS

structure Options where
  pkg : String := "myservice"
  dir : String := "./"
  out : String := "myservice.go"
  exportTypes : Bool := true
  skipTLS : Bool := false
  version : Bool := false
  deriving Inhabited

end Ws.Core

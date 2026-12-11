import Std
namespace Xq.Types

inductive Kind where
  | doc | start | stop | txt | cdata | comment | directive | pi
  deriving Inhabited, BEq, DecidableEq, Repr

abbrev Attrs := List (String × String)

structure Tok where
  kind : Kind := .txt
  name : String := ""
  attrs : Attrs := []
  value : String := ""
  raw : String := ""
  single : Bool := false
  line : Nat := 1
  deriving Inhabited, Repr

inductive Node where
  | mk (tok : Tok) (kids : List Node)
  deriving Inhabited

def Node.tok : Node → Tok | .mk t _ => t
def Node.kids : Node → List Node | .mk _ cs => cs
def Node.name (n : Node) := n.tok.name
def Node.kind (n : Node) := n.tok.kind
def Node.attrs (n : Node) := n.tok.attrs
def Node.value (n : Node) := n.tok.value

def localName (s : String) := (s.splitOn ":").getLastD s

mutual
def Node.text : Node → String
  | .mk t cs =>
    if t.kind == .txt || t.kind == .cdata then t.value else
    if t.kind == .start || t.kind == .doc then nodesText cs else ""
def nodesText : List Node → String
  | [] => ""
  | n :: ns => n.text ++ nodesText ns
end

mutual
def Node.tokens : Node → List Tok
  | .mk t cs =>
    if t.kind == .doc then nodesTokens cs else
    if t.kind == .start then
      if t.single && cs.isEmpty then [t] else
        {t with single := false} :: (nodesTokens cs ++ [{kind := .stop, name := t.name}])
    else [t]
def nodesTokens : List Node → List Tok
  | [] => []
  | n :: ns => n.tokens ++ nodesTokens ns
end

structure Opts where
  attr : String := ""
  color : Bool := false
  compact : Bool := false
  depth : Int := -1
  extract : String := ""
  html : Bool := false
  inPlace : Bool := false
  indent : Int := 2
  json : Bool := false
  noColor : Bool := false
  node : Bool := false
  query : String := ""
  tab : Bool := false
  xpath : String := ""
  deriving Inhabited, Repr

structure Result where
  out : String := ""
  err : String := ""
  code : UInt32 := 0
  -- On failure, the prefix emitted before the diagnostic (in characters).
  written : Nat := 0
  -- A byte-indexed XPath substring need not itself be well-formed UTF-8.
  rawOut : Option (List UInt8) := none
  deriving Inhabited, Repr

def Result.payload (r : Result) : List UInt8 := match r.rawOut with
  | some bs => bs
  | none => r.out.toUTF8.data.toList

def ok (s : String) : Result := {out := s}
def fail (s : String) : Result := {out := "Error: " ++ s ++ "\n", code := 1}

end Xq.Types

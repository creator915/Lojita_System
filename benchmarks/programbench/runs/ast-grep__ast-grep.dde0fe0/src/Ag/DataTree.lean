import Std
import Ag.Types
import Ag.Syntax
namespace Ag.DataTree
open Ag.Syntax Ag.Types

def groupContent (n : N) : List N :=
  (n.cs.drop 1).dropLast

def wrapGroup (k : String) (n : N) (cs : List N) : N :=
  node k (n.cs.take 1 ++ cs ++ n.cs.getLast?.toList)

def family (pred : N → Bool) (make : List N → List N) (xs : List N) : List N :=
  let (groups,buf) := xs.foldl (fun (st : List (List N) × List N) x =>
    if pred x then ([x]::st.2.reverse::st.1,[]) else (st.1,x::st.2)) ([],[])
  (buf.reverse::groups).reverse.flatMap (fun g => if g.head?.any pred then g else make g)

def atomKind (s : String) (xs : List N) (src : String) : N :=
  let a := (xs.headD default).a
  let b := (xs.getLastD default).b
  tok s (slice src ⟨a.byte,b.byte⟩) true a b

def document (kind src : String) (cs : List N) : N :=
  let endP := move {} src.toList
  .mk {k := kind, a := (cs.head?.map N.a).getD endP, b := endP} cs

def jsonNode (fuel : Nat) (src : String) (n : N) : N :=
  match fuel with
  | 0 => n
  | d+1 =>
    let recElem := jsonNode d src
    if n.group "{" then
      let items := family (·.v == ",") (fun part =>
        let (key,rhs) := part.span (·.v != ":")
        if rhs.isEmpty then key.map recElem else
          [node "pair" (key.map recElem ++ rhs.take 1 ++ (rhs.drop 1).map recElem)]) (groupContent n)
      wrapGroup "object" n items
    else if n.group "[" then wrapGroup "array" n ((groupContent n).map recElem)
    else if n.k == "identifier" then
      if ["true","false","null"].contains n.v then n.asKind n.v else n.asKind "ERROR"
    else n

def json (s : String) : N :=
  let xs := raw "json" s
  document "document" s (xs.map (jsonNode (s.length+1) s))

end Ag.DataTree

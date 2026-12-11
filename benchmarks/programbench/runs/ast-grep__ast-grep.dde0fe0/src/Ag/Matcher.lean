import Std
import Ag.Types
import Ag.Syntax
import Ag.Parse
namespace Ag.Matcher
open Ag.Types Ag.Syntax Ag.Parse

structure Strict where
  smart : Bool := false
  skipAnon : Bool := false
  skipPattern : Bool := false
  skipExtra : Bool := false
  signature : Bool := false
  deriving Inhabited

def strictMode (name : String) : Strict :=
  match name.toLower with
  | "cst" => {}
  | "ast" => { skipAnon := true, skipPattern := true }
  | "relaxed" => { skipAnon := true, skipPattern := true, skipExtra := true }
  | "signature" => { skipAnon := true, skipPattern := true, skipExtra := true, signature := true }
  | "template" => { skipAnon := true, skipExtra := true }
  | _ => { smart := true, skipAnon := true }

def dollar (s : String) : Option (Nat × String) :=
  let (d,v) := s.toList.span (· == '$')
  let count := d.length
  if count == 0 || count > 3 then none
  else if v.isEmpty then if count == 3 then some (count,"") else none
  else if !((v.headD ' ').isUpper || v.head? == some '_') ||
       !v.all (fun c => c.isUpper || c.isDigit || c == '_') then none
  else some (count, if v.head? == some '_' then "" else String.ofList v)

def compilePattern (fuel : Nat) (src : ByteArray) (n : N) : N :=
  let txt := if !n.v.isEmpty then n.v else if src[n.a.byte]? == some (36 : UInt8) then
    (String.fromUTF8? (src.extract n.a.byte n.b.byte)).getD "" else ""
  if let some (d,name) := dollar txt then
    .mk { n.d with k := "metavar" ++ toString d, v := name, named := true } []
  else match fuel with
  | 0 => n
  | m+1 => .mk n.d (n.cs.map (compilePattern m src))

def descend (fuel : Nat) (n : N) : N :=
  match fuel, n.cs with
  | d+1, [ch] => descend d ch
  | _, _ => n

def selectNode (fuel : Nat) (k : String) (n : N) : Option N :=
  if n.k == k then some n else
  match fuel with
  | 0 => none
  | d+1 => n.cs.findSome? (selectNode d k)

structure Env where
  endByte : Nat := 0
  singles : List (String × N) := []
  multis : List (String × List N) := []
  deriving Inhabited

def exactNodes (fuel : Nat) (a b : N) : Bool :=
  if a.cs.isEmpty && b.cs.isEmpty then a.v == b.v else
  match fuel with
  | 0 => false
  | d+1 => a.k == b.k && a.cs.length == b.cs.length && (a.cs.zip b.cs).all (fun (p,q) => exactNodes d p q)

def bindOne (depth : Nat) (env : Env) (name : String) (n : N) : Option Env :=
  if name.isEmpty then some env
  else if (env.singles.lookup name).all (fun prev => exactNodes depth prev n) then
    some {env with singles := (name,n)::env.singles.filter (·.1 != name)}
  else none

def bindMany (depth : Nat) (env : Env) (name : String) (ns : List N) : Option Env :=
  if name.isEmpty then some env else
  let equal := fun (prev : List N) =>
    let xs := prev.filter N.named
    let ys := ns.filter N.named
    xs.length == ys.length && (xs.zip ys).all (fun (x,y) => exactNodes depth x y)
  if (env.multis.lookup name).all equal then
    some {env with multis := (name,ns)::env.multis.filter (·.1 != name)}
  else none

abbrev MatchOne := N → N → Env → Option Env

def seek (test : MatchOne) (anchor : N) (env : Env) (passed : List N) :
    List N → Option (List N × List N × Env)
  | [] => none
  | x::xs =>
    match test anchor x env with
    | some e => some (passed.reverse,xs,e)
    | none => seek test anchor env (x::passed) xs

def maySkip (s : Strict) (c : N) :=
  (s.skipAnon && !c.named) || (s.skipExtra && isExtra c)

def sequence (test : MatchOne) (s : Strict) (depth : Nat) (fuel : Nat)
    (ps cs : List N) (env : Env) : Option Env :=
  match fuel with
  | 0 => none
  | m+1 =>
    match ps with
    | [] => if s.smart || (cs.all (fun c => s.skipPattern && !c.named || s.skipExtra && isExtra c)) then some env else none
    | p::pt =>
      if p.k == "metavar3" then
        let (ignored,tailP) := pt.span (!·.named)
        match tailP with
        | [] => bindMany depth {env with endByte := max env.endByte ((cs.getLast?.map fun x => x.b.byte).getD 0)} p.v (cs.take (cs.length-ignored.length))
        | ax::rest => do
          let testA := if ax.k == "metavar3" then (fun _ _ e => some e) else test
          let (pre,rem,e) ← seek testA ax env [] cs
          let e ← bindMany depth e p.v (pre.take (pre.length-ignored.length))
          sequence test s depth m (if ax.k == "metavar3" then tailP else rest) rem e
      else match cs with
      | [] => none
      | c::ct =>
        match test p c env with
        | some e => sequence test s depth m pt ct e
        | none =>
          if s.skipPattern && !p.named then sequence test s depth m pt cs env
          else if maySkip s c && (!c.named || p.cs.isEmpty) then sequence test s depth m ps ct env
          else none

def fit (s : Strict) (depth fuel : Nat) (p n : N) (env : Env) : Option Env :=
  match fuel with
  | 0 => none
  | m+1 =>
    if p.k.startsWith "metavar" then
      if p.k == "metavar1" && !n.named || s.skipExtra && isExtra n then none else bindOne depth {env with endByte := max env.endByte n.b.byte} p.v n
    else if p.k != n.k then none
    else if p.cs.isEmpty then
      if (p.v == n.v || s.signature && !isExtra p) then some {env with endByte := max env.endByte n.b.byte} else none
    else sequence (fit s depth m) s depth (p.cs.length + n.cs.length + 3) p.cs n.cs env

def mkHit (n : N) (env : Env) : Hit := {
  span := n.span
  matchedPart := if env.endByte > n.a.byte && env.endByte < n.b.byte then some ⟨n.a.byte, env.endByte⟩ else none
  single := env.singles.map fun (k,x) => (k,x.span)
  multi := env.multis.map fun (k,x) => (k,x.map N.span)
}

def walk (fuel : Nat) (test : N → Option Hit) (n : N) : List Hit :=
  match fuel with
  | 0 => []
  | d+1 => (test n).toList ++ n.cs.flatMap (walk d test)

def kinds (lang kind src : String) : List Hit :=
  let root := syntaxTree lang src
  walk (src.length*4+32) (fun n => if n.k == kind then some {span := n.span} else none) root

def find (lang pat strict selector src : String) : List Hit :=
  let tree := syntaxTree lang pat
  let dp := pat.length*6+32
  let goal := if selector.isEmpty then
     (if tree.cs.length == 1 then some (descend dp tree) else none)
    else selectNode dp selector tree
  match goal with
  | none => []
  | some p =>
    let query := compilePattern dp pat.toUTF8 p
    let depth := src.length*4+32
    let s := strictMode strict
    walk depth (fun n => if !selector.isEmpty && n.k != selector then none
                         else (fit s depth dp query n {}).map (mkHit n)) (syntaxTree lang src)

end Ag.Matcher

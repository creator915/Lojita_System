import FdFind.CharSets
import FdFind.PatternInput
import FdFind.RxMachine
namespace FdFind.Glob
open FdFind.CharSets FdFind.PatternInput FdFind.RxMachine

private def unclosed := "unclosed character class; missing ']'"
private def dangling := "dangling '\\'"

private def classValue (a : Source) (i : Nat) : Except String (Char × Nat) :=
  match peek a i with
  | none => .error unclosed
  | some '\\' => match peek a (i+1) with
    | some c => .ok (c,i+2)
    | none => .error dangling
  | some c => .ok (c,i+1)

private def posixClass? (a : Source) (i : Nat) (sensitive : Bool) : Option (Pred × Nat) := do
  if !atChar a i '[' || !atChar a (i+1) ':' then none else
    let neg := atChar a (i+2) '^'
    let begin := if neg then i+3 else i+2
    let j := scan a begin Char.isAlpha
    if !atChar a j ':' || !atChar a (j+1) ']' then none else
      let p ← posix? (segment a begin j)
      let p := folded sensitive p
      return ((if neg then fun c => !p c else p), j+2)

private def parseClass (a : Source) (openAt : Nat) (sensitive sep : Bool) : Except String (Pred × Nat) :=
  let neg := atChar a (openAt+1) '!' || atChar a (openAt+1) '^'
  go (a.size-openAt+1) (if neg then openAt+2 else openAt+1) true neg (fun _ => false)
where
  go : Nat → Nat → Bool → Bool → Pred → Except String (Pred × Nat)
    | 0, _, _, _, _ => .error unclosed
    | fuel+1, i, first, neg, acc => do
      if !(i < a.size) then throw unclosed
      if !first && atChar a i ']' then
        return (fun c => (!sep || c != '/') && (acc c != neg), i+1)
      if let some (p,j) := posixClass? a i sensitive then
        return ← go fuel j false neg (fun c => acc c || p c)
      let (lo,j) ← classValue a i
      if atChar a j '-' && !atChar a (j+1) ']' && j+1 < a.size then
        let (hi,k) ← classValue a (j+1)
        if hi < lo then throw ("invalid range; '" ++ String.singleton lo ++ "' > '" ++ String.singleton hi ++ "'")
        let p := range sensitive lo hi
        return ← go fuel k false neg (fun c => acc c || p c)
      let p := literal sensitive lo
      go fuel j false neg (fun c => acc c || p c)

private def slash := Expr.eat (· == '/')
private def many (p : Pred) := repeatOf (.eat p) 0 none

private def comma (p : Parts) := if p.atoms.isEmpty then p else p.branch

private def endBrace (p : Parts) : Expr :=
  match p.atoms,p.branches with
  | [],b::bs => bs.foldl (fun y x => .alt x y) b
  | _,_ => p.finish

-- Parse directly into expressions; in particular {a,b}{c,d} never needs textual
-- Cartesian expansion. A component **/ consumes zero or more whole components.
def parse (pat : String) (sensitive : Bool) (literalSeparator : Bool := true) : Except String Expr :=
  let a := pat.toList.toArray
  match loop a (a.size+1) 0 true {} [] with
  | .ok e => .ok e
  | .error msg => .error ("[fd error]: error parsing glob '" ++ pat ++ "': " ++ msg ++ "\n")
where
  loop (a : Source) : Nat → Nat → Bool → Parts → List Parts → Except String Expr
    | 0, _, _, _, _ => .error "unclosed alternate group; missing '}' (maybe escape '{' with '[{]'?)"
    | fuel+1, i, componentStart, cur, stk => do
      let ordinary := fun c => !literalSeparator || c != '/'
      match peek a i with
      | none =>
        if stk.isEmpty then return cur.finish
        throw "unclosed alternate group; missing '}' (maybe escape '{' with '[{]'?)"
      | some '\\' =>
        let some c := peek a (i+1) | throw dangling
        loop a fuel (i+2) (c == '/') (cur.add (.eat (literal sensitive c))) stk
      | some '?' => loop a fuel (i+1) false (cur.add (.eat ordinary)) stk
      | some '*' =>
        let j := scan a i (· == '*')
        let doubleStar := j == i+2 && componentStart
        if doubleStar && atChar a j '/' then
          let folders := repeatOf (cat (many (fun _ => true)) slash) 0 (some 1)
          loop a fuel (j+1) true (cur.add folders) stk
        else
          let all := doubleStar && (j == a.size || (!stk.isEmpty && (atChar a j ',' || atChar a j '}')))
          loop a fuel j false (cur.add (many (if all then fun _ => true else ordinary))) stk
      | some '[' =>
        let (p,j) ← parseClass a i sensitive literalSeparator
        loop a fuel j false (cur.add (.eat p)) stk
      | some '{' => loop a fuel (i+1) componentStart {} (cur::stk)
      | some ',' =>
        if stk.isEmpty then loop a fuel (i+1) false (cur.add (.eat (· == ','))) stk
        else loop a fuel (i+1) true (comma cur) stk
      | some '}' =>
        let top::rest := stk | throw "unopened alternate group; missing '{' (maybe escape '}' with '[}]'?)"
        loop a fuel (i+1) false (top.add (endBrace cur)) rest
      | some c => loop a fuel (i+1) (c == '/') (cur.add (.eat (literal sensitive c))) stk

end FdFind.Glob

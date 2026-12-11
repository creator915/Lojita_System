import Ag.Types
import Ag.ExprDate
namespace Ag.ExprOps

open Ag.Types Ag.ExprDate

def literal (v : V) : Eval := fun _ => .ok v

def noKey (s : String) : String := "No value for key " ++ reprStr s

def field (s : String) : Eval := fun r =>
  match r.get? s with
  | some v => .ok v
  | none => .error (noKey s)

def atKey (parent : Eval) (s : String) : Eval := fun r => do
  match ← parent r with
  | .obj fs => match fs.lookup s with
    | some v => return v
    | none => throw (noKey s)
  | v => throw ("Expected object, found " ++ v.display)

def atIndex (parent : Eval) (i : Int) : Eval := fun r => do
  match ← parent r with
  | .arr vs =>
    let j := if i < 0 then (vs.length : Int) + i else i
    let bad := "Index " ++ toString i ++ " out of range"
    if j < 0 then throw bad
    match vs[j.toNat]? with
    | some v => return v
    | none => throw bad
  | v => throw ("Expected array, found " ++ v.display)

mutual
private def height : V → Nat
  | .arr xs => 1 + arrHeight xs
  | .obj fs => 1 + objHeight fs
  | _ => 1
private def arrHeight : List V → Nat
  | [] => 0
  | x :: xs => max (height x) (arrHeight xs)
private def objHeight : List (String × V) → Nat
  | [] => 0
  | (_,x) :: fs => max (height x) (objHeight fs)
end

def exprText := V.rawString

def toBool (v : V) : Except String Bool :=
  match v with
  | .bool b => .ok b
  | _ => .error ("Expected boolean, found " ++ exprText v)

def negate (e : Eval) : Eval := fun r => do
  return .bool (!(← toBool (← e r)))

private def numberText? (s : String) : Option Float :=
  let decimal := str (s.toList.filter (fun c => c.isDigit || c == '.'))
  (V.str decimal).asFloat?

def parsedNumber? (s : String) : Option V := (numberText? s).map V.num

private def operand? : V → Option Float
  | .str s => numberText? s
  | v => v.asFloat?

def asNumber? : V → Option V
  | .int n => some (.int n)
  | .flt f => some (V.num f)
  | .str s => parsedNumber? s
  | _ => none

def asNumber (v : V) : Except String V :=
  match asNumber? v with
  | some n => .ok n
  | none => .error ("Expected number, found " ++ exprText v)

def asFloat (v : V) : Except String Float :=
  match operand? v with
  | some f => .ok f
  | none => .error ("Expected number, found " ++ exprText v)

private def typeRank : V → Nat
  | .null => 0
  | .bool _ => 1
  | .int _ | .flt _ => 2
  | .str _ => 3
  | .arr _ => 4
  | .obj _ => 5
  | .date _ => 6
  | .dur _ => 7

private def cmpFloat (a b : Float) : Ordering :=
  if a < b then .lt else if b < a then .gt else
    if a.isNaN != b.isNaN then (if a.isNaN then .gt else .lt) else .eq

private def cmpSeq {α : Type} (cmp : α → α → Ordering) : List α → List α → Ordering
  | [], [] => .eq
  | [], _ => .lt
  | _, [] => .gt
  | x :: xs, y :: ys =>
    match cmp x y with
    | .eq => cmpSeq cmp xs ys
    | ord => ord

private def cmpN : Nat → V → V → Ordering
  | 0, a, b => compare (typeRank a) (typeRank b)
  | _+1, .int a, .int b => compare a b
  | _+1, .flt a, .flt b => cmpFloat a b
  | _+1, .int a, .flt b => cmpFloat (intFloat a) b
  | _+1, .flt a, .int b => cmpFloat a (intFloat b)
  | _+1, .str a, .str b => compare a b
  | _+1, .date a, .date b =>
    match epochNs? a, epochNs? b with
    | some x, some y => compare x y
    | _, _ => compare a b
  | _+1, .dur a, .dur b => compare a b
  | _+1, .bool a, .bool b => compare a b
  | n+1, .arr a, .arr b => cmpSeq (cmpN n) a b
  | n+1, .obj a, .obj b =>
    let cmpPair := fun (p q : String × V) =>
      match compare p.1 q.1 with
      | .eq => cmpN n p.2 q.2
      | ord => ord
    cmpSeq cmpPair (a.mergeSort (fun x y => x.1 ≤ y.1)) (b.mergeSort (fun x y => x.1 ≤ y.1))
  | _+1, a, b => compare (typeRank a) (typeRank b)

def compareV (a b : V) : Ordering :=
  cmpN (height a) a b

private def numOp? (op : String) (x y : V) : Option V := do
  let af ← operand? x
  let bf ← operand? y
  match op with
  | "+" => return V.num (af+bf)
  | "-" => return V.num (af-bf)
  | "*" => return V.num (af*bf)
  | "/" => return V.num (af/bf)
  | _ => none

private def arith? (op : String) (a b : V) : Option V := do
  match op, a, b with
  | "+", .date d, .dur n | "+", .dur n, .date d => return .date (formatISO ((← epochNs? d) + n))
  | "-", .date d, .dur n => return .date (formatISO ((← epochNs? d) - n))
  | "-", .date d, .date e => return .dur ((← epochNs? d) - (← epochNs? e))
  | "+", .dur m, .dur n => return .dur (m+n)
  | "-", .dur m, .dur n => return .dur (m-n)
  | "*", .dur m, .int n | "*", .int n, .dur m => return .dur (m*n)
  | "/", .dur m, .int n => if n == 0 then none else return .dur (m.tdiv n)
  | "/", .dur m, .dur n => return V.num (intFloat m / intFloat n)
  | _, _, _ => numOp? op a b

def opEval (op : String) (lhs rhs : Eval) : Eval := fun r => do
  let a ← lhs r
  match op with
  | "and" | "&&" =>
    if ← toBool a then return .bool (← toBool (← rhs r)) else return .bool false
  | "or" | "||" =>
    if ← toBool a then return .bool true else return .bool (← toBool (← rhs r))
  | _ =>
    let b ← rhs r
    match op with
    | "==" => return .bool (compareV a b == .eq)
    | "!=" | "<>" => return .bool (compareV a b != .eq)
    | "<" => return .bool (compareV a b == .lt)
    | ">" => return .bool (compareV a b == .gt)
    | "<=" => return .bool (compareV a b != .gt)
    | ">=" => return .bool (compareV a b != .lt)
    | _ =>
      match arith? op a b with
      | some v => return v
      | none => throw ("Expected numeric operands, found " ++ a.display ++ " " ++ op ++ " " ++ b.display)

end Ag.ExprOps

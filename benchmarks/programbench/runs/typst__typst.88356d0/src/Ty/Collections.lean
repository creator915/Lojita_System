import Ty.Types
import Ty.Serialize
import Ty.Numeric
import Ty.Extras
import Ty.Strings
namespace Ty.Collections
open Ty.Types
open Ty.Serialize
open Ty.Numeric
open Ty.Extras
open Ty.Strings

abbrev Apply := Val → List Val → Result

def atArg (vs : List Val) (i : Nat := 0) := vs[i]?.getD .nil
def opt (fs : Fields) (k : String) (d : Val := .nil) := (fs.lookup k).getD d
def asInt (v : Val) : Int := match v with | .int i => i | _ => Numeric.truncInt v.num
def truth (v : Val) := v.string == "true"
def pos (n : Nat) (i : Int) : Int := if i < 0 then n+i else i
def noMethod (v : Val) (s : String) := "type " ++ kindName v ++ " has no method \x60" ++ s ++ "\x60"
def absent (k : String) := "dictionary does not contain key " ++ quote k
def noDef := " and no default value was specified"

def entries (fs : Fields) := fs.map (fun (k,x) => Val.arr [.str k, x])
def asDict (xs : List Val) : Result := do
  let mut fs := []
  for x in xs do
    let .arr [.str k,v] := x | throw "expected an array of pairs"
    fs := insert fs k v
  return .dict fs

def containsVal (v x : Val) := match v with
  | .arr xs => xs.any (same x)
  | .str s => Strings.contains s x
  | .dict fs => (fs.lookup x.string).isSome
  | _ => false

def contentSeq (v : Val) := match v with
  | .obj "content" "sequence" _ => (v.get "children").list
  | .str s => [txt s]
  | .nil => []
  | _ => [v]

def operation (op : String) (a b : Val) : Result := do
  if op == "in" || op == "not in" then return .bool (containsVal b a == (op == "in"))
  if let some r := Numeric.binary op a b then
    match r with
    | .error s => if !s.startsWith "cannot apply" then throw s
    | .ok v => return v
  if let some r := Extras.binary op a b then return ← r
  if op == "==" || op == "!=" then return .bool (same a b == (op == "=="))
  let x := kindName a
  let y := kindName b
  match op with
  | "+" | "join" =>
    match a,b with
    | .nil,_ => return b
    | _,.nil => return a
    | .str s,.str t => return .str (s++t)
    | .arr xs,.arr ys => return .arr (xs++ys)
    | .dict fs,.dict gs => return .dict (merge fs gs)
    | .obj "alignment" s _,.obj "alignment" t _ => return .obj "alignment" (s ++ " + " ++ t) []
    | _, _ =>
      if ["str","content","symbol"].contains a.kind && ["str","content","symbol"].contains b.kind then
        return content "sequence" [("children", .arr (contentSeq a ++ contentSeq b))]
      if op == "+" then throw ("cannot add "++x++" and "++y)
      throw ("cannot join "++x++" with "++y)
  | "-" => throw ("cannot subtract "++y++" from "++x)
  | "*" =>
    let (v,n) := if a.kind == "int" then (b,a) else (a,b)
    if let .int i := n then
      if i < 0 || i > 1000000 then throw "cannot repeat this many times"
      if let .str s := v then return .str (repeatStr i.toNat s)
      if let .arr xs := v then return .arr (List.replicate i.toNat xs).flatten
    throw ("cannot multiply "++x++" with "++y)
  | "/" => throw ("cannot divide "++x++" by "++y)
  | "and" | "or" =>
    if a.kind != "bool" || b.kind != "bool" then throw ("expected boolean, found " ++ (if a.kind != "bool" then x else y))
    return .bool (truth b)
  | _ =>
    if a.kind == "str" && b.kind == "str" then
      let s := a.string
      let t := b.string
      return .bool (match op with
        | "<" => s < t
        | ">" => s > t
        | "<=" => s ≤ t
        | _ => s ≥ t)
    throw ("cannot compare "++x++" and "++y)

def dictMethod (fs : Fields) (name : String) (args : List Val) (named : Fields) (call : Apply) : Result := do
  match name with
  | "len" => return .int fs.length
  | "keys" => return .arr (fs.map fun (k,_) => .str k)
  | "values" => return .arr (fs.map Prod.snd)
  | "pairs" => return .arr (entries fs)
  | "map" => return .arr (← (entries fs).mapM fun v => call (atArg args) [v])
  | "at" =>
    let k := (atArg args).string
    let some v := fs.lookup k <|> named.lookup "default" | throw (absent k ++ noDef)
    return v
  | _ =>
    if let some f := fs.lookup name then return ← call f args
    throw (noMethod (.dict fs) name)

def flat : Nat → List Val → List Val
  | 0, vs => vs
  | n+1, vs => vs.flatMap fun x => match x with | .arr l => flat n l | _ => [x]

def rangeVals (args : List Val) (named : Fields) : Result := do
  let a := asInt (atArg args)
  let start := if args.length == 1 then 0 else a
  let stop := if args.length == 1 then a else asInt (atArg args 1)
  let step := asInt (opt named "step" (.int 1))
  if step == 0 then throw "number must not be zero"
  let count := (if step > 0 then (stop-start+step-1) / step else (start-stop-step-1) / (-step)).toNat
  if count > 1000000 then throw "number too large"
  return .arr ((List.range count).map fun i => .int (start + Int.ofNat i*step))

def arrayMethod (xs : List Val) (name : String) (args : List Val) (named : Fields) (call : Apply) : Result := do
  let a := atArg args
  let b := atArg args 1
  let n := xs.length
  let key := fun (v : Val) => match named.lookup "key" with
    | none | some .nil => Except.ok v
    | some f => call f [v]
  match name with
  | "len" => return .int n
  | "first" | "last" =>
    let some x := (if name == "first" then xs.head? else xs.getLast?) | throw "array is empty"
    return x
  | "at" =>
    let i := asInt a
    let j := pos n i
    if j >= 0 then
      if let some x := xs[j.toNat]? then return x
    if let some x := named.lookup "default" then return x
    throw ("array index out of bounds (index: " ++ toString i ++ ", len: " ++ toString n ++ ")" ++ noDef)
  | "slice" =>
    let start := (pos n (asInt a)).toNat
    let stop := if let some k := named.lookup "count" then start + (asInt k).toNat else
      if b.kind == "none" then n else (pos n (asInt b)).toNat
    return .arr ((xs.drop start).take (stop-start))
  | "rev" => return .arr xs.reverse
  | "flatten" => return .arr (flat 96 xs)
  | "to-dict" => return ← asDict xs
  | "enumerate" =>
    let start := asInt (opt named "start")
    return .arr (xs.zipIdx.map fun (v,i) => .arr [.int (start+i),v])
  | "zip" =>
    let rows := xs :: args.map Val.list
    let k := rows.foldl (fun z l => min z l.length) n
    return .arr ((List.range k).map fun i => .arr (rows.map (fun l => atArg l i)))
  | "map" => return .arr (← xs.mapM fun v => call a [v])
  | "filter" | "find" | "position" | "any" | "all" =>
    let mut rev := []
    for v in xs, i in [:n] do
      let r ← call a [v]
      let .bool t := r | throw ("expected boolean, found " ++ kindName r)
      if t then
        if name == "any" then return .bool true
        if name == "find" then return v
        if name == "position" then return .int i
        rev := v :: rev
      else if name == "all" then return .bool false
    return (match name with
      | "any" | "all" => .bool (name == "all")
      | "filter" => .arr rev.reverse
      | _ => .nil)
  | "fold" => xs.foldlM (fun acc x => call b [acc,x]) a
  | "sum" | "product" | "reduce" =>
    if let x :: ys := xs then
      ys.foldlM (fun z v => if name == "reduce" then call a [z,v] else operation (if name == "sum" then "+" else "*") z v) x
    else
      let some d := named.lookup "default" | throw ("cannot calculate " ++ name ++ " of empty array with no default")
      return d
  | "join" =>
    let mut out := Val.nil
    for v in xs, i in [:n] do
      if i > 0 then out ← operation "join" out (if i+1 == n then opt named "last" a else a)
      out ← operation "join" out v
    return out
  | "sorted" | "dedup" =>
    let keyed ← xs.mapM fun v => do return (← key v,v)
    if name == "sorted" then
      let le := fun (a b : Val × Val) => match operation "<=" a.1 b.1 with
        | .ok (.bool t) => t
        | _ => true
      return .arr ((keyed.mergeSort le).map Prod.snd)
    let mut keys := []
    let mut rev := []
    for (k,v) in keyed do
      if !keys.any (same k) then
        keys := k::keys
        rev := v::rev
    return .arr rev.reverse
  | "chunks" | "windows" =>
    let size := (asInt a).toNat
    if size == 0 then throw "number must be positive"
    let window := name == "windows"
    let count := if window then n+1-size else if truth (opt named "exact") then n/size else (n+size-1)/size
    return .arr ((List.range count).map fun i => .arr ((xs.drop (if window then i else i*size)).take size))
  | "intersperse" => return .arr (xs.intersperse a)
  | "split" =>
    let (rows,last) := xs.foldl (fun (rows,acc) x => if same x a then (Val.arr acc.reverse :: rows,[]) else (rows,x::acc))
      (([] : List Val),([] : List Val))
    return .arr (Val.arr last.reverse :: rows).reverse
  | _ => throw (noMethod (.arr xs) name)

end Ty.Collections

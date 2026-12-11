import Jq.Types
import Jq.Core
import Jq.Ops
import Jq.Json
namespace Jq.Paths
open Jq.Types Jq.Core

open Jq.Ops

def children : J → List (J × J)
  | .obj xs => xs.map fun (k,v) => (.str k,v)
  | .arr xs => xs.zipIdx.map fun (v,i) => (jnat i,v)
  | _ => []

def iterate (base : J) : Step :=
  if base.isContainer then emit base.items else failMsg ("Cannot iterate over " ++ describe base)

def getAt (base : J) (ks : List J) : Except String J :=
  ks.foldlM index base

def getPath (base path : J) : Except String J :=
  match path with
  | .arr ks => getAt base ks
  | _ => .error "Path must be specified as an array"

def idx (n : Nat) (k : J) : Int :=
  let i := toInt k
  if i < 0 then n + i else i

def bounds (n : Nat) (k : J) : Nat × Nat :=
  let a := k.get "start"
  let b := k.get "end"
  let l := if a.isNull then 0 else min (idx n a).toNat n
  let r := if b.isNull then n else min (idx n b).toNat n
  (l,max r l)

def setKey (x k v : J) : Except String J := do
  match x,k with
  | .obj _, .str s | .null, .str s => return x.put s v
  | .arr _, .num _ | .null, .num _ =>
    let vs := x.items
    let i := idx vs.length k
    if i < 0 then throw "Out of bounds negative array index"
    if i > 1000000 then throw "Array index too large"
    let n := i.toNat
    if n < vs.length then return .arr (vs.set n v)
    return .arr (vs ++ List.replicate (n - vs.length) .null ++ [v])
  | .arr vs, .obj _ =>
    let (l,r) := bounds vs.length k
    if v.kind != "array" then throw "A slice of an array can only be assigned another array"
    return .arr (vs.take l ++ v.items ++ vs.drop r)
  | _,_ =>
    let _ ← index x k
    throw ("Cannot index " ++ x.kind ++ " with " ++ k.kind)

def setAt (base : J) (keys : List J) (value : J) : Except String J := do
  match keys with
  | [] => return value
  | k :: more =>
    let child ← index base k
    let newValue ← setAt child more value
    setKey base k newValue

def setPath (base path value : J) : Except String J :=
  match path with
  | .arr ks => setAt base ks value
  | _ => .error "Path must be specified as an array"

def eraseAt (fuel : Nat) (x : J) (paths : List (List J)) : Except String J := do
  match fuel with
  | 0 => return x
  | n+1 =>
    if paths.isEmpty then return x
    if paths.any List.isEmpty then return .null
    if x.isNull then return .null
    let mut parts := []
    for path in paths do
      if let k :: rest := path then
        let _ ← index x k
        parts := (k,rest) :: parts
    let mut kept := []
    let len := x.items.length
    for (k,v) in children x do
      let sub := parts.filterMap fun (a,tail) =>
        let hit := match k,a with
          | .num _, .num _ => idx len a == toInt k
          | .num _, .obj _ =>
            let (l,r) := bounds len a
            l <= (toInt k).toNat && (toInt k).toNat < r
          | _,_ => equal k a
        if hit then some tail else none
      unless sub.any List.isEmpty do
        let y ← eraseAt n v sub
        kept := (k.asStr,y) :: kept
    if x.kind == "array" then return .arr (kept.reverse.map Prod.snd)
    if x.kind == "object" then return .obj kept.reverse
    return x

def delPaths (base : J) (paths : List J) : Except String J := do
  if paths.any (·.kind != "array") then throw "Path must be specified as an array"
  eraseAt 512 base (paths.map J.items)

def pathsWith (fuel : Nat) (x : J) (p : List J := []) : List (List J × J) :=
  match fuel with
  | 0 => []
  | n+1 => (children x).flatMap fun (k,v) =>
    let path := p ++ [k]
    (path,v) :: pathsWith n v path

def resolve (x p : J) (k : J → Step) : Step :=
  chain (liftJ (getPath x p)) k

def descend (ev : Eval) (c : Context) (x : J) (base : F) (key : J) : Step :=
  if c.track then
    chain (ev c base x) fun p => resolve x p fun v =>
      match index v key with
      | .ok _ => one (.arr (p.items ++ [key]))
      | .error e => failMsg e
  else chain (ev c base x) fun v => liftJ (index v key)

def navigation (ev : Eval) (c : Context) (f : F) (x : J) : Step :=
  let a := f.atN 0
  match f.tag with
  | "field" => descend ev c x a (.str f.s)
  | "idx" => chain (ev c.plain (f.atN 1) x) (descend ev c x a)
  | "slice" =>
    chain (ev c.plain (f.atN 1) x) fun l =>
    chain (ev c.plain (f.atN 2) x) fun r =>
      if c.track then descend ev c x a (.obj [("start",l),("end",r)])
      else chain (ev c a x) fun v => liftJ (slice v l r)
  | "each" =>
    if c.track then chain (ev c a x) fun p => resolve x p fun v =>
      if v.isContainer then emit ((children v).map fun (k,_) => .arr (p.items ++ [k]))
      else iterate v
    else chain (ev c a x) iterate
  | _ => one (if c.track then .arr [] else x)

def pipe (ev : Eval) (c : Context) (a b : F) (x : J) : Step :=
  if c.track then chain (ev c a x) fun p => resolve x p fun v =>
    chain (ev c b v) fun q => one (.arr (p.items ++ q.items))
  else chain (ev c a x) (ev c b)

def change (ev : Eval) (c : Context) (x : J) (paths : List J) (rhs : F) : Step :=
  fun w => Id.run do
    let mut y := x
    let mut deleted := []
    let mut state := w
    for p in paths do
      let (vs,st) := resolve y p (fun v => limitTo 1 (ev c.plain rhs v)) state
      if st.stopped then return ([],st)
      state := st
      match vs with
      | [] => deleted := p :: deleted
      | v::_ =>
        match setPath y p v with
        | .ok z => y := z
        | .error e => return failMsg e st
    return liftJ (delPaths y deleted) state

def assignment (ev : Eval) (c : Context) (op : String) (a b : F) (x : J) : Step :=
  let paths := ev {c with track := true} a x
  if op == "|=" then collect paths fun ps => change ev c x ps b
  else chain (ev c.plain b x) fun val =>
    collect paths fun ps =>
    if op == "=" then liftJ (ps.foldlM (fun y p => setPath y p val) x)
    else
      let op' := (op.dropEnd 1).toString
      liftJ (ps.foldlM (fun y p => do
        let old ← getPath y p
        let v ← if op' == "//" then pure (if old.truth then old else val)
                else binary op' old val
        setPath y p v) x)

def fromStream (xs : List J) : Except String (List J) := do
  let mut cur := J.null
  let mut out := []
  for item in xs do
    match item.items with
    | [key,v] =>
      if key.items.isEmpty then out := v :: out
      else cur ← setPath cur key v
    | [key] =>
      if key.items.length == 1 then
        out := cur :: out
        cur := .null
    | _ => pure ()
  return out.reverse

end Jq.Paths

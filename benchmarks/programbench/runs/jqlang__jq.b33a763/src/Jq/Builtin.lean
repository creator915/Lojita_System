import Jq.Types
import Jq.Core
import Jq.Ops
import Jq.Json
import Jq.Paths
import Jq.Regex
import Jq.Strings
namespace Jq.Builtin
open Jq.Types Jq.Core

open Jq.Ops Jq.Paths

def isNum (x : J) := x.kind == "number"

def negate (x : J) : Except String J :=
  match x with
  | .num s => .ok (.num (if s.startsWith "-" then (s.drop 1).toString else if s == "NaN" || cmp x (jnat 0) == .eq then s else "-" ++ s))
  | _ => .error (describe x ++ " cannot be negated")

def lengthOf (x : J) : Except String J :=
  match x with
  | .null => .ok (jnat 0)
  | .arr vs => .ok (jnat vs.length)
  | .obj vs => .ok (jnat vs.length)
  | .num s => if s.startsWith "-" then negate x else .ok x
  | .str s => .ok (jnat s.length)
  | _ => .error (describe x ++ " has no length")

def keys (x : J) (sorted : Bool) : Except String J :=
  match x with
  | .arr vs => .ok (.arr ((List.range vs.length).map jnat))
  | .obj vs =>
    let ks := vs.map Prod.fst
    .ok (.arr ((if sorted then ks.mergeSort (· <= ·) else ks).map J.str))
  | _ => .error (describe x ++ " has no keys")

def toNumber (x : J) : Except String J := do
  if isNum x then return x
  if let .str s := x then
    if !s.isEmpty && s.trimAscii.toString == s then
      if let .ok (.num n) := Jq.Json.fromJson s then return .num n
  throw (describe x ++ " cannot be parsed as a number")

def addAll (vs : List J) : Except String J :=
  vs.foldlM (binary "+") .null

def has (x y : J) : Except String J := do
  match x,y with
  | .null,_ => return .bool false
  | .obj fields,.str k => return .bool (fields.any (·.1 == k))
  | .arr vs,.num _ =>
    let i := toInt y
    return .bool (0 <= i && i.toNat < vs.length)
  | _,_ => throw ("Cannot check whether " ++ x.kind ++ " has a " ++ y.kind ++ " key")

def containsVal (fuel : Nat) (x y : J) : Bool :=
  match fuel with
  | 0 => false
  | n+1 =>
    match x,y with
    | .str s,.str q => s.contains q
    | .arr vs,.arr qs => qs.all fun q => vs.any fun v => containsVal n v q
    | .obj vs,.obj qs => qs.all fun (k,q) =>
      vs.any fun (k',v) => k == k' && containsVal n v q
    | _,_ => equal x y

def contains (x y : J) : Except String J :=
  if x.kind != y.kind || (x.kind == "boolean" && x.truth != y.truth) then .error (describe x ++ " and " ++ describe y ++ " cannot have their containment checked")
  else .ok (.bool (containsVal 512 x y))

def findIndices (x y : J) : Except String (List J) := do
  let (xs,ys) ← match x,y with
    | .arr vs,.arr qs => pure (vs,qs)
    | .arr vs,_ => pure (vs,[y])
    | .str s,.str t =>
      let cv (r : String) := r.toList.map (fun c => J.str (String.singleton c))
      pure (cv s,cv t)
    | _,_ =>
      let _ ← index x y
      pure ([],[])
  let m := ys.length
  if m == 0 then return []
  let mut out := []
  let mut rest := xs
  for i in [:xs.length+1-m] do
    if (rest.take m |>.zip ys).all (fun (a,b) => equal a b) then out := jnat i :: out
    rest := rest.tail
  return out.reverse

def flattenVals (fuel : Nat) (vs : List J) : List J :=
  match fuel with
  | 0 => vs
  | n+1 => vs.flatMap fun v => match v with
    | .arr sub => flattenVals n sub
    | _ => [v]

def entries (x : J) : Except String J := do
  let _ ← keys x false
  return .arr ((children x).map fun (k,v) => .obj [("key",k),("value",v)])

def fromEntries (x : J) : Except String J := do
  if !x.isContainer then throw ("Cannot iterate over " ++ describe x)
  let mut result := J.obj []
  for pair in x.items do
    let mut k := J.null
    for name in ["key","Key","name","Name"] do
      k ← index pair (.str name)
      if k.truth then break
    let v := if pair.fields.any (·.1 == "value") then pair.get "value" else pair.get "Value"
    if let .str key := k then result := result.put key v
    else throw ("Cannot use " ++ describe k ++ " as object key")
  return result

def groupSorted (kvs : List (J × J)) : List (List J) := Id.run do
  let mut last := none
  let mut groups := []
  let mut cur := []
  for (k,v) in kvs do
    if let some prev := last then
      if !equal k prev then
        groups := cur.reverse :: groups
        cur := []
    last := some k
    cur := v :: cur
  if !cur.isEmpty then groups := cur.reverse :: groups
  return groups.reverse

def sorting (name : String) (kvs : List (J × J)) : J :=
  let sorted := kvs.mergeSort fun a b => cmp a.1 b.1 != .gt
  match name with
  | "max" | "max_by" => (sorted.getLast?.map Prod.snd).getD .null
  | "min" | "min_by" => (sorted.head?.map Prod.snd).getD .null
  | "group_by" => .arr ((groupSorted sorted).map J.arr)
  | "unique" | "unique_by" => .arr ((groupSorted sorted).filterMap List.head?)
  | _ => .arr (sorted.map Prod.snd)

def sortError (name : String) (x : J) : Step :=
  if name == "sort" || name == "unique" then
    failMsg (describe x ++ " cannot be sorted, as it is not an array")
  else failMsg (describe x ++ " and " ++ describe x ++ " cannot be iterated over")

def bsearch (x y : J) : J := Id.run do
  let xs := x.items.toArray
  let mut lo := 0
  let mut hi := xs.size
  for _ in [:xs.size+1] do
    if hi <= lo then break
    let mid := (lo+hi)/2
    match cmp xs[mid]! y with
    | .eq => return jnat mid
    | .lt => lo := mid+1
    | .gt => hi := mid
  return jint (-(Int.ofNat lo)-1)

def combinations (x : J) (n : Option J) : List J :=
  let sets := match n with
    | none => x.items
    | some z => List.replicate (min 256 (toInt z).toNat) x
  let result := sets.reverse.foldl (fun (acc : List (List J)) set =>
    set.items.flatMap fun v => acc.map fun ys => v :: ys) [[]]
  result.map J.arr

def transpose (x : J) : J :=
  let rows := x.items.map J.items
  let maxLen := rows.foldl (fun m r => max m r.length) 0
  .arr ((List.range maxLen).map fun i => .arr (rows.map fun row => row[i]?.getD .null))

def sequenceRange (args : List J) : Step :=
  let (lo,hi,inc) := match args with
    | [stop] => (jnat 0, stop, jnat 1)
    | [a,b] => (a,b,jnat 1)
    | [a,b,d] => (a,b,d)
    | _ => (J.null,J.null,J.null)
  if !args.all isNum then failMsg "Range bounds must be numeric"
  else
    let increasing := cmp inc (jnat 0)
    if increasing == .eq then emit [] else
    let dir := if increasing == .gt then Ordering.lt else Ordering.gt
    let make := fun (_ : Unit) => Id.run do
      let mut xs := []
      let mut v := lo
      for _ in [:1000000] do
        if cmp v hi != dir then break
        xs := v :: xs
        let .ok next := binary "+" v inc | break
        v := next
      return xs.reverse
    match lo.asStr.toInt?,hi.asStr.toInt?,inc.asStr.toInt? with
    | some a,some b,some d =>
      let count := ((b-a).natAbs + d.natAbs - 1) / d.natAbs
      if cmp lo hi != dir then emit []
      else emit ((List.range (min 1000000 count)).map fun i => jint (a + Int.ofNat i*d))
    | _,_,_ => emit (make ())

def typePred (name : String) (x : J) : Bool :=
  match name with
  | "arrays" => x.kind == "array"
  | "objects" => x.kind == "object"
  | "iterables" => x.isContainer
  | "booleans" => x.kind == "boolean"
  | "numbers" => isNum x
  | "strings" => x.kind == "string"
  | "nulls" => x.isNull
  | "values" => !x.isNull
  | "scalars" => !x.isContainer
  | "finites" => isNum x && !x.asStr.endsWith "Infinity"
  | "normals" =>
    match mathFn "isnormal" x [] with
    | some (.ok r) => r.truth
    | _ => false
  | _ => false

def rawText (x : J) := match x with
  | .str s => s
  | _ => Jq.Json.dump x

def logText (debug : Bool) (x : J) : String :=
  if debug then Jq.Json.dump (.arr [.str "DEBUG:",x]) ++ "\n"
  else match x with
    | .str s => s
    | .null => ""
    | _ => Jq.Json.dump x

def nextInput (many : Bool) (cap : Nat) : Step := fun w => Id.run do
  let mut xs := []
  let mut state := w
  for item in (if many && cap != 100000 then w.pending.take cap else w.pending) do
    state := { state with pending := state.pending.tail, file := item.file, line := item.line }
    if !item.err.isEmpty then return (xs.reverse,{state with err := some (.str item.err)})
    xs := item.val :: xs
    if !many then return (xs,state)
  if state.file.isEmpty then state := {state with file := "<stdin>"}
  if many then return (xs.reverse,state)
  return failMsg "break" state

def extras (c : Context) (name : String) (x : J) (args : List J) : Step :=
  let a := args.headD .null
  let b := args[1]?.getD .null
  match name with
  | "error" =>
    let v := args.headD x
    failVal v
  | "halt" => fun w => ([],{w with halt := some 0})
  | "halt_error" => fun w =>
    let rc := if args.isEmpty then 5 else (toInt a).toNat
    ([],{w with log := w.log ++ logText false x, halt := some rc})
  | "debug" | "stderr" => fun w =>
    ([x],{w with log := w.log ++ (if name == "stderr" then rawText x else logText true x)})
  | "input" | "inputs" => nextInput (name == "inputs") c.cap
  | "input_filename" => fun w => ([if w.file.isEmpty then .null else .str w.file],w)
  | "input_line_number" => fun w => ([jnat w.line],w)
  | "env" => one c.env
  | "now" => one c.now
  | "builtins" => one (.arr (builtins.map J.str))
  | "have_literal_numbers" | "have_decnum" => one (.bool true)
  | "get_search_list" => one (.arr (c.libs.map J.str))
  | "get_jq_origin" => one (.str "/workspace")
  | "get_prog_origin" => one (.str c.origin)
  | "modulemeta" =>
    if x.kind != "string" then failMsg "modulemeta input module name must be a string"
    else match c.metadata.lookup x.asStr with
      | some info => one info
      | none => failMsg ("module not found: " ++ x.asStr)
  | "match" | "test" | "scan" | "capture" | "splits" =>
    liftMany (Jq.Regex.regex name x args)
  | _ =>
    if name == "split" && args.length == 2 then liftMany (Jq.Regex.regex name x args)
    else if name == "isfinite" then one (.bool (typePred "finites" x))
    else match Jq.Strings.builtin Jq.Json.dump name x args with
    | some vs => liftMany vs
    | none => match mathFn name x args with
      | some v => liftJ v
      | none => failMsg (name ++ " is not available")

def simple (c : Context) (name : String) (x : J) (args : List J) : Step :=
  let a := args.headD .null
  let b := args[1]?.getD .null
  match name with
  | "empty" => emit []
  | "not" => one (.bool (!x.truth))
  | "type" => one (.str x.kind)
  | "length" => liftJ (lengthOf x)
  | "abs" => if cmp x (jnat 0) == .lt then liftJ (negate x) else one x
  | "keys" | "keys_unsorted" => liftJ (keys x (name == "keys"))
  | "tonumber" => liftJ (toNumber x)
  | "fromjson" =>
    if let .str s := x then liftJ (Jq.Json.fromJson s)
    else failMsg (describe x ++ " only strings can be parsed")
  | "has" => liftJ (has x a)
  | "in" => liftJ (has a x)
  | "inside" => liftJ (contains a x)
  | "contains" => liftJ (contains x a)
  | "getpath" => liftJ (getPath x a)
  | "setpath" => liftJ (setPath x a b)
  | "delpaths" =>
    if a.kind != "array" then failMsg "Paths must be specified as an array"
    else liftJ (delPaths x a.items)
  | "to_entries" => liftJ (entries x)
  | "from_entries" => liftJ (fromEntries x)
  | "range" => sequenceRange args
  | "index" | "rindex" | "indices" =>
    liftJ (do
      let hits ← findIndices x a
      return match name with
        | "index" => hits.headD .null
        | "rindex" => hits.getLast?.getD .null
        | _ => .arr hits)
  | "sort" | "unique" | "max" | "min" =>
    if x.kind != "array" then sortError name x
    else one (sorting name (x.items.map fun v => (v,v)))
  | "add" => collect (iterate x) fun vs => liftJ (addAll vs)
  | "flatten" =>
    let depth := if args.isEmpty then 512 else toInt a
    if depth < 0 then failMsg "flatten depth must not be negative"
    else collect (iterate x) fun vs => one (.arr (flattenVals depth.toNat vs))
  | "bsearch" => one (bsearch x a)
  | "reverse" => one (.arr x.items.reverse)
  | "transpose" => one (transpose x)
  | "combinations" => emit (combinations x args.head?)
  | "first" => liftJ (index x (jnat 0))
  | "last" => liftJ (index x (jint (-1)))
  | "nth" => liftJ (index x a)
  | "arrays" | "objects" | "iterables" | "booleans" | "numbers" | "strings" | "nulls" | "values"
  | "scalars" | "normals" | "finites" => if typePred name x then one x else emit []
  | "tostream" => emit (Jq.Json.streamOf x)
  | _ => extras c name x args

end Jq.Builtin

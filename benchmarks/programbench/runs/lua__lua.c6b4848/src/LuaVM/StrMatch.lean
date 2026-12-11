import LuaVM.Types
import LuaVM.StrBase
import LuaVM.StrPattern
namespace LuaVM.StrMatch
open LuaVM.Types LuaVM.StrBase LuaVM.StrPattern

def liftPattern {α : Type} (name : String) : Except String α → M α
  | .ok x => pure x
  | .error e => failLua e ("in function '" ++ name ++ "'")

def findMatch (name : String) (xs : List Val) : M (List Val) := do
  let s := buf (← strArg name xs 1)
  let pat ← strArg name xs 2
  let init := start (← optInt name xs 3 1) s.size
  let find := name == "string.find"
  if find && ((arg xs 4).truth || !(pat.toList.any (fun c => "^$*+?.([%-".toList.contains c))) then
    let some i := plainSearch s (buf pat) init | return [.nil]
    return [intV (i+1), intV (i+pat.length)]
  let some (i,h) ← liftPattern name (search (compile pat) s init) | return [.nil]
  let cs ← liftPattern name (captures s i h (!find))
  return if find then intV (i+1) :: intV h.stop :: cs else cs

def iterPrefix := "string.gmatch#"

def newIter (name : String) (xs : List Val) : M (List Val) := do
  let text ← strArg name xs 1
  let pat ← strArg name xs 2
  let pos := start (← optInt name xs 3 1) text.length
  let t ← allocTab [(.int 1, .str text), (.int 2, .str pat), (.int 3, intV pos)]
  let .tab id := t | return []
  return [.native (iterPrefix ++ toString id)]

def nextIter (name : String) : M (List Val) := do
  let some id := (name.drop iterPrefix.length).toString.toNat? | return []
  let t := Val.tab id
  let .int cur ← rawGet t (.int 3) | return []
  let .str text ← rawGet t (.int 1) | return []
  let .str pat ← rawGet t (.int 2) | return []
  let s := buf text
  let lastEnd := match ← rawGet t (.int 4) with | .int i => some i.toNat | _ => none
  let some (i,h) ← liftPattern "string.gmatch" (search (compile pat false) s cur.toNat lastEnd) |
    setTab t {}
    return []
  rawSet t (.int 3) (intV h.stop)
  rawSet t (.int 4) (intV h.stop)
  liftPattern "string.gmatch" (captures s i h true)

def numbered (s : Buf) (i : Nat) (h : Hit) (n : Nat) : Except String Val :=
  if n == 0 || (n == 1 && h.caps.isEmpty) then .ok (.str (slice s i h.stop))
  else match h.caps[n-1]? with
    | some c => captureVal s c
    | none => .error (errorRef n)

def expand (s : Buf) (i : Nat) (h : Hit) : List Char → List Char → Except String String
  | [], acc => .ok (String.ofList acc.reverse)
  | '%' :: '%' :: cs, acc => expand s i h cs ('%' :: acc)
  | '%' :: k :: cs, acc => do
    if !asciiDigit k then throw "invalid use of '%' in replacement string"
    let v ← numbered s i h (k.toNat-48)
    expand s i h cs ((((asStr? v).getD "").toList).reverse ++ acc)
  | ['%'], _ => .error "invalid use of '%' in replacement string"
  | c :: cs, acc => expand s i h cs (c :: acc)

def indexTable (invoke : Invoke) (key : Val) : Nat → Val → M Val
  | 0, _ => failLua "'__index' chain too long; possible loop"
  | k+1, v => do
    let x ← rawGet v key
    if !(x.eqv .nil) then return x
    let m ← metaField v "__index"
    match m with
    | .nil =>
      if let .tab _ := v then return .nil
      failLua ("attempt to index a " ++ v.kind ++ " value")
    | .fn _ | .native _ => return arg (← invoke m [v,key]) 1
    | _ => indexTable invoke key k m

def replacement (invoke : Invoke) (s : Buf) (i : Nat) (h : Hit) (repl : Val) : M String := do
  if let some template := asStr? repl then
    return ← liftPattern "string.gsub" (expand s i h template.toList [])
  let v ← match repl with
    | .tab _ => do
      let key ← liftPattern "string.gsub" (numbered s i h 1)
      indexTable invoke key 2000 repl
    | _ => do
      let vs ← liftPattern "string.gsub" (captures s i h true)
      pure (arg (← invoke repl vs) 1)
  if !v.truth then return slice s i h.stop
  let some text := asStr? v | failLua ("invalid replacement value (a " ++ v.kind ++ ")")
  return text

def gsub (invoke : Invoke) (xs : List Val) : M (List Val) := do
  let name := "string.gsub"
  let s := buf (← strArg name xs 1)
  let pattern ← strArg name xs 2
  let repl := arg xs 3
  match repl with
  | .str _ | .int _ | .float _ | .nan _ | .tab _ | .fn _ | .native _ => pure ()
  | _ => bad name 3 "string/function/table expected"
  let p := compile pattern
  let limit := min (s.size+1) (← optInt name xs 4 (s.size+1)).toNat
  let rec go : Nat → Nat → Nat → Option Nat → List String → M (List Val)
    | count, fromPos, n, lastEnd, acc => do
      let doneNow := fun () => [Val.str (String.join ((slice s fromPos s.size :: acc).reverse)), intV n]
      match count with
      | 0 => return doneNow ()
      | fuel+1 =>
        let some (i,h) ← liftPattern name (search p s fromPos lastEnd) | return doneNow ()
        let r ← replacement invoke s i h repl
        let acc := r :: slice s fromPos i :: acc
        if p.anchored then
          return [.str (String.join ((slice s h.stop s.size :: acc).reverse)), intV (n+1)]
        go fuel h.stop (n+1) (some h.stop) acc
  go limit 0 0 none []

end LuaVM.StrMatch

import Fblog.LuaString
import Fblog.LuaVM
import Fblog.LuaPat
import Fblog.LuaNum
namespace Fblog.LuaLib
open Fblog.LuaVM
open Fblog.LuaNum (N)
open Fblog.LuaPat (Bytes bytes asString)
open Fblog.LuaString

def tableRange (a : Args) (id : Nat) (i j : Int) : M (List V) := do
  let len := (j-i+1).toNat
  if len > 200000 then return ← a.err "too many results to unpack"
  (List.range len).mapM (fun (k : Nat) => getKey id (vi (i+k)))

def insertByM (before : V → V → M Bool) (v : V) : List V → M (List V)
  | [] => pure [v]
  | x::xs => do
    if ← before v x then return v::x::xs
    return x::(← insertByM before v xs)

def tableLib (invoke : Invoke) (a : Args) : M (List V) := do
  if a.full == "table.pack" then
    let id ← newTable
    for (x,i) in a.vs.zipIdx do writeKey id (vi (i+1 : Nat)) x
    writeKey id (vs "n") (vi a.vs.length)
    return [.tbl id]
  let id ← a.tab 1
  let len ← tableLen id
  match a.full with
  | "table.unpack" =>
    let i ← a.optInt 2 1
    let j ← a.optInt 3 len
    tableRange a id i j
  | "table.concat" =>
    let sep ← a.optStr 2 #[]
    let i ← a.optInt 3 1
    let j ← a.optInt 4 len
    let vals ← tableRange a id i j
    let out ← vals.zipIdx.foldlM (fun acc (v,k) => do
      let some s := v.asBytes | a.err ("invalid value (" ++ v.ty ++ ") at index " ++ toString (i+k) ++ " in table for 'concat'")
      pure ((if k == 0 then acc else acc ++ sep) ++ s)) #[]
    return [.str out]
  | "table.insert" =>
    if a.vs.length == 2 then writeKey id (vi (len+1 : Nat)) (a.arg 2); return []
    if a.vs.length != 3 then return ← a.err "wrong number of arguments to 'insert'"
    let pos ← a.int 2
    if pos < 1 || pos > (len+1 : Nat) then return ← a.bad 2 "position out of bounds"
    for i in List.range (len+1-pos.toNat) do
      writeKey id (vi (len+1-i : Nat)) (← getKey id (vi (len-i : Nat)))
    writeKey id (vi pos) (a.arg 3)
    return []
  | "table.remove" =>
    let pos ← a.optInt 2 len
    if pos != (len : Int) && (pos < 1 || pos > (len+1 : Nat)) then return ← a.bad 2 "position out of bounds"
    let z ← getKey id (vi pos)
    for i in List.range (len-pos.toNat) do
      writeKey id (vi (pos+i)) (← getKey id (vi (pos+i+1)))
    writeKey id (vi (max pos (len : Int))) .nil
    return [z]
  | "table.move" =>
    let i ← a.int 2
    let j ← a.int 3
    let toIdx ← a.int 4
    let tgt ← if (a.arg 5).isNil then pure id else a.tab 5
    let vals ← tableRange a id i j
    for (v,k) in vals.zipIdx do writeKey tgt (vi (toIdx+k)) v
    return [.tbl tgt]
  | "table.sort" =>
    let cmp := a.arg 2
    if !cmp.isNil && cmp.ty != "function" then return ← a.typeErr 2 "function"
    let vals ← tableRange a id 1 len
    let before := fun x y => if cmp.isNil then order a.site.l "lt" x y else do
      pure (((← invoke {l := a.site.l} cmp [x,y]).headD .nil).truth)
    let sorted ← vals.foldlM (fun acc v => insertByM before v acc) []
    for (v,i) in sorted.zipIdx do writeKey id (vi (i+1 : Nat)) v
    return []
  | _ => callFail a.site .nil

def floatOrInt (x : Float) : V := match Fblog.LuaNum.integer? (.f x) with
  | some i => vi i | none => .num (.f x)

def mathLib (a : Args) : M (List V) := do
  if a.full == "math.type" then
    let v ← a.anyVal 1
    match v with
    | .num (.i _) => return [vs "integer"]
    | .num (.f _) => return [vs "float"]
    | _ => return [.nil]
  if a.full == "math.tointeger" then
    let v ← a.anyVal 1
    return [((v.asNum.bind Fblog.LuaNum.integer?).map vi).getD .nil]
  if a.full == "math.min" || a.full == "math.max" then
    let h::t := a.vs | a.bad 1 "value expected"
    let v ← t.foldlM (fun best x => do
      let less ← if a.full == "math.min" then order a.site.l "lt" x best else order a.site.l "lt" best x
      pure (if less then x else best)) h
    return [v]
  if a.full == "math.ult" then return [.bool (bits (← a.int 1) < bits (← a.int 2))]
  let n ← a.num 1
  let x := n.toF
  match a.full with
  | "math.abs" => match n with
      | .i i => return [vi (Fblog.LuaNum.signed i.natAbs)]
      | .f y => return [.num (.f y.abs)]
  | "math.ceil" | "math.floor" =>
    if let .i _ := n then return [.num n]
    return [floatOrInt (if a.full == "math.ceil" then x.ceil else x.floor)]
  | "math.modf" =>
    if let .i _ := n then return [.num n,.num (.f 0.0)]
    let q := if x < 0 then x.ceil else x.floor
    return [floatOrInt q,.num (.f (if x == q then 0.0 else x-q))]
  | "math.fmod" =>
    let m ← a.num 2
    if let (.i i,.i j) := (n,m) then
      if j == 0 then return ← a.bad 2 "zero"
      let r := i.natAbs % j.natAbs
      return [vi (if i < 0 then -(r : Int) else (r : Int))]
    let y := m.toF
    let q := x/y
    return [.num (.f (x - (if q < 0 then q.ceil else q.floor)*y))]
  | "math.log" =>
    if (a.arg 2).isNil then return [.num (.f x.log)]
    return [.num (.f (x.log/(← a.num 2).toF.log))]
  | "math.atan" =>
    let y ← if (a.arg 2).isNil then pure 1.0 else do pure (← a.num 2).toF
    return [.num (.f (Float.atan2 x y))]
  | _ =>
    let y := match a.full with
      | "math.acos" => x.acos | "math.asin" => x.asin | "math.cos" => x.cos | "math.sin" => x.sin
      | "math.tan" => x.tan | "math.exp" => x.exp | "math.sqrt" => x.sqrt
      | "math.deg" => x*(180/3.141592653589793) | "math.rad" => x*(3.141592653589793/180)
      | _ => x
    return [.num (.f y)]

def orderedEntries (t : Tab) : Tab :=
  let rank := fun (v : V) => match v with
    | .num n => (Fblog.LuaNum.integer? n).bind fun i => if i > 0 then some i.toNat else none
    | _ => none
  t.reverse.mergeSort (fun x y => match rank x.1,rank y.1 with
    | some i,some j => i ≤ j | some _,none => true | none,some _ => false | none,none => true)

def iterNext (a : Args) : M (List V) := do
  let id ← a.tab 1
  let k := a.arg 2
  let t := orderedEntries (← getTab id)
  let rest ← if k.isNil then pure t else do
    let tail := t.dropWhile (fun p => !p.1.same k)
    if tail.isEmpty then a.err "invalid key to 'next'" else pure (tail.drop 1)
  if let (key,v)::_ := rest then return [key,v] else return [.nil]

def utfDecode (s : Bytes) (i : Nat) : Option (Nat × Nat) := do
  let b ← s[i]?
  let n := b.toNat
  let k := if n < 128 then 1 else if n ≥ 194 && n < 224 then 2 else if n < 240 && n ≥ 224 then 3
           else if n ≥ 240 && n ≤ 244 then 4 else 0
  if k == 0 || i+k > s.size then none else
  let part := s.extract i (i+k)
  let str ← String.fromUTF8? ⟨part⟩
  let c ← str.toList.head?
  return (c.toNat,k)

def utfLib (a : Args) : M (List V) := do
  if a.full == "utf8.char" then
    let cs ← (List.range a.vs.length).mapM fun i => do
      let n ← a.int (i+1)
      if n < 0 || n > 0x10ffff then return ← a.bad (i+1) "value out of range"
      pure (Char.ofNat n.toNat)
    return [vs (String.ofList cs)]
  let s ← a.str 1
  if a.full == "utf8.offset" then
    let n ← a.int 2
    let i ← a.optInt 3 (if n ≥ 0 then 1 else (s.size+1 : Nat))
    let start := relative s.size i
    if start < 1 || start > (s.size+1 : Nat) then return ← a.bad 3 "position out of bounds"
    let poses := (List.range (s.size+1)).filter fun j => j == s.size || (Fblog.LuaPat.atByte s j)/64 != 2
    if n == 0 then return [vi (((poses.takeWhile (· < start.toNat)).getLastD 0)+1 : Nat)]
    let j := start.toNat-1
    if !poses.contains j then return ← a.err "initial position is a continuation byte"
    let off : Int := poses.idxOf j
    let idx := off + (if n > 0 then n-1 else n)
    return [if idx < 0 then .nil else (poses[idx.toNat]?.map fun m => vi (m+1 : Nat)).getD .nil]
  let i ← a.optInt 2 1
  let j ← a.optInt 3 (if a.full == "utf8.len" then -1 else i)
  let lo := relative s.size i
  let hi := relative s.size j
  if lo < 1 || lo > (s.size+1 : Nat) then return ← a.bad 2 "initial position out of bounds"
  if hi > (s.size : Int) then return ← a.bad 3 "final position out of bounds"
  let rec scan : Nat → Nat → List V → M (List V)
    | fuel, p, acc => do
      if p ≥ hi.toNat then return if a.full == "utf8.len" then [vi acc.length] else acc.reverse
      match fuel with
      | 0 => return []
      | k+1 =>
        let some (u,len) := utfDecode s p | if a.full == "utf8.len" then pure [.nil,vi (p+1 : Nat)] else a.err "invalid UTF-8 code"
        scan k (p+len) (vi u::acc)
  scan (s.size+1) (lo.toNat-1) []

def baseLib (invoke : Invoke) (a : Args) : M (List V) := do
  match a.full with
  | "tonumber" =>
    if (a.arg 2).isNil then
      let v ← a.anyVal 1
      return [(v.asNum.map V.num).getD .nil]
    let .str b := a.arg 1 | a.typeErr 1 "string"
    let base ← a.int 2
    if base < 2 || base > 36 then return ← a.bad 2 "base out of range"
    return [((Fblog.LuaNum.parseIntBase (asString b) base.toNat).map vi).getD .nil]
  | "type" => return [vs (← a.anyVal 1).ty]
  | "tostring" => return [vs (showV (← a.anyVal 1))]
  | "print" =>
    modify fun st => {st with out := st.out ++ String.intercalate "\t" (a.vs.map showV) ++ "\n"}
    return []
  | "assert" =>
    let v ← a.anyVal 1
    if v.truth then return a.vs
    let msg := ((a.arg 2).asBytes.map asString).getD "assertion failed!"
    a.err msg
  | "error" => a.err (showV (a.arg 1))
  | "pcall" | "xpcall" =>
    let f ← a.anyVal 1
    let args := a.vs.drop (if a.full == "pcall" then 1 else 2)
    try
      let rs ← invoke {l := a.site.l} f args
      return .bool true :: rs
    catch e =>
      let msg := vs ((e.splitOn "\nstack traceback:").headD e)
      if a.full == "pcall" then return [.bool false,msg]
      let rs ← invoke {l := a.site.l} (a.arg 2) [msg]
      return [.bool false,rs.headD .nil]
  | "getmetatable" =>
    let v ← a.anyVal 1
    return [if v.ty == "string" then .tbl 5 else .nil]
  | "pairs" | "ipairs" =>
    let v ← a.anyVal 1
    if a.full == "pairs" then return [.cfun "next",v,.nil]
    return [.cfun "ipairsaux",v,vi 0]
  | "ipairsaux" =>
    let id ← a.tab 1
    let i := (← a.int 2)+1
    let v ← getKey id (vi i)
    return if v.isNil then [] else [vi i,v]
  | "next" => iterNext a
  | "rawequal" => return [.bool ((← a.anyVal 1).same (← a.anyVal 2))]
  | "rawget" => return [← getKey (← a.tab 1) (← a.anyVal 2)]
  | "rawset" =>
    let id ← a.tab 1
    let k ← a.anyVal 2
    let v ← a.anyVal 3
    checkKey a.site.l k
    writeKey id k v
    return [.tbl id]
  | "rawlen" =>
    match a.arg 1 with
    | .str s => return [vi s.size]
    | .tbl id => return [vi (← tableLen id)]
    | _ => a.bad 1 "table or string expected"
  | "select" =>
    if let .str s := a.arg 1 then
      if s[0]? == some 35 then return [vi (a.vs.length-1 : Nat)]
    let i ← a.int 1
    let idx := if i < 0 then (a.vs.length : Int)+i else i
    if idx < 1 then return ← a.bad 1 "index out of range"
    return a.vs.drop idx.toNat
  | _ => callFail a.site .nil

def builtin (invoke : Invoke) (site : Site) (full : String) (vals : List V) : M (List V) :=
  let a : Args := ⟨site,full,vals⟩
  if full.startsWith "string." then callString invoke a else if full.startsWith "math." then mathLib a
  else if full.startsWith "table." then tableLib invoke a else if full.startsWith "utf8." then utfLib a
  else baseLib invoke a

end Fblog.LuaLib

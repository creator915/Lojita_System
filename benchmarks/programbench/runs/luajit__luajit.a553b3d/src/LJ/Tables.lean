import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Errno
import LJ.Types
import LJ.Options
import LJ.Numeric
import LJ.Parse
import LJ.Foreign
import LJ.Strings
import LJ.Core
namespace LJ.Tables
open LJ.Types LJ.Core LojitaCtx.Posix

def kind (v : V) := if (fileIdx v).isSome then "userdata" else v.ty

def less (call : Call) (f x y : V) : M Bool := do
  if f != .nil then return (arg (← call f [x,y] "sort")).truth
  match x,y with
  | .num a,.num b => return a < b
  | .str a,.str b => return a < b
  | _,_ =>
    let m ← metaField x "__lt"
    if m != .nil && m == (← metaField y "__lt") then
      return (arg (← call m [x,y] "__lt")).truth
    if kind x == kind y then err s!"attempt to compare two {kind x} values" "sort"
    else err s!"attempt to compare {kind x} with {kind y}" "sort"

def lib (call : Call) (name : String) (args : Vs) : M Vs := do
  let n := (name.splitOn ".").getLast?.getD name
  let a := arg args
  let b := arg args 1
  let c := arg args 2
  let bad := fun (i : Nat) (why : String) =>
    s!"bad argument #{i+1} to '{n}' ({why})"
  let check := fun (i : Nat) (ty : String) => do
    let actual := (args[i]?.map kind).getD "no value"
    if actual != ty then
      err (bad i s!"{ty} expected, got {actual}") n
    else pure ()
  let index := fun (i : Nat) (d : Option Int) => do
    let v := arg args i
    if v == .nil && d.isSome then return d.getD 0
    if (number v).isNone then check i "number"
    return intOf v
  let need := fun (i : Nat) => do
    if args.length <= i then err (bad i "value expected") n
    else pure ()
  match name with
  | "table.new" =>
    let _ ← index 0 none
    let _ ← index 1 none
    return [← newTable]
  | "select" =>
    let l := args.length - 1
    if let .str s := a then
      if s.startsWith "#" then return [.nat l]
    let i ← index 0 none
    let j := if i < 0 then i + l + 1 else i
    if j < 1 then err (bad 0 "index out of range") n
    return args.drop j.toNat
  | "rawequal" => need 0; need 1; return [.bool (a == b)]
  | "getmetatable" =>
    need 0
    let p ← metaField a "__metatable"
    if p != .nil then return [p]
    return [← metaTable a]
  | _ => check 0 "table"
  let t := tableOf (← get) a
  let l := t.len
  match name with
  | "setmetatable" =>
    if b != .nil || args.length < 2 then check 1 "table"
    if (← metaField a "__metatable") != .nil then err "cannot change a protected metatable" n
    changeTab a fun u => {u with mt := b}
    return [a]
  | "rawget" => need 1; return [t.fetch b]
  | "rawset" => need 1; need 2; put a b c; return [a]
  | "pairs" => return [.builtin "next",a,.nil]
  | "ipairs" => return [.builtin "ipairs_aux",a,.nat 0]
  | "ipairs_aux" =>
    let k := V.int ((← index 1 none)+1)
    let v := t.fetch k
    if v == .nil then return []
    return [k,v]
  | "next" =>
    let mut ready := b == .nil
    for (k,v) in t.fields do
      if ready then return [k,v]
      ready := k == b
    if !ready then err "invalid key to 'next'" n
    return [.nil]
  | "table.clear" => changeTab a (fun u => {mt := u.mt}); return []
  | "table.getn" => return [.nat l]
  | "table.maxn" =>
    let mut m := 0.0
    for (k,_) in t.fields do
      if let .num x := k then
        if x > m then m := x
    return [.num m]
  | "table.foreach" | "table.foreachi" =>
    check 1 "function"
    let keys := if n == "foreach" then t.fields.map Prod.fst
      else (List.range l).map fun i => V.nat (i+1)
    for k in keys do
      let v ← raw a k
      if n == "foreach" && v == .nil then continue
      let r := arg (← call b [k,v] n)
      if r != .nil then return [r]
    return []
  | "table.concat" | "unpack" =>
    let cat := n == "concat"
    let i := if cat then 2 else 1
    if cat && b != .nil && b.ty != "number" then check 1 "string"
    let sep ← if b == .nil then pure "" else showV b
    let lo ← index i (some 1)
    let hi ← index (i+1) (some l)
    let count := (hi-lo+1).toNat
    if !cat && count > 8000 then err "too many results to unpack" n
    let mut out := ""
    let mut vs := #[]
    for j in [:count] do
      let k := lo+j
      let v := t.fetch (.int k)
      if cat then
        if v.ty != "number" && v.ty != "string" then
          err s!"invalid value ({kind v}) at index {k} in table for 'concat'" n
        if j != 0 then out := out ++ sep
        out := out ++ (← showV v)
      else vs := vs.push v
    if cat then return [.str out]
    return vs.toList
  | "table.move" =>
    let lo ← index 1 none
    let hi ← index 2 none
    let dst ← index 3 none
    let mut target := a
    if arg args 4 != .nil then
      check 4 "table"
      target := arg args 4
    -- Read from the original snapshot even for overlapping moves.
    for j in [:(hi-lo+1).toNat] do
      put target (.int (dst+j)) (t.fetch (.int (lo+j)))
    return [target]
  | "table.insert" =>
    need 1
    if args.length == 2 then put a (.nat (l+1)) b
    else
      let k ← index 1 none
      for j in [:(Int.ofNat l-k+1).toNat] do
        let p := Int.ofNat l-j
        put a (.int (p+1)) (t.fetch (.int p))
      put a (.int k) c
    return []
  | "table.remove" =>
    let k := (← index 1 (some l)).toNat
    if k == 0 || k > l then return []
    for j in [k:l] do
      put a (.nat j) (t.fetch (.nat (j+1)))
    put a (.nat l) .nil
    return [t.fetch (.nat k)]
  | "table.sort" =>
    if b != .nil then check 1 "function"
    for i in [1:l] do
      for j in [:i] do
        let p := V.nat (i-j)
        let q := V.nat (i-j+1)
        let x ← raw a p
        let y ← raw a q
        if !(← less call b y x) then break
        put a p y
        put a q x
    return []
  | _ => return []

end LJ.Tables

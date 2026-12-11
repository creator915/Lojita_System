import LojitaCtx.Posix.Types
import LJ.Types
import LJ.Numeric
import LJ.Strings
import LJ.Core
namespace LJ.Buffer
open LJ.Types LJ.Core LojitaCtx.Posix

def little (n size : Nat) : Bytes :=
  (List.range size).map fun i => (n >>> (8*i)).toUInt8

def code (n : Nat) : Bytes :=
  if n < 224 then [n.toUInt8]
  else if n < 8160 then [(224+(n-224)/256).toUInt8,(n-224).toUInt8]
  else 255 :: little n 4

def encode : Nat → List Nat → V → M Bytes
  | 0, _, _ => err "cannot serialize excessively nested table"
  | d+1, seen, v => do
    match v with
    | .nil => return [0]
    | .bool b => return [if b then 2 else 1]
    | .num x => return 7 :: little x.toBits.toNat 8
    | .str x => return code (32+x.length) ++ bytes x
    | .int64 n u => return (if u then 17 else 16) :: little (n % 18446744073709551616).toNat 8
    | .tbl i =>
      if seen.contains i then err "cannot serialize circular reference"
      if (← metaField v "__buffer").truth then err "cannot serialize userdata"
      let t := tableOf (← get) v
      let a := t.len
      let h := t.dict.reverse
      let mut out := #[]
      out := out.push (8 + (if a == 0 then 0 else 4) + (if h.isEmpty then 0 else 1) : UInt8)
      if a > 0 then out := out ++ (code (a+1)).toArray
      if !h.isEmpty then out := out ++ (code h.length).toArray
      for j in [:a] do
        out := out ++ (← encode d (i::seen) t.data[j]!).toArray
      for (k,x) in h do
        out := out ++ (← encode d (i::seen) k).toArray
        out := out ++ (← encode d (i::seen) x).toArray
      return out.toList
    | _ => err ("cannot serialize " ++ v.ty)

def readLE (xs : Bytes) (n : Nat) : M (Nat × Bytes) := do
  let mut rest := xs
  let mut val := 0
  for j in [:n] do
    let b::bs := rest | err "buffer underflow"
    val := val + (b.toNat <<< (8*j))
    rest := bs
  return (val,rest)

def readCode (xs : Bytes) : M (Nat × Bytes) := do
  let (n,r) ← readLE xs 1
  if n < 224 then return (n,r)
  if n == 255 then return ← readLE r 4
  let (b,t) ← readLE r 1
  return (224+(n-224)*256+b,t)

def decode : Nat → Bytes → M (V × Bytes)
  | 0, _ => err "excessive nesting"
  | d+1, xs => do
    let (tag,r) ← readCode xs
    if tag >= 32 then
      let s := r.take (tag-32)
      if s.length != tag-32 then err "buffer underflow"
      return (.str (strBytes s),r.drop s.length)
    if tag == 0 then return (.nil,r)
    if tag <= 2 then return (.bool (tag == 2),r)
    if tag == 7 || tag == 16 || tag == 17 then
      let (n,t) ← readLE r 8
      if tag == 7 then return (.num (Float.ofBits n.toUInt64),t)
      let i := Int.ofNat n
      return (.int64 (if tag == 16 && n >= 2^63 then i-2^64 else i) (tag == 17),t)
    if tag < 8 || tag > 13 then err "invalid serialized data"
    let (a,s) ← if tag >= 10 then readCode r else pure (0,r)
    let (h,t) ← if tag%2 == 1 then readCode s else pure (0,s)
    let obj ← newTable
    let mut rest := t
    for j in [(if tag >= 12 then 1 else 0):a] do
      let (v,u) ← decode d rest
      put obj (.nat j) v
      rest := u
    for _ in [:h] do
      let (k,u) ← decode d rest
      let (v,w) ← decode d u
      put obj k v
      rest := w
    return (obj,rest)

def create : M V := do
  let index ← newTable
  for k in ["put","putf","get","skip","reset","free","set","encode","decode","tostring","ref","reserve","commit"] do
    storeField index k (.builtin ("buffer." ++ k))
  let mt ← newTable
  storeField mt "__buffer" (.bool true)
  storeField mt "__index" index
  for k in ["__len","__tostring"] do storeField mt k (.builtin ("buffer." ++ k))
  newTable {mt, data := #[.str ""]}

def contents (b : V) : M String := do
  if !(← metaField b "__buffer").truth then err "buffer expected"
  let .str s ← raw b (.nat 1) | err "invalid buffer"
  return s

def count (x : V) : M Nat := do
  if (number x).isNone || intOf x < 0 then err "invalid size"
  return natOf x

def lib (name : String) (args : Vs) : M Vs := do
  let b := arg args
  let vs := args.drop 1
  let x := arg vs
  if name == "string.buffer.new" then
    if b != .nil && b.ty != "table" then
      let _ ← count b
    return [← create]
  if name == "string.buffer.encode" then
    return [.str (strBytes (← encode 100 [] b))]
  if name == "string.buffer.decode" then
    let .str s := b | err "string expected"
    let (v,r) ← decode 100 (bytes s)
    if !r.isEmpty then err "trailing data"
    return [v]
  let s ← contents b
  let save := fun z => put b (.nat 1) (.str z)
  match name with
  | "buffer.__len" => return [.nat s.length]
  | "buffer.__tostring" | "buffer.tostring" => return [.str s]
  | "buffer.reset" | "buffer.free" => save ""
  | "buffer.put" =>
    let mut z := s
    for v in vs do
      match v with
      | .str _ | .num _ => z := z ++ (← showV v)
      | .tbl _ => z := z ++ (← contents v)
      | _ => err "string expected"
    save z
  | "buffer.putf" =>
    match LJ.Strings.lib LJ.Numeric.showNum LJ.Numeric.formatNum "string.format" vs with
    | .ok (.str z :: _) => save (s ++ z)
    | .error e => err e
    | _ => err "invalid format"
  | "buffer.set" =>
    let .str z := x | err "string expected"
    save z
  | "buffer.skip" => save (s.drop (← count x)).toString
  | "buffer.get" =>
    let mut rest := s
    let mut out := []
    for v in (if vs.isEmpty then [V.nil] else vs) do
      let n ← if v == .nil then pure rest.length else count v
      out := V.str (rest.take n).toString :: out
      rest := (rest.drop n).toString
    save rest
    return out.reverse
  | "buffer.encode" => save (s ++ strBytes (← encode 100 [] x))
  | "buffer.decode" =>
    let (v,r) ← decode 100 (bytes s)
    save (strBytes r)
    return [v]
  | _ => err ("unsupported buffer operation: " ++ name)
  return [b]

end LJ.Buffer

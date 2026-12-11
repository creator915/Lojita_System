import Q.Core
import Q.Value
namespace Q.Typed
open Q.Core Q.Value

def types : List String :=
  ["Int8Array","Uint8Array","Uint8ClampedArray","Int16Array","Uint16Array",
   "Int32Array","Uint32Array","Float16Array","Float32Array","Float64Array","BigInt64Array","BigUint64Array"]

private def width (k : String) : Nat :=
  if k.endsWith "64Array" then 8 else if k.endsWith "32Array" then 4
  else if k.endsWith "16Array" then 2 else 1

private def bufferKind (k : String) := k == "ArrayBuffer" || k == "SharedArrayBuffer"

-- Buffers own bytes; views store only a buffer reference and [offset, count].
private def countV : Val → Nat
  | .num f => f.toUInt64.toNat
  | _ => 0
private def off (o : Obj) := countV (arg o.extra)
private def len (o : Obj) := countV (arg o.extra 1)
private def view (k : String) (b : Val) (pos n : Nat) :=
  alloc {kind := k, data := b, extra := [natV pos, natV n]}
private def buffer (n : Nat) (k := "ArrayBuffer") : M Val := do
  if let some limit := (← get).opts.memory then
    if limit > 0 && n + 96000 > limit then failJS "InternalError" "out of memory"
  if n > 16777216 then rangeErr "invalid array buffer length"
  else alloc {kind := k, elems := Array.replicate n (natV 0)}

private def number (v : Val) : M Float := do
  match v with
  | .num f => return f
  | .big _ | .sym _ => typeErr "cannot convert to number"
  | .undef => return 0 / 0
  | _ => num v

private def idx (v : Val) : M Nat := do
  let f ← number v
  if f.isNaN then return 0
  if f <= -1 || f >= 9007199254740992 then rangeErr "invalid index"
  else return f.toUInt64.toNat

private def integerBits (f : Float) : Int :=
  let b := f.toBits.toNat
  let e := b / 2^52 % 2048
  let m := b % 2^52 + 2^52
  let n := if e < 1023 || e >= 1107 then 0 else m * 2^(e - 1075) / 2^(1075 - e)
  if f < 0 then -Int.ofNat n else Int.ofNat n

private def clampByte (x : Float) : Nat :=
  if x.isNaN || x <= 0 then 0 else if x >= 255 then 255 else
  let i := x.toUInt64.toNat
  let d := x - Float.ofNat i
  if d > 0.5 || (d == 0.5 && i % 2 == 1) then i+1 else i

private def bigValue : Val → M Int
  | .big i => pure i
  | .bool b => pure (if b then 1 else 0)
  | .str s =>
    let t := s.trimAscii.toString
    if t == "" then pure 0 else
    match t.toInt? with
    | some i => pure i
    | none => failJS "SyntaxError" "invalid bigint"
  | _ => typeErr "cannot convert to bigint"

-- Round binary64 once to the nearest even IEEE binary16 value.
def halfBits (x : Float) : Nat :=
  let b := x.toBits.toNat
  let sign := (b / 2^63) * 32768
  let e := b / 2^52 % 2048
  let m := b % 2^52
  if e == 2047 && m != 0 then sign+32256
  else if e >= 1039 then sign+31744
  else if e < 998 then sign
  else
    let bits := 42 + (1009 - e)
    let mant := 2^52 + m
    let h := mant / 2^bits
    let tail := mant % 2^bits
    let rounded := if tail*2 > 2^bits || (tail*2 == 2^bits && h%2 == 1) then h+1 else h
    sign + (e-1009)*1024 + rounded

def fromHalf (n : Nat) : Float :=
  let e := n / 1024 % 32
  let m := n % 1024
  let x := if e == 0 then Float.ofNat m / 16777216
    else Float.ofBits (((if e == 31 then 2047 else e+1008)*2^52 + m*2^42 : Nat).toUInt64)
  if n >= 32768 then -x else x

private def encode (k : String) (x : Val) : M Nat := do
  if k.startsWith "Big" then return ((← bigValue x) % (2^64)).toNat
  let f ← number x
  match k with
  | "Float16Array" => return halfBits f
  | "Float32Array" => return f.toFloat32.toBits.toNat
  | "Float64Array" => return f.toBits.toNat
  | "Uint8ClampedArray" => return clampByte f
  | _ => return (integerBits f % (2^32)).toNat

private def decode (k : String) (n : Nat) : Val :=
  let m := 256 ^ width k
  let i := if n * 2 >= m then Int.ofNat n - Int.ofNat m else Int.ofNat n
  match k with
  | "Float16Array" => .num (fromHalf n)
  | "Float32Array" => .num (Float32.ofBits n.toUInt32).toFloat
  | "Float64Array" => .num (Float.ofBits n.toUInt64)
  | "BigInt64Array" => .big i
  | "BigUint64Array" => .big (Int.ofNat n)
  | _ => if k.startsWith "Int" then intV i else natV n

private def rawRead (a : Array Val) (p w : Nat) (le : Bool) : Nat := Id.run do
  let mut n := 0
  for i in [:w] do
    let j := if le then w-1-i else i
    n := n*256 + countV (a[p+j]?.getD .undef)
  return n

private def rawWrite (a : Array Val) (p w : Nat) (le : Bool) (n : Nat) : Array Val := Id.run do
  let mut out := a
  let mut x := n
  for i in [:w] do
    let j := if le then i else w-1-i
    out := out.setIfInBounds (p+j) (natV (x%256))
    x := x/256
  return out

private def writeBits (b : Val) (p w : Nat) (le : Bool) (n : Nat) : M Unit :=
  changeObj b fun o => {o with elems := rawWrite o.elems p w le n}

private def elem (o : Obj) (a : Array Val) (i : Nat) : Val :=
  let w := width o.kind
  if i >= len o then .undef else decode o.kind (rawRead a (off o + i*w) w true)

def vals (v : Val) : M (List Val) := do
  let o ← obj v
  let a := (← obj o.data).elems
  return (List.range (len o)).map (elem o a)

private def storeAt (o : Obj) (i : Nat) (x : Val) : M Unit := do
  let n ← encode o.kind x
  let w := width o.kind
  if i < len o then writeBits o.data (off o + i*w) w true n

private def source (v : Val) : M (List Val) := do
  let o ← obj v
  if types.contains o.kind then return ← vals v
  if ["Array","Set","Map","Arguments"].contains o.kind || !v.isRef then return ← items v
  let n ← nat (property o "length")
  if n > 16777216 then rangeErr "invalid length"
  else return (List.range n).map (fun i => property o (toString i))

private def copyBytes (b : Val) (p : Nat) (a : Array Val) (start count : Nat) :=
  changeObj b fun ob => {ob with elems := Id.run do
    let mut out := ob.elems
    for i in [:count] do
      out := out.setIfInBounds (p+i) (a[start+i]?.getD .undef)
    return out}

private def assign (o : Obj) (i : Nat) (v : Val) : M Unit := do
  if v.nil then return ← typeErr "cannot convert to object"
  let s ← obj v
  if types.contains s.kind then
    if i + len s > len o then return ← rangeErr "invalid length"
    if o.kind.startsWith "Big" != s.kind.startsWith "Big" then
      return ← typeErr "incompatible array types"
    if o.kind == s.kind then
      let w := width o.kind
      return ← copyBytes o.data (off o + i*w) (← obj s.data).elems (off s) (len s*w)
  let xs ← source v
  if i + xs.length > len o then return ← rangeErr "invalid length"
  for x in xs, j in [i:i+xs.length] do storeAt o j x

def make (name : String) (args : List Val) : M Val := do
  let v := arg args
  if bufferKind name then return ← buffer (← idx v) name
  let w := width name
  let s ← obj v
  if bufferKind s.kind then
    let p ← idx (arg args 1)
    let m := s.elems.size
    if p > m || p%w != 0 then return ← rangeErr "invalid byte offset"
    let size := arg args 2
    if size.isU && (m-p)%w != 0 then return ← rangeErr "invalid byte length"
    let n ← if size.isU then pure ((m-p)/w) else idx size
    if p+n*w > m then return ← rangeErr "invalid length"
    return ← view name v p n
  if name == "DataView" then return ← typeErr "ArrayBuffer expected"
  if !types.contains name then return ← typeErr "unknown typed array"
  if !v.isRef then
    let n ← idx v
    return ← view name (← buffer (n*w)) 0 n
  if types.contains s.kind then
    let out ← view name (← buffer (len s*w)) 0 (len s)
    assign (← obj out) 0 v
    return out
  let xs ← source v
  let out ← view name (← buffer (xs.length*w)) 0 xs.length
  let o ← obj out
  for x in xs, i in [:xs.length] do storeAt o i x
  return out

private def dvKind (name : String) :=
  ((name.drop 3).toString ++ "Array")
private def dvMethod (name : String) :=
  (name.startsWith "get" || name.startsWith "set") &&
    types.contains (dvKind name) && dvKind name != "Uint8ClampedArray"

private def ownMethods := ["set","subarray","slice","fill","reverse","copyWithin","sort"]
private def arrayMethods :=
  ["at","entries","every","filter","find","findIndex","findLast","findLastIndex","forEach",
   "includes","indexOf","join","keys","lastIndexOf","map","reduce","reduceRight","some",
   "toLocaleString","toReversed","toSorted","toString","values","with"]

private def indexKey (key : String) : Option Nat :=
  if key.length > 1 && key.startsWith "0" then none else key.toNat?

def getProp (v : Val) (key : String) : M Val := do
  let o ← obj v
  let k := o.kind
  if types.contains k then
    if let some i := indexKey key then return elem o (← obj o.data).elems i
    if key == "length" then return natV (len o)
    if key == "BYTES_PER_ELEMENT" then return natV (width k)
  if o.props.any (·.1 == key) then return property o key
  if key == "constructor" then return .native k
  if bufferKind k then
    if key == "byteLength" then return natV o.elems.size
    if key == "slice" then return .native "Typed.slice"
  else
    if key == "byteLength" then return natV (len o * width k)
    if key == "byteOffset" then return natV (off o)
    if key == "buffer" then return o.data
    if k == "DataView" then
      if dvMethod key then return .native ("Typed." ++ key)
    else
      if ownMethods.contains key then return .native ("Typed." ++ key)
      if arrayMethods.contains key then return .native ("Array." ++ key)
      if key == "Symbol.iterator" || key == "@@iterator" then return .native "Array.values"
  return .undef

def setProp (v : Val) (key : String) (x : Val) : M Unit := do
  let o ← obj v
  if types.contains o.kind then
    if let some i := indexKey key then return ← storeAt o i x
    if key == "-0" || ["NaN","Infinity","-Infinity"].contains key ||
        (key.startsWith "-" && (indexKey (key.drop 1).toString).isSome) ||
        (key.contains "." && showNum (parseNum key) == key) then
      let _ ← encode o.kind x
      return ()
    if key == "length" || key == "BYTES_PER_ELEMENT" then return ()
  if key == "byteLength" then return ()
  if !bufferKind o.kind && (key == "buffer" || key == "byteOffset") then return ()
  put v key x

private def relative (x : Val) (n fallback : Nat) : M Nat := do
  if x.isU then return fallback
  let f ← number x
  if f.isNaN then return 0
  if f <= -1 then return n - (-f).toUInt64.toNat
  return min n f.toUInt64.toNat

private def access (o : Obj) (name : String) (args : List Val) : M Val := do
  if o.kind != "DataView" || !dvMethod name then return ← typeErr "DataView expected"
  let k := dvKind name
  let w := width k
  let p ← idx (arg args)
  let setter := name.startsWith "set"
  let n ← if setter then encode k (arg args 1) else pure 0
  let flag := arg args (if setter then 2 else 1)
  let le := !flag.isU && truth flag
  if p+w > len o then return ← rangeErr "out of bound"
  if setter then
    writeBits o.data (off o + p) w le n
    return .undef
  return decode k (rawRead (← obj o.data).elems (off o + p) w le)

private def ordered : Val → Val → Bool
  | .big i, .big j => i <= j
  | .num f, .num g =>
    if g.isNaN then true
    else if f == 0 && g == 0 then f.toBits >= g.toBits
    else f <= g
  | _, _ => true

private def sorted (call : Call) (fn : Val) (xs : List Val) : M (List Val) := do
  if fn.isU then return xs.mergeSort ordered
  if !(← callable fn) then return ← typeErr "not a function"
  let mut a := xs.toArray
  for i in [:a.size] do
    let x := a[i]?.getD .undef
    let mut pos := i
    for j in [:i] do
      let y := a[i-j-1]?.getD .undef
      let d ← number (← call fn .undef [y,x] false)
      if !(d > 0) then break
      a := a.setIfInBounds pos y
      pos := pos-1
    a := a.setIfInBounds pos x
  return a.toList

def method (call : Call) (name : String) (recv : Val) (args : List Val) : M Val := do
  let o ← obj recv
  let k := o.kind
  if dvMethod name then return ← access o name args
  let x := arg args
  let y := arg args 1
  let z := arg args 2
  if bufferKind k && name == "slice" then
    let n := o.elems.size
    let i ← relative x n 0
    let j ← relative y n n
    return ← alloc {kind := k, elems := o.elems.extract i j}
  if !types.contains k then return ← typeErr "typed array expected"
  let n := len o
  let w := width k
  let p := off o
  let b := o.data
  match name with
  | "set" =>
    assign o (← idx y) x
    return .undef
  | "subarray" | "slice" =>
    let i ← relative x n 0
    let j ← relative y n n
    if name == "subarray" then return ← view k b (p+i*w) (j-i)
    let a := (← obj b).elems
    let fresh ← alloc {kind := "ArrayBuffer", elems := a.extract (p+i*w) (p+j*w)}
    view k fresh 0 (j-i)
  | "fill" =>
    let value ← encode k x
    let i ← relative y n 0
    let j ← relative z n n
    changeObj b fun ob => {ob with elems := Id.run do
      let mut a := ob.elems
      for t in [i:j] do a := rawWrite a (p+t*w) w true value
      return a}
    return recv
  | "copyWithin" =>
    let dest ← relative x n 0
    let i ← relative y n 0
    let j ← relative z n n
    copyBytes b (p+dest*w) (← obj b).elems (p+i*w) (min (j-i) (n-dest)*w)
    return recv
  | "reverse" =>
    changeObj b fun ob => {ob with elems := Id.run do
      let mut a := ob.elems
      for t in [:n/2] do
        let i := p+t*w
        let j := p+(n-1-t)*w
        let first := rawRead a i w true
        a := rawWrite a i w true (rawRead a j w true)
        a := rawWrite a j w true first
      return a}
    return recv
  | "sort" =>
    let xs ← sorted call x (← vals recv)
    for v in xs, i in [:n] do storeAt o i v
    return recv
  | _ => typeErr "unknown typed array method"

end Q.Typed

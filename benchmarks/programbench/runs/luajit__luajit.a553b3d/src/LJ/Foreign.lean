import LJ.Types
namespace LJ.Foreign
open LJ.Types

abbrev Field := String × String × Nat

structure Ty where
  name : String
  size : Nat
  align : Nat
  fields : List Field := []
  elem : String := ""
  count : Option Nat := none
  deriving Inhabited

structure Obj where
  ty : Ty
  addr : Nat := 0
  ctor : Bool := false
  deriving Inhabited

-- Offsets in a little endian virtual address space. Views share the same storage.
structure Heap where
  mem : Array UInt8 := Array.replicate 16 0
  objs : Array Obj := #[]
  defs : List (String × Ty) := []
  constants : List (String × Int) := []
  symbols : List String := []
  errno : V := .nat 0

def lookup (v : V) (h : Heap) : Option Obj :=
  match v with
  | .cdata n => h.objs[n]?
  | _ => none

def put (o : Obj) (h : Heap) : V × Heap :=
  (.cdata h.objs.size, { h with objs := h.objs.push o })

def toks (s : String) : List String :=
  let s := (["{","}","[","]","*",";",",","=","(",")",":"] : List String).foldl
    (fun a p => a.replace p (" " ++ p ++ " ")) s
  ((s.split Char.isWhitespace).toList.map (·.toString)).filter fun w => !["","const","volatile","restrict","__restrict"].contains w

def join := String.intercalate " "

def roundUp (n a : Nat) := (n+a-1)/a*a

def primitive (s : String) : Ty :=
  let n := match s with
    | "signed" | "signed int" | "int32_t" => "int"
    | "unsigned" | "uint32_t" => "unsigned int"
    | "signed char" | "int8_t" => "char"
    | "uint8_t" => "unsigned char"
    | "short int" | "int16_t" | "signed short" => "short"
    | "unsigned short int" | "uint16_t" => "unsigned short"
    | "long" | "long int" | "long long" | "long long int" | "intptr_t" | "ssize_t"
    | "ptrdiff_t" | "time_t" => "int64_t"
    | "unsigned long" | "unsigned long int" | "unsigned long long" | "unsigned long long int"
    | "size_t" | "uintptr_t" => "uint64_t"
    | "_Bool" => "bool"
    | "double complex" | "complex double" => "complex"
    | "float complex" => "complex float"
    | _ => s
  let z := match n with
    | "char" | "unsigned char" | "bool" => 1
    | "short" | "unsigned short" => 2
    | "int" | "unsigned int" | "float" => 4
    | "double" | "int64_t" | "uint64_t" | "complex float" => 8
    | "complex" | "long double" => 16
    | _ => if n.startsWith "enum " then 4 else 0
  {name := n, size := z, align := if n.startsWith "complex" then z/2 else max z 1}

def pointer (e : String) : Ty :=
  { name := e ++ " *", size := 8, align := 8, elem := e }

def arrayOf (e : Ty) (n : Nat) : Ty :=
  let base := (e.name.splitOn "[").headD e.name
  let dims := (e.name.drop base.length).toString
  { name := base ++ "[" ++ toString n ++ "]" ++ dims, size := n*e.size, align := e.align,
    elem := e.name, count := some n }

def resolve (h : Heap) (s : String) : Ty := Id.run do
  let ts := toks s
  let base := ts.takeWhile fun x => x != "*" && x != "[" && x != "("
  let b := join base
  let mut t := (h.defs.lookup b).getD (primitive b)
  let mut lens := []
  for w in ts.drop base.length do
    if w == "*" then t := pointer t.name
    else if w != "[" && w != "]" then lens := (w.toNat?.getD 0) :: lens
  for n in lens do t := arrayOf t n
  return t

def declarator (ds : List String) : String × String × List String :=
  let pre := ds.takeWhile (· != "[")
  let spec := pre.dropLast
  (pre.getLast?.getD "", join (spec ++ ds.drop pre.length), spec.filter (· != "*"))

def recordTy (h : Heap) (name : String) (ts : List String) : Ty := Id.run do
  let union := name.startsWith "union"
  let mut fs := []
  let mut a := 1
  let mut z := 0
  for ds in ts.splitOn ";" do
    let mut base := []
    for part in ds.splitOn "," do
      if part.isEmpty then continue
      let (k,s,b) := declarator (base ++ part)
      base := b
      let t := resolve h s
      let off := if union then 0 else roundUp z t.align
      a := max a t.align
      z := max z (off+t.size)
      fs := (k,t.name,off) :: fs
  return { name, size := roundUp z a, align := a, fields := fs.reverse }

def stripComments (s : String) : String :=
  let ls := (s.splitOn "\n").map fun l => ((l.splitOn "//").headD "")
  match (join ls).splitOn "/*" with
  | [] => ""
  | x :: xs => join (x :: xs.map fun p => (p.splitOn "*/").getLast?.getD "")

def declare (h : Heap) (ds : List String) : Heap := Id.run do
  let td := ds.head? == some "typedef"
  let ds := ds.drop (if td then 1 else 0)
  if ds.contains "{" then
    let hd := ds.takeWhile (· != "{")
    let body := (ds.drop (hd.length+1)).takeWhile (· != "}")
    let rest := ds.drop (hd.length+body.length+2)
    let name := if hd.length == 1 then join hd ++ " " ++ toString h.defs.length else join hd
    let mut g := h
    if hd.head? == some "enum" then
      let mut i := (0 : Int)
      for p in body.splitOn "," do
        if let k :: xs := p then
          if let some v := xs[1]? then i := v.toInt?.getD i
          g := {g with constants := (k,i) :: g.constants}
          i := i+1
    let t := if hd.head? == some "enum" then primitive name else recordTy h name body
    g := {g with defs := (name,t) :: g.defs}
    if td then
      for p in rest.splitOn "," do
        if let some k := p.getLast? then
          g := {g with defs := (k,resolve g (join (name :: p.dropLast))) :: g.defs}
    return g
  if !td && ds.contains "(" then
    let some k := (ds.takeWhile (· != "(")).getLast? | return h
    return {h with symbols := k::h.symbols}
  if td then
    let (k,s,_) := declarator ds
    return {h with defs := (k,resolve h s) :: h.defs}
  return h

def cdef (h : Heap) (s : String) : Heap := Id.run do
  let mut g := h
  let mut acc := []
  let mut depth := 0
  for w in toks (stripComments s) ++ [";"] do
    if w == "{" then depth := depth+1
    if w == "}" then depth := depth-1
    if w == ";" && depth == 0 then
      g := declare g acc.reverse
      acc := []
    else acc := w :: acc
  return g

def truncInt (x : Float) : Int :=
  if x < 0 then -Int.ofNat (-x).toUInt64.toNat else Int.ofNat x.toUInt64.toNat

def readNat (h : Heap) (p n : Nat) : Nat :=
  (List.range n).foldr (fun i acc => acc*256 + (h.mem[p+i]?.getD 0).toNat) 0

def readNum (t : Ty) (p : Nat) (h : Heap) : V := Id.run do
  let n := readNat h p t.size
  match t.name with
  | "double" => return .num (Float.ofBits n.toUInt64)
  | "float" => return .num (Float32.ofBits n.toUInt32).toFloat
  | "bool" => return .bool (n != 0)
  | _ =>
    let m := 256^t.size
    let u := t.name.startsWith "u" || t.elem != ""
    let i : Int := if !u && n*2 >= m then (n : Int) - m else n
    return if t.size == 8 then .int64 i u else .int i

def aggregate (t : Ty) : Bool :=
  t.count.isSome || !t.fields.isEmpty

def isPtr (t : Ty) := t.elem != "" && t.count.isNone

def scalar (v : V) (h : Heap) : V :=
  match lookup v h with
  | some o => if o.ctor then .nil else if aggregate o.ty then .nat o.addr else readNum o.ty o.addr h
  | none => v

def number (v : V) (h : Heap) : Option Float := do
  if let some o := lookup v h then
    if aggregate o.ty || isPtr o.ty || o.ctor then none
  match scalar v h with
  | .num x => some x
  | .int64 x _ => some (Float.ofInt x)
  | .bool b => some (if b then 1 else 0)
  | _ => none

def integer (h : Heap) (v : V) : Int :=
  match scalar v h with
  | .num x => truncInt x
  | .int64 x _ => x
  | .bool true => 1
  | .str s => s.toInt?.getD 0
  | _ => 0

def location (h : Heap) (v : V) : Nat :=
  match lookup v h with
  | some o => if isPtr o.ty then readNat h o.addr 8 else o.addr
  | none => (integer h v).toNat

def writeScalar (h : Heap) (t : Ty) (p : Nat) (v : V) : Heap := Id.run do
  let x := (number v h).getD 0
  let mut n := match t.name with
    | "double" => x.toBits.toNat
    | "float" => x.toFloat32.toBits.toNat
    | "bool" => if x == 0 then 0 else 1
    | _ => ((integer h v) % ((256 : Int)^t.size)).toNat
  let mut mem := h.mem
  for i in [:t.size] do
    mem := mem.setIfInBounds (p+i) n.toUInt8
    n := n/256
  return {h with mem}

def alloc (h : Heap) (size : Nat) : Except String (Nat × Heap) := do
  let n := roundUp (max size 1) 8
  if h.mem.size + n > 33554432 then throw "not enough memory"
  return (h.mem.size,{h with mem := h.mem ++ Array.replicate n 0})

def readBytes (h : Heap) (v : V) (n : Option Nat := none) : List UInt8 := Id.run do
  if let .str s := v then
    let bs := bytes s
    return match n with
      | some k => (bs ++ [0]).take k
      | none => bs.takeWhile (· != 0)
  let p := location h v
  let mut bs := []
  for i in [p:min h.mem.size (p + n.getD h.mem.size)] do
    let b := h.mem[i]?.getD 0
    if n.isNone && b == 0 then break
    bs := b :: bs
  return bs.reverse

def writeBytes (h : Heap) (p : Nat) (bs : List UInt8) : Heap := Id.run do
  let mut mem := h.mem
  for b in bs, i in [p:h.mem.size] do mem := mem.setIfInBounds i b
  return {h with mem}

abbrev Table := V → List (V × V)

def init (table : Table) : Nat → Heap → Ty → Nat → Vs → Except String Heap
  | 0, _, _, _, _ => .error "initializer too deep"
  | d+1, h, t, p, args => do
    if args.isEmpty then return h
    let v := arg args
    if let some o := lookup v h then
      if aggregate t && o.ty.name == t.name then
        return writeBytes h p (readBytes h v (some t.size))
    if let .str s := v then
      if t.elem == "char" || t.elem == "unsigned char" || t.elem == "void" then
        let bs := bytes s ++ [0]
        if isPtr t then
          let (a,g) ← alloc h bs.length
          return writeScalar (writeBytes g a bs) t p (.nat a)
        return writeBytes h p (bs.take t.size)
    let kv := match v with
      | .tbl _ => table v
      | _ => args.zipIdx.map fun (x,i) => (V.nat (i+1), x)
    let mut g := h
    if let some n := t.count then
      let el := resolve h t.elem
      let one := kv.length == 1 && (kv.lookup (.nat 1)).isSome
      for i in [:min n (h.mem.size / max el.size 1)] do
        if let some x := kv.lookup (.nat (if one then 1 else i+1)) then
          g ← init table d g el (p+i*el.size) [x]
    else if !t.fields.isEmpty then
      for (k,s,off) in t.fields, i in [:t.fields.length] do
        if let some x := (kv.lookup (.str k)).orElse (fun _ => kv.lookup (.nat (i+1))) then
          g ← init table d g (resolve h s) (p+off) [x]
    else
      if t.size == 0 then throw "size of C type is unknown or too large"
      g := writeScalar h t p ((kv.lookup (.nat 1)).getD v)
    return g

def typeOf (h : Heap) (v : V) : Except String (Ty × Heap) := do
  if let some o := lookup v h then return (o.ty,h)
  if let .complex .. := v then return (primitive "complex",h)
  if let .int64 _ u := v then return (primitive (if u then "uint64_t" else "int64_t"),h)
  if let .str s := v then
    let mut g := h
    let mut name := s
    if s.contains "{" then
      let parts := s.splitOn "}"
      let body := String.intercalate "}" parts.dropLast
      let aliasName := "InlineTy" ++ toString h.defs.length
      g := cdef h ("typedef " ++ body ++ "} " ++ aliasName ++ ";")
      name := aliasName ++ (parts.getLast?.getD "")
    let t := resolve g name
    if t.size == 0 && t.name != "void" && t.count.isNone && !t.name.startsWith "struct " then
      throw ("declaration specifier expected near '" ++ s ++ "'")
    return (t,g)
  throw "C type expected"

def create (table : Table) (h : Heap) (t : Ty) (args : Vs) (cast : Bool) :
    Except String (V × Heap) := do
  if t.size == 0 && t.count.isNone then throw "size of C type is unknown or too large"
  if t.name.startsWith "complex" then
    return (.complex ((number (arg args) h).getD 0) ((number (arg args 1) h).getD 0),h)
  let (p,g) ← alloc h t.size
  let g ← init table 32 g t p args
  if ["int64_t","uint64_t"].contains t.name || (cast && t.name == "bool") then
    return (readNum t p g,g)
  return put {ty := t, addr := p} g

def subobject (h : Heap) (o : Obj) (key : V) : Except String (Ty × Nat) := do
  let t := o.ty
  let addr := if isPtr t then readNat h o.addr 8 else o.addr
  if let .str k := key then
    let recTy := if isPtr t then resolve h t.elem else t
    if let some (s,off) := recTy.fields.lookup k then return (resolve h s,addr+off)
    throw ("'" ++ t.name ++ "' has no member named '" ++ k ++ "'")
  if t.elem == "" then throw ("cannot index '" ++ t.name ++ "'")
  let e := resolve h t.elem
  return (e,((addr : Int) + integer h key * e.size).toNat)

def display (showNum : Float → String) (v : V) (h : Heap) : String :=
  match lookup v h with
  | some o =>
    if o.ctor then "ctype<" ++ (o.ty.name.replace "[" " [").replace "] [" "][" ++ ">"
    else if o.ty.name == "C" then "userdata: ffi.C"
    else
      let p := location h v
      let hex := String.ofList ((List.range 8).reverse.map fun i =>
        let n := p / 16^i % 16
        Char.ofNat (if n < 10 then n+48 else n+87))
      "cdata<" ++ o.ty.name ++ ">: " ++ (if p == 0 then "NULL" else "0x" ++ hex)
  | _ => showNum ((number v h).getD 0)

def names : List String :=
  ["ffi.cdef","ffi.load","ffi.new","ffi.typeof","ffi.cast","ffi.metatype","ffi.gc",
   "ffi.sizeof","ffi.alignof","ffi.offsetof","ffi.istype","ffi.errno","ffi.string",
   "ffi.copy","ffi.fill","ffi.abi"]

abbrev Reply := Except String (Vs × Heap)

def answer (v : V) (h : Heap) : Reply := .ok ([v],h)

def pack (r : V × Heap) : Reply := answer r.1 r.2

def ctor (h : Heap) (t : Ty) : Reply := do
  if let some i := h.objs.findIdx? (fun o => o.ctor && o.ty.name == t.name) then
    answer (.cdata i) h
  else pack (put {ty := t, ctor := true} h)

def instantiate (h : Heap) (t : Ty) (args : Vs) : Ty × Vs :=
  if t.count == some 0 && !args.isEmpty then
    (arrayOf (resolve h t.elem) (integer h (arg args)).toNat, args.drop 1)
  else (t,args)

def access (table : Table) (name : String) (args : Vs) (h : Heap) : Reply := do
  let v := arg args
  let k := arg args 1
  let some o := lookup v h | throw "attempt to index a cdata value"
  if name == "call" then
    if !o.ctor then throw "attempt to call a cdata value"
    let (t,xs) := instantiate h o.ty (args.drop 1)
    pack (← create table h t xs false)
  else if name == "len" then
    throw ("attempt to get length of '" ++ o.ty.name.replace "[" " [" ++ "'")
  else if o.ty.name == "C" then
    let .str s := k | throw "symbol name expected"
    if let some i := h.constants.lookup s then answer (.int i) h
    else if h.symbols.contains s then answer (.builtin ("ffi.C." ++ s)) h
    else throw ("missing declaration for symbol '" ++ s ++ "'")
  else
    let (t,p) ← subobject h o k
    if p < 16 || p+t.size > h.mem.size || t.size == 0 then throw "invalid memory access"
    if name == "set" then
      return ([], ← init table 32 h t p [arg args 2])
    else if aggregate t || isPtr t then pack (put {ty := t,addr := p} h)
    else answer (readNum t p h) h

def fill (h : Heap) (p n : Nat) (b : UInt8) : Heap := Id.run do
  let mut mem := h.mem
  for i in [p:min (p+n) mem.size] do mem := mem.setIfInBounds i b
  return {h with mem}

def libc (name : String) (args : Vs) (h : Heap) : Reply := do
  let a := arg args
  let b := arg args 1
  let c := arg args 2
  let n := (integer h c).toNat
  let x := (number a h).getD 0
  let y := (number b h).getD 0
  let i := integer h a
  match name with
  | "strlen" => answer (.int64 (readBytes h a).length true) h
  | "abs" | "labs" | "llabs" => answer (.nat i.natAbs) h
  | "atoi" | "atol" => answer (.int ((strBytes (readBytes h a)).trimAscii.toString.toInt?.getD 0)) h
  | "toupper" => answer (.int (if i >= 97 && i <= 122 then i-32 else i)) h
  | "tolower" => answer (.int (if i >= 65 && i <= 90 then i+32 else i)) h
  | "isdigit" => answer (.nat (if i >= 48 && i <= 57 then 1 else 0)) h
  | "strcmp" | "strncmp" | "memcmp" =>
    let read := fun v => if name == "memcmp" then readBytes h v (some n)
      else if name == "strncmp" then (readBytes h v).take n else readBytes h v
    let l := read a
    let r := read b
    for j in [:max l.length r.length] do
      let d : Int := (l[j]?.getD 0).toNat - (Int.ofNat (r[j]?.getD 0).toNat)
      if d != 0 then return ([.int d],h)
    answer (.nat 0) h
  | "strcpy" | "strcat" =>
    let off := if name == "strcat" then (readBytes h a).length else 0
    answer a (writeBytes h (location h a + off) (readBytes h b ++ [0]))
  | "memset" => answer a (fill h (location h a) n (integer h b % 256).toNat.toUInt8)
  | "memcpy" | "memmove" => answer a (writeBytes h (location h a) (readBytes h b (some n)))
  | "malloc" | "calloc" =>
    let (p,g) ← alloc h (i.toNat * (if name == "calloc" then (integer h b).toNat else 1))
    pack (← create (fun _ => []) g (pointer "void") [.nat p] true)
  | "free" => return ([],h)
  | "sqrt" | "sqrtf" => answer (.num x.sqrt) h
  | "sin" | "sinf" => answer (.num x.sin) h
  | "cos" | "cosf" => answer (.num x.cos) h
  | "tan" => answer (.num x.tan) h
  | "fabs" | "fabsf" => answer (.num x.abs) h
  | "floor" => answer (.num x.floor) h
  | "ceil" => answer (.num x.ceil) h
  | "log" => answer (.num x.log) h
  | "exp" => answer (.num x.exp) h
  | "pow" | "powf" => answer (.num (x.pow y)) h
  | _ => throw ("undefined symbol: " ++ name)

def lib (showNum : Float → String) (table : V → List (V × V)) (name : String)
    (args : Vs) (h : Heap) : Except String (Vs × Heap) := do
  let a := arg args
  let b := arg args 1
  let c := arg args 2
  match name with
  | "get" | "set" | "call" | "len" => access table name args h
  | "ffi.C" | "ffi.load" => pack (put {ty := primitive "C"} h)
  | "ffi.cdef" =>
    let .str s := a | throw "string expected"
    return ([],cdef h s)
  | "ffi.errno" => answer h.errno (if a == .nil then h else {h with errno := a})
  | "ffi.abi" => answer (.bool (["64bit","le","fpu","hardfp","gc64"].contains
      (match a with | .str s => s | _ => ""))) h
  | "ffi.gc" => answer a h
  | "ffi.string" =>
    let len := if b == .nil then none else some (integer h b).toNat
    answer (.str (strBytes (readBytes h a len))) h
  | "ffi.copy" =>
    let bs := if c == .nil then
        match b with
        | .str s => bytes s ++ [0]
        | _ => readBytes h b ++ [0]
      else readBytes h b (some (integer h c).toNat)
    return ([],writeBytes h (location h a) bs)
  | "ffi.fill" =>
    return ([],fill h (location h a) (integer h b).toNat ((integer h c % 256).toNat.toUInt8))
  | _ =>
    if name.startsWith "ffi.C." then libc (name.drop 6).toString args h
    else
      let mut spec := a
      let mut xs := args.drop 1
      if let .str s := a then
        if s.contains "$" then
          let mut out := (s.splitOn "$").headD ""
          for part in (s.splitOn "$").drop 1 do
            let sub := match arg xs with
              | .num n => toString (truncInt n)
              | .str w => w
              | v => match lookup v h with
                | some o => o.ty.name
                | none => display showNum v h
            out := out ++ sub ++ part
            xs := xs.drop 1
          spec := .str out
      let (t,g) ← typeOf h spec
      let val := arg xs
      match name with
      | "ffi.typeof" | "ffi.metatype" => ctor g t
      | "ffi.new" | "ffi.cast" =>
        let (ty,vs) := instantiate g t xs
        pack (← create table g ty vs (name == "ffi.cast"))
      | "ffi.sizeof" =>
        let (ty,_) := instantiate g t xs
        answer (if ty.size == 0 && xs.isEmpty then .nil else .nat ty.size) g
      | "ffi.alignof" => answer (.nat t.align) g
      | "ffi.offsetof" =>
        let .str k := val | throw "string expected"
        match t.fields.lookup k with
        | none => answer .nil g
        | some (_,off) => answer (.nat off) g
      | "ffi.istype" =>
        let matchesTy := match lookup val g with
          | some o => o.ty.name == t.name ||
            (t.count == some 0 && o.ty.count.isSome && t.elem == o.ty.elem) ||
            (isPtr o.ty && o.ty.elem == t.name && !t.fields.isEmpty)
          | none => match val with
            | .complex .. => t.name == "complex"
            | .int64 _ u => t.name == (if u then "uint64_t" else "int64_t")
            | _ => false
        answer (.bool matchesTy) g
      | _ => throw ("unknown ffi function: " ++ name)

end LJ.Foreign

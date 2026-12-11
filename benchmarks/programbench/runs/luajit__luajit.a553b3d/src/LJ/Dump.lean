import LojitaCtx.Posix.Types
import LJ.Types
import LJ.Core
namespace LJ.Dump
open LJ.Types LJ.Core LojitaCtx.Posix

-- v2, little endian, two-slot call frames.
abbrev Octets := List Nat
def oct (s : String) := (bytes s).map UInt8.toNat
def stringOf (s : Octets) := strBytes (s.map Nat.toUInt8)
def leb (n : Nat) : Octets :=
  if h : n < 128 then [n] else (128+n%128) :: leb (n/128)
termination_by n
decreasing_by omega

def encNum (x : Float) : Octets :=
  let b := x.toBits.toNat
  if x >= -2147483648 && x < 2147483648 && x == x.floor && b != 2^63 then
    leb ((intOf (.num x) % 4294967296).toNat * 2)
  else leb (2 * (b % 2^32) + 1) ++ leb (b / 2^32)

def width (span : Nat) := if span < 256 then 1 else if span < 65536 then 2 else 4
def ops := ["+", "-", "*", "/", "%", "^"]
def unary := ["not", "-", "#"]

structure Proto where
  code : Array Octets := #[]
  lines : Array Nat := #[]
  slots : Nat := 1
  vars : List (String × Nat) := []
  kg : Array String := #[]
  kn : Array UInt64 := #[]
  outer : Locals := []
  va : Bool := false
  arity : Nat := 0

abbrev Build := StateT Proto Option
def emit (l op a d : Nat) : Build Unit := do
  guard (a < 250 && d < 65536)
  modify fun p => {p with code := p.code.push [op,a,d%256,d/256], lines := p.lines.push l, slots := max p.slots (a+1)}

def ks (s : String) : Build Nat := do
  let p ← get
  let i := p.kg.idxOf s
  if i == p.kg.size then set {p with kg := p.kg.push s}
  return i

def kn (n : Float) : Build Nat := do
  let p ← get
  let i := p.kn.idxOf n.toBits
  if i == p.kn.size then set {p with kn := p.kn.push n.toBits}
  return i

def literal (l a : Nat) (v : V) : Build Unit := do
  match v with
  | .num x =>
    if x >= -32768 && x < 32768 && x.floor == x && x.toBits.toNat != 2^63 then
      emit l 41 a (intOf v % 65536).toNat
    else emit l 42 a (← kn x)
  | .str s => emit l 39 a (← ks s)
  | .bool b => emit l 43 a (if b then 2 else 1)
  | .nil => emit l 43 a 0
  | _ => failure

def foldNum : Nat → Node → Option Float
  | 0, _ => none
  | n+1, e => do
    match e with
    | .lit _ (.num x) => some x
    | .single _ y => foldNum n y
    | .un _ "-" y => some (-(← foldNum n y))
    | .bin _ op y z =>
      let a ← foldNum n y
      let b ← foldNum n z
      let r ← match op with
        | "+" => some (a+b) | "-" => some (a-b) | "*" => some (a*b)
        | "/" => some (a/b) | "^" => some (a.pow b)
        | _ => none
      guard (!r.isNaN && r.toBits.toNat != 2^63)
      return r
    | _ => none

def expands : Node → Bool
  | .call .. | .dots .. | .method .. => true
  | _ => false

-- A free destination may reuse a temporary, never a live local.
def expr : Nat → Node → Nat → Bool → Nat → Build Nat
  | 0, _, _, _, _ => failure
  | n+1, e, a, borrow, mode => do
    let l := e.line
    if let some x := foldNum n e then
      literal l a (.num x)
      return a
    match e with
    | .single _ x => return ← expr n x a borrow 2
    | .lit _ v => literal l a v
    | .var _ x =>
      let vs := (← get).vars
      let i := vs.reverse.findIdx (·.1 == x)
      if i == vs.length then
        guard (((← get).outer.lookup x).isNone)
        emit l 54 a (← ks x)
      else
        let j := vs.length-1-i
        if borrow then return j
        emit l 18 a j
    | .un _ op x =>
      let i := unary.idxOf op
      guard (i < 3)
      emit l (19+i) a (← expr n x a true 2)
    | .bin _ ".." x y =>
      let _ ← expr n x a false 2
      let _ ← expr n y (a+1) false 2
      emit l 38 a (256*a+a+1)
    | .bin _ op x y =>
      let i := ops.idxOf op
      guard (i < 6)
      if i < 5 then
        if let some v := foldNum n y then
          let b ← expr n x a true 2
          let k ← kn v
          guard (k < 256)
          emit l (22+i) a (256*b+k)
          return a
        if let some v := foldNum n x then
          let b ← expr n y a true 2
          let k ← kn v
          guard (k < 256)
          emit l (27+i) a (256*b+k)
          return a
      let b ← expr n x a true 2
      let c ← expr n y (if b == a then a+1 else a) true 2
      emit l (32+i) a (256*b+c)
    | .index _ x y =>
      let b ← expr n x a true 2
      match y with
      | .lit _ (.str k) =>
        let i ← ks k
        guard (i < 256)
        emit l 57 a (256*b+i)
      | .lit _ (.num v) =>
        guard (v >= 0 && v < 256 && v == v.floor)
        emit l 58 a (256*b+v.toUInt64.toNat)
      | _ =>
        let c ← expr n y (if b == a then a+1 else a) true 2
        emit l 56 a (256*b+c)
    | .call _ fn args =>
      guard (!args.getLast?.any expands)
      let _ ← expr n fn a false 2
      guard (a+2+args.length <= 250)
      modify fun p => {p with slots := max p.slots (a+2)}
      for (x,i) in args.zipIdx do
        let _ ← expr n x (a+2+i) false 2
      emit l (if mode == 0 then 68 else 66) a (mode*256+args.length+1)
    | .dots _ =>
      let p ← get
      guard p.va
      emit l 71 a (mode*256+p.arity)
    | _ => failure
    return a

def compile (c : Closure) : Build Unit := do
  let ar := c.params.length
  guard (ar <= 250)
  set ({slots := max ar 1, outer := c.captured, vars := c.params.map (·,0), va := c.vararg, arity := ar} : Proto)
  for st in c.body do
    let a := (← get).vars.length
    match st with
    | .ret l es =>
      match es with
      | [] => emit l 75 0 1
      | [e] =>
        let b ← expr 256 e a true 0
        match e with
        | .call .. => pure ()
        | .dots .. => emit l 73 b 0
        | _ => emit l 76 b 2
      | _ =>
        guard (!es.getLast?.any expands)
        for (e,i) in es.zipIdx do
          let _ ← expr 256 e (a+i) false 2
        emit l 74 a (es.length+1)
      return
    | .decl l names es =>
      guard (es.length <= names.length)
      guard (es.length == names.length || !es.getLast?.any expands)
      for i in [:names.length] do
        let _ ← expr 256 (es[i]?.getD (.lit l .nil)) (a+i) false 2
      modify fun p => {p with vars := p.vars ++ names.map (·,p.code.size)}
    | .assign l [.var _ x] [e] =>
      let i := (← get).vars.reverse.findIdx (·.1 == x)
      guard (i < a)
      let j ← expr 256 e a true 2
      emit l 18 (a-1-i) j
    | .call .. =>
      let _ ← expr 256 st a false 1
    | _ => failure
  emit c.last 75 0 1

def debugInfo (p : Proto) (c : Closure) : Octets := Id.run do
  let w := width (c.last-c.start)
  let mut r := p.lines.toList.flatMap fun l =>
    (List.range w).map fun j => ((l-c.start)/256^j)%256
  let mut prev := 0
  for (name,i) in p.vars do
    r := r ++ oct name ++ [0] ++ leb (i-prev) ++ leb (p.code.size+1-i)
    prev := i
  return r ++ [0]

def magic : Octets := [27,76,74,2]

def dump (c : Closure) (strip : Bool) : String := Id.run do
  let head := magic ++ if strip then [10] else [8] ++ leb c.source.length ++ oct c.source
  let some (_,p) := (compile c).run {} |
    -- Reserved non-prototype key for the VM's in-process cache.
    return stringOf (head ++ [0] ++ leb c.start ++ leb c.last ++ oct (reprStr c.captured) ++ oct c.text)
  let debug := if strip then [] else debugInfo p c
  let proto := [if p.va then 2 else 0,p.arity,p.slots,0] ++
    leb p.kg.size ++ leb p.kn.size ++ leb p.code.size ++
    (if strip then [] else leb debug.length ++ leb c.start ++ leb (c.last-c.start)) ++
    p.code.toList.flatten ++ (p.kg.toList.reverse.flatMap fun s => leb (5+s.length) ++ oct s) ++
    (p.kn.toList.flatMap fun b => encNum (Float.ofBits b)) ++ debug
  return stringOf (head ++ leb proto.length ++ proto ++ [0])

abbrev ReaderM := StateT Octets Option
def byte : ReaderM Nat
  | [] => none
  | b::bs => some (b,bs)

def readLeb (limit : Nat := 2^32) : ReaderM Nat := do
  let mut v := 0
  for i in [:5] do
    let b ← byte
    v := v + (b%128)*128^i
    if b < 128 then
      guard (v < limit && (i == 0 || b != 0))
      return v
  failure

def takeN (n : Nat) : ReaderM Octets := do
  let bs ← get
  let r := bs.take n
  guard (r.length == n)
  set (bs.drop n)
  return r

def signed (n size : Nat) : V :=
  V.int (if n < size/2 then Int.ofNat n else Int.ofNat n - Int.ofNat size)

def readNum : ReaderM V := do
  let x ← readLeb (2^33)
  if x%2 == 0 then return signed (x/2) (2^32)
  let hi ← readLeb
  return .num (Float.ofBits (hi*2^32+x/2).toUInt64)

def reg (i : Nat) := String.singleton (Char.ofNat 31) ++ toString i

-- Bind each write as a fresh local. This preserves evaluation order and
-- avoids exponentially expanding register references into expression trees.
structure Chunk where
  ar : Nat
  slots : Nat
  va : Bool
  kg : Array String
  kn : Array V
  lines : Array Nat

def decode (p : Chunk) (code : Array Octets) : Option Block := do
  let mut body : Block := []
  let mut live := (Array.replicate p.ar true) ++ Array.replicate (p.slots-p.ar) false
  let mut dots := none
  for (ins,i) in code.toList.zipIdx do
    let [op,a,c,b] := ins | failure
    let l ← p.lines[i]?
    let d := b*256+c
    let getR := fun (j : Nat) => do
      guard (live[j]?.getD false)
      some (Node.var l (reg j))
    let many := fun start n => (List.range n).mapM (fun j => getR (start+j))
    let last := i+1 == code.size
    if op == 75 then
      guard (last && d == 1)
      return (.ret l [] :: body).reverse
    guard (a < p.slots)
    if let some j := dots then
      guard (last && op == 73 && d == 0 && j == a)
      return (.ret l [.dots l] :: body).reverse
    if op == 74 || op == 76 then
      guard (last && d >= 1 && d <= 251 && (op != 76 || d == 2))
      return (.ret l (← many a (d-1)) :: body).reverse
    if op == 71 && b == 0 then
      guard (p.va && c == p.ar)
      dots := some a
      continue
    if op == 66 || op == 68 then
      guard (c > 0 && a+1+c <= p.slots)
      let call := Node.call l (← getR a) (← many (a+2) (c-1))
      if op == 68 then
        guard (last && b == 0)
        return (.ret l [call] :: body).reverse
      guard (b == 1 || b == 2)
      if b == 1 then
        body := call :: body
        live := live.set! a false
      else
        body := .decl l [reg a] [call] :: body
      continue
    let e ← (do
      if op == 18 then getR d
      else if op >= 19 && op <= 21 then
        return .un l (← unary[op-19]?) (← getR d)
      else if op >= 22 && op < 32 then
        let x ← getR b
        let k := Node.lit l (← p.kn[c]?)
        let name ← ops[(op-22)%5]?
        return if op < 27 then .bin l name x k else .bin l name k x
      else if op >= 32 && op <= 37 then
        return .bin l (← ops[op-32]?) (← getR b) (← getR c)
      else if op == 38 then
        guard (b < c)
        let mut x ← getR c
        for j in [:c-b] do
          x := .bin l ".." (← getR (c-1-j)) x
        return x
      else if op == 39 then return .lit l (.str (← p.kg[d]?))
      else if op == 41 then return .lit l (signed d 65536)
      else if op == 42 then return .lit l (← p.kn[d]?)
      else if op == 43 then
        guard (d <= 2)
        return .lit l (if d == 0 then .nil else .bool (d == 2))
      else if op == 54 then
        let s ← p.kg[d]?
        guard (!s.isEmpty && !s.toList.contains (Char.ofNat 31))
        return .var l s
      else if op == 56 then return .index l (← getR b) (← getR c)
      else if op == 57 then return .index l (← getR b) (.lit l (.str (← p.kg[c]?)))
      else if op == 58 then return .index l (← getR b) (.lit l (V.nat c))
      else if op == 71 && p.va && c == p.ar && b == 2 then return .dots l
      else failure : Option Node)
    live := live.set! a true
    body := .decl l [reg a] [e] :: body
  failure

def readChunk (size : Nat) : ReaderM Closure := do
  guard ((← takeN 4) == magic)
  let flags ← byte
  guard (flags == 8 || flags == 10)
  let strip := flags == 10
  let src ← if strip then pure "=?" else do
    pure (stringOf (← takeN (← readLeb)))
  let len ← readLeb
  guard ((← get).length == len+1)
  let f ← byte
  let ar ← byte
  let slots ← byte
  let uv ← byte
  guard ((f == 0 || f == 2) && ar <= slots && slots > 0 && slots <= 250 && uv == 0)
  let ng ← readLeb
  let nn ← readLeb
  let nc ← readLeb
  guard (4*nc+ng+nn <= size && nc > 0)
  let dbg ← if strip then pure 0 else readLeb
  let start ← if dbg == 0 then pure 0 else readLeb
  let span ← if dbg == 0 then pure 0 else readLeb
  let mut code := #[]
  for _ in [:nc] do
    code := code.push (← takeN 4)
  let mut strings := []
  for _ in [:ng] do
    let k ← readLeb
    guard (k >= 5)
    strings := stringOf (← takeN (k-5)) :: strings
  let mut nums := #[]
  for _ in [:nn] do
    nums := nums.push (← readNum)
  guard ((← get).length == dbg+1)
  let mut lines := #[]
  let w := width span
  for _ in [:nc] do
    let mut delta := 0
    if dbg > 0 then
      for j in [:w] do
        delta := delta + (← byte)*256^j
      guard (delta <= span)
    lines := lines.push (start+delta)
  if dbg > 0 then
    let names ← takeN (dbg-nc*w)
    guard (names.getLast? == some 0)
  guard ((← get) == [0])
  let some body := decode ⟨ar,slots,f == 2,strings.toArray,nums,lines⟩ code | failure
  return ⟨src,start,start+span,(List.range ar).map reg,f == 2,body,[],.tbl 0,""⟩

def undump (s : String) : Option Closure :=
  if s.toList.any (·.toNat > 255) then none else
  ((readChunk s.length).run (oct s)).map Prod.fst

end LJ.Dump

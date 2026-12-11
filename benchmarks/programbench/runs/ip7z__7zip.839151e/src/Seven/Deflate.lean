import LojitaCtx.Posix.Types
import Seven.FlateBits
import Seven.LZ
namespace Seven.Deflate
open LojitaCtx.Posix Seven.FlateBits Seven.LZ

structure Sink where
  bytes : Array UInt8 := #[]
  low : Nat := 0
  used : Nat := 0
  deriving Inhabited

-- All calls append at most sixteen bits, and unused bits of v are zero.
def put (s : Sink) (v width : Nat) : Sink := Id.run do
  let x := s.low ||| (v <<< s.used)
  let k := width + s.used
  if k >= 16 then return ⟨(s.bytes.push x.toUInt8).push ((x >>> 8).toUInt8), x >>> 16, k-16⟩
  if k >= 8 then return ⟨s.bytes.push x.toUInt8, x >>> 8, k-8⟩
  return ⟨s.bytes,x,k⟩

def flush (s : Sink) : Array UInt8 := if s.used == 0 then s.bytes else s.bytes.push s.low.toUInt8

def putCode (s : Sink) (c : Code) : Sink := put s c.bits c.len

def putWord (s : Sink) (codes : Array Code) (w : Word) : Sink :=
  put (putCode s codes[w.sym]!) w.extra w.width

def stored (a : Array UInt8) : Array UInt8 := Id.run do
  let k := max 1 ((a.size+65534)/65535)
  let mut b := #[]
  for i in [:k] do
    let p := i*65535
    let n := min 65535 (a.size-p)
    let m := 65535-n
    b := b ++ #[if i+1 == k then 1 else 0, n.toUInt8, (n >>> 8).toUInt8, m.toUInt8, (m >>> 8).toUInt8]
    b := b ++ a.extract p (p+n)
  return b

inductive Tree where
  | leaf (sym : Nat)
  | node (left right : Tree)

def enqueue (t : Nat × Tree) : List (Nat × Tree) → List (Nat × Tree)
  | [] => [t]
  | x::xs => if t.1 < x.1 then t::x::xs else x :: enqueue t xs

def depths : Tree → Nat → Array Nat → Array Nat
  | .leaf i, k, acc => acc.set! i (max 1 k)
  | .node l r, k, acc => depths r (k+1) (depths l (k+1) acc)

-- If an unconstrained tree exceeds the RFC bit limit, the caller uses the
-- fixed tree or stored blocks instead of emitting a truncated codeword.
def huffman (freq : Array Nat) (pair : Bool) : Array Nat := Id.run do
  let mut q : List (Nat × Tree) := []
  for i in [:freq.size] do
    if freq[i]! != 0 then q := enqueue (freq[i]!, .leaf i) q
  if q.isEmpty then q := [(1,.leaf 0)]
  if pair && q.length == 1 then
    let j := if freq[0]! != 0 then 1 else 0
    q := enqueue (1, .leaf j) q
  for _ in [1:q.length] do
    match q with
    | x::y::rest => q := enqueue (x.1+y.1, .node x.2 y.2) rest
    | _ => break
  let acc := Array.replicate freq.size 0
  match q with
  | [(_,t)] => return depths t 0 acc
  | _ => return acc

def tallyTokens (ts : Array Token) : Array Nat × Array Nat := Id.run do
  let mut lf := (Array.replicate 286 0).set! 256 1
  let mut df := Array.replicate 30 0
  for t in ts do
    match t with
    | .lit x => lf := lf.modify x (·+1)
    | .copy l d =>
      lf := lf.modify l.sym (·+1)
      df := df.modify d.sym (·+1)
  return (lf,df)

def trimmed (a : Array Nat) (n : Nat) : Array Nat := Id.run do
  let mut k := n
  for i in [n:a.size] do
    if a[i]! != 0 then k := i+1
  return a.extract 0 k

def putRun (v n : Nat) (ws : Array Word) : Array Word := Id.run do
  let mut k := n
  let mut a := ws
  if v == 0 then
    for _ in [:n/138] do a := a.push ⟨18,127,7⟩
    k := n%138
    if k >= 11 then return a.push ⟨18,k-11,7⟩
    if k >= 3 then return a.push ⟨17,k-3,3⟩
  else
    a := a.push ⟨v,0,0⟩
    k := n-1
    for _ in [:k/6] do a := a.push ⟨16,3,2⟩
    k := k%6
    if k >= 3 then return a.push ⟨16,k-3,2⟩
  for _ in [:k] do a := a.push ⟨v,0,0⟩
  return a

def runs (lens : Array Nat) : Array Word := Id.run do
  let mut acc := #[]
  let mut prev := 0
  let mut n := 0
  for v in lens do
    if n != 0 && v != prev then
      acc := putRun prev n acc
      n := 0
    prev := v
    n := n+1
  if n != 0 then acc := putRun prev n acc
  return acc

def cost (ts : Array Token) (ll dl : Array Nat) : Nat :=
  ts.foldl (fun n t => match t with
    | .lit x => n+ll[x]!
    | .copy l d => n+ll[l.sym]!+dl[d.sym]!+l.width+d.width) ll[256]!

structure Plan where
  header : Sink
  lit : Array Nat
  dist : Array Nat
  bits : Nat

def dynamic (ts : Array Token) : Option Plan := Id.run do
  let (lf,df) := tallyTokens ts
  let ll := trimmed (huffman lf false) 257
  let dl := trimmed (huffman df true) 1
  if ll.any (· > 15) || dl.any (· > 15) then return none
  let ws := runs (ll++dl)
  let cf := ws.foldl (fun a w => a.modify w.sym (·+1)) (Array.replicate 19 0)
  let cl := huffman cf true
  if cl.any (· > 7) then return none
  let seq := trimmed (clenOrder.map fun i => cl[i]!) 4
  let cc := canonical cl
  let mut s := put {} 5 3
  s := put s (ll.size-257) 5
  s := put s (dl.size-1) 5
  s := put s (seq.size-4) 4
  for v in seq do s := put s v 3
  for w in ws do s := putWord s cc w
  return some ⟨s,ll,dl,s.bytes.size*8+s.used+cost ts ll dl⟩

def emitPlan (ts : Array Token) (p : Plan) : Array UInt8 := Id.run do
  let lc := canonical p.lit
  let dc := canonical p.dist
  let mut s := p.header
  for t in ts do
    match t with
    | .lit x => s := putCode s lc[x]!
    | .copy l d => s := putWord (putWord s lc l) dc d
  return flush (putCode s lc[256]!)

-- Method 9 has a different interpretation of length symbol 285.
-- A 32 KiB match search is still a legal subset of its 64 KiB window.
def wideToken : Token → Token
  | .copy l d => if l.sym == 285 then .copy ⟨285,255,16⟩ d else .copy l d
  | .lit x => .lit x

def compress (input : Bytes) (level : Nat := 5) (wide : Bool := false) : Bytes := Id.run do
  let a := input.toArray
  if level == 0 then return (stored a).toList
  let ts := tokenize a level
  let ts := if wide then ts.map wideToken else ts
  let f : Plan := ⟨put {} 3 3,fixedLit,fixedDist,3 + cost ts fixedLit fixedDist⟩
  let mut plan := f
  if let some d := dynamic ts then
    if level < 7 || d.bits < f.bits then plan := d
  else if level < 7 then return (stored a).toList
  if 8*(a.size + 5*(max 1 ((a.size+65534)/65535))) < plan.bits then return (stored a).toList
  return (emitPlan ts plan).toList

end Seven.Deflate

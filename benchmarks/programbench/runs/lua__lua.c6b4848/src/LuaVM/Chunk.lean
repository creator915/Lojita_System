import LuaVM.Types
import LuaVM.Number
namespace LuaVM.Chunk
open LuaVM.Types

def magic : List UInt8 := [27,76,117,97,85,0,25,147,13,10,26,10,4,136,169,255,255,4,120,86,52,18,8,136,169,255,255,255,255,255,255,8,0,0,0,0,0,40,119,192]

structure UpDesc where
  parentLocal : Nat := 0
  index : Nat := 0
  kind : Nat := 0
  deriving Inhabited

structure Proto where
  startLine : Nat := 0
  endLine : Nat := 0
  params : Nat := 0
  flags : Nat := 0
  maxStack : Nat := 2
  code : Array Nat := #[]
  consts : Array Val := #[]
  ups : Array UpDesc := #[]
  subs : Array Proto := #[]
  source : String := ""
  lineInfo : Array Nat := #[]
  absInfo : Array (Nat × Nat) := #[]
  locInfo : Array (String × Nat × Nat) := #[]
  upNames : Array String := #[]
  deriving Inhabited

structure Reader where
  bytes : Array UInt8
  pos : Nat := 0
  pool : Array String := #[""]

abbrev R := StateT Reader (Except String)

def octet : R Nat := do
  let s ← get
  let some b := s.bytes[s.pos]? | throw "truncated chunk"
  set {s with pos := s.pos+1}
  return b.toNat

def octets (n : Nat) : R (Array UInt8) := do
  let s ← get
  if s.pos+n > s.bytes.size then throw "truncated chunk"
  set {s with pos := s.pos+n}
  return s.bytes.extract s.pos (s.pos+n)

def variableInt : R Nat :=
  let rec go : Nat → Nat → R Nat
    | 0, _ => throw "integer overflow"
    | k+1, x => do
      let b ← octet
      let v := x*128 + b%128
      if b < 128 then return v
      go k v
  go 10 0

def leWord (n : Nat) : R Nat := do
  let bs ← octets n
  return bs.foldr (fun b k => k*256+b.toNat) 0

def listOf {α : Type} (act : R α) : R (Array α) := do
  let n ← variableInt
  let s ← get
  if n > s.bytes.size - s.pos then throw "truncated chunk"
  let mut a := #[]
  for _ in [0:n] do a := a.push (← act)
  return a

def chunkString : R String := do
  let len ← variableInt
  if len == 0 then
    let i ← variableInt
    let some v := (← get).pool[i]? | throw "invalid string reference"
    return v
  let bs ← octets len
  if bs[bs.size-1]? != some 0 then throw "bad string"
  let str := byteText (bs.extract 0 (len-1)).toList
  modify fun s => {s with pool := s.pool.push str}
  return str

def constant : R Val := do
  match ← octet with
  | 0 => return .nil
  | 1 => return .bool false
  | 17 => return .bool true
  | 3 =>
    let n ← variableInt
    return .int (if n%2==0 then Int.ofNat (n/2) else -Int.ofNat (n/2+1))
  | 19 => return Val.fromBits (← leWord 8).toUInt64
  | 4 | 20 => return .str (← chunkString)
  | _ => throw "bad constant"

def proto : Nat → R Proto
  | 0 => throw "too many nested functions"
  | n+1 => do
    let startLine ← variableInt
    let endLine ← variableInt
    let params ← octet
    let flags ← octet
    let maxStack ← octet
    let nc ← variableInt
    let _ ← octets ((4 - (← get).pos%4)%4)
    let s ← get
    if nc > (s.bytes.size - s.pos)/4 then throw "truncated chunk"
    let mut code := #[]
    for _ in [0:nc] do code := code.push (← leWord 4)
    let consts ← listOf constant
    let ups ← listOf (do return (⟨← octet, ← octet, ← octet⟩ : UpDesc))
    let subs ← listOf (proto n)
    let source ← chunkString
    let lineInfo ← listOf octet
    let absInfo ← listOf (do return (← variableInt, ← variableInt))
    let locInfo ← listOf (do return (← chunkString, ← variableInt, ← variableInt))
    let upNames ← listOf chunkString
    return {startLine, endLine, params, flags, maxStack, code, consts, ups, subs, source, lineInfo, absInfo, locInfo, upNames}

def read (data : String) : Except String Proto := do
  let bytes := (textBytes data).toArray
  if bytes.size < 4 || bytes.extract 0 4 != (magic.take 4).toArray then throw "not a binary chunk"
  if bytes.size < 5 then throw "truncated chunk"
  if bytes[4]? != some 85 then throw "version mismatch"
  if bytes[5]? != some 0 then throw "format mismatch"
  if bytes.size < magic.length+1 then throw "truncated chunk"
  if bytes.extract 0 magic.length != magic.toArray then throw "corrupted chunk"
  let (p,_) ← (proto (min 201 bytes.size)) {bytes,pos := magic.length+1}
  return p

def op (w : Nat) := w%128
def ra (w : Nat) := (w/128)%256
def rk (w : Nat) := (w/32768)%2
def rb (w : Nat) := (w/65536)%256
def rc (w : Nat) := w/16777216
def bx (w : Nat) := w/32768

def abc (o a b c : Nat) (k : Nat := 0) := o + a*128 + k*32768 + b*65536 + c*16777216
def abx (o a x : Nat) := o + a*128 + x*32768

def varBytes (n : Nat) : List UInt8 := Id.run do
  let tail := [(n%128).toUInt8]
  let rec go : Nat → Nat → List UInt8 → List UInt8
    | 0, _, a => a
    | l+1, k, a => if k==0 then a else go l (k/128) ((128 + k%128).toUInt8 :: a)
  return go (n.log2/7+1) (n/128) tail

structure Writer where
  buf : Array UInt8 := #[]
  pool : Array String := #[""]
abbrev W := StateM Writer

def putBytes (bs : List UInt8) : W Unit := modify fun s => {s with buf := s.buf ++ bs.toArray}
def putN (n : Nat) := putBytes (varBytes n)
def putByte (b : Nat) := putBytes [b.toUInt8]
def putWord (len n : Nat) := putBytes ((List.range len).map (fun i => (n >>> (8*i)).toUInt8))

def putString (s : String) (absent : Bool := false) : W Unit := do
  if absent then putBytes [0,0]
  else
    let pool := (← get).pool
    if let some i := (pool.extract 1 pool.size).findIdx? (· == s) then putByte 0; putN (i+1)
    else
      putN (s.length+1)
      putBytes (textBytes s)
      putByte 0
      modify fun w => {w with pool := w.pool.push s}

def putConst : Val → W Unit
  | .int i => do putByte 3; putN (if i<0 then i.natAbs*2-1 else i.toNat*2)
  | .nan bits => do putByte 19; putWord 8 bits.toNat
  | .float f => do putByte 19; putWord 8 f.toBits.toNat
  | .str s => do putByte (if s.length <= 40 then 4 else 20); putString s
  | .bool b => putByte (if b then 17 else 1)
  | _ => putByte 0

def putProto : Nat → Proto → Bool → W Unit
  | 0, _, _ => pure ()
  | n+1, p, strip => do
    putN p.startLine; putN p.endLine
    putBytes [p.params.toUInt8,p.flags.toUInt8,p.maxStack.toUInt8]
    putN p.code.size
    putBytes (List.replicate ((4 - (← get).buf.size%4)%4) 0)
    p.code.forM (putWord 4)
    putN p.consts.size; p.consts.forM putConst
    putN p.ups.size
    p.ups.forM (fun u => putBytes [u.parentLocal.toUInt8,u.index.toUInt8,u.kind.toUInt8])
    putN p.subs.size
    p.subs.forM (fun sub => putProto n sub strip)
    putString p.source (strip || p.source == "")
    if strip then putBytes [0,0,0,0]
    else
      putN p.lineInfo.size; p.lineInfo.forM putByte
      putN p.absInfo.size; p.absInfo.forM (fun (pc,line) => do putN pc; putN line)
      putN p.locInfo.size; p.locInfo.forM (fun (name,x,y) => do putString name; putN x; putN y)
      putN p.upNames.size; p.upNames.forM putStringName
where putStringName (s : String) : W Unit := putString s

def write (p : Proto) (strip : Bool) : String :=
  let initial : Writer := {buf := (magic ++ [p.ups.size.toUInt8]).toArray}
  byteText ((putProto 201 p strip).run initial).2.buf.toList

end LuaVM.Chunk

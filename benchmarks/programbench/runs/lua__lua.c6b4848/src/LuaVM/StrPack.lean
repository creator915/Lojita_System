import LuaVM.Types
import LuaVM.StrBase
namespace LuaVM.StrPack
open LuaVM.Types LuaVM.StrBase

-- LP64 ABI, little-endian native order; explicit < and > are portable.
inductive Form where
  | integer (n : Nat) (signed : Bool)
  | real (n : Nat)
  | fixed (n : Nat)
  | sized (n : Nat)
  | terminated | pad | skip
  deriving Inhabited

def Form.width : Form → Nat
  | .integer n _ | .real n | .fixed n | .sized n => n
  | .pad => 1
  | .terminated | .skip => 0

def Form.natural : Form → Nat
  | .fixed _ | .terminated | .skip => 0
  | f => f.width

inductive Opt where
  | field (f : Form)
  | endian (little : Bool)
  | maxAlign (n : Nat)
  | nextAlign | space

structure Field where
  form : Form
  little : Bool
  alignment : Nat

def numOption (cs : List Char) (fallback : Option Nat) (limited : Bool) :
    Except String (Nat × List Char) := do
  let ds := cs.takeWhile asciiDigit
  let n ← if ds.isEmpty then
      match fallback with | some n => pure n | none => throw "missing size for format option 'c'"
    else pure (ds.foldl (fun n c => min 2147483648 (10*n+(c.toNat-48))) 0)
  if limited && (n == 0 || n > 16) then
    throw ("integral size (" ++ toString n ++ ") out of limits [1,16]")
  if n > 2147483647 then throw "format result too large"
  return (n,cs.dropWhile asciiDigit)

def readOpt (c : Char) (cs : List Char) : Except String (Opt × List Char) := do
  match c with
  | ' ' => return (.space,cs)
  | '<' | '=' => return (.endian true,cs)
  | '>' => return (.endian false,cs)
  | '!' => let (n,rest) ← numOption cs (some 8) true; return (.maxAlign n,rest)
  | 'X' => return (.nextAlign,cs)
  | 'x' => return (.field .pad,cs)
  | 'b' | 'B' => return (.field (.integer 1 (c == 'b')),cs)
  | 'h' | 'H' => return (.field (.integer 2 (c == 'h')),cs)
  | 'l' | 'L' | 'j' | 'J' | 'T' => return (.field (.integer 8 (c == 'l' || c == 'j')),cs)
  | 'i' | 'I' =>
    let (n,rest) ← numOption cs (some 4) true
    return (.field (.integer n (c == 'i')),rest)
  | 'f' => return (.field (.real 4),cs)
  | 'd' | 'n' => return (.field (.real 8),cs)
  | 'z' => return (.field .terminated,cs)
  | 's' => let (n,rest) ← numOption cs (some 8) true; return (.field (.sized n),rest)
  | 'c' => let (n,rest) ← numOption cs none false; return (.field (.fixed n),rest)
  | _ => throw ("invalid format option '" ++ String.singleton c ++ "'")

def alignTo (size limit : Nat) : Except String Nat :=
  let a := max 1 (min size limit)
  if 2^a.log2 == a then pure a else throw "format asks for alignment not power of 2"

def parse (s : String) : Except String (List Field) :=
  let rec loop : Nat → List Char → Bool → Nat → List Field → Except String (List Field)
    | 0, _, _, _, acc | _, [], _, _, acc => pure acc.reverse
    | fuel+1, c :: cs, le, m, acc => do
      let (o,rest) ← readOpt c cs
      match o with
      | .space => loop fuel rest le m acc
      | .endian l => loop fuel rest l m acc
      | .maxAlign n => loop fuel rest le n acc
      | .field f =>
        let a ← alignTo f.natural m
        loop fuel rest le m (⟨f,le,a⟩ :: acc)
      | .nextAlign =>
        let k :: ks := rest | throw "invalid next option for option 'X'"
        let (.field f,afterOpt) ← readOpt k ks | throw "invalid next option for option 'X'"
        if f.natural == 0 then throw "invalid next option for option 'X'"
        let a ← alignTo f.natural m
        loop fuel afterOpt le m (⟨.skip,le,a⟩ :: acc)
  loop s.length s.toList true 1 []

def gap (pos a : Nat) := (a-pos%a)%a

def natBytes (u n : Nat) (le : Bool) : String :=
  let rec go : Nat → Nat → List Char → List Char
    | 0, _, acc => if le then acc.reverse else acc
    | k+1, v, acc => go k (v/256) (fromByte v :: acc)
  String.ofList (go n u [])

def readNat (s : Buf) (pos n : Nat) (le : Bool) : Nat :=
  let rec go : Nat → Nat → Nat → Nat
    | 0, _, acc => acc
    | k+1, i, acc => go k (i+1) (acc*256 + byte s (if le then pos+k else pos+i))
  go n 0 0

def zeroBytes (n : Nat) := repeatText (String.singleton (fromByte 0)) n

def packOne (name : String) (xs : List Val) (argNo : Nat) (f : Field) :
    M (String × Nat) := do
  let le := f.little
  match f.form with
  | .integer n signed =>
    let v ← intArg name xs argNo
    let modulus : Int := Int.ofNat (256^n)
    if signed then
      if v < -(modulus/2) || v ≥ modulus/2 then bad name argNo "integer overflow"
      return (natBytes (v%modulus).toNat n le,1)
    else
      let u := (v%18446744073709551616).toNat
      if u ≥ modulus.toNat then bad name argNo "unsigned overflow"
      return (natBytes u n le,1)
  | .real n =>
    let v ← floatArg name xs argNo
    let bits := match (arg xs argNo).nanBits? with
      | some u => if n == 4 then
          ((u.toNat >>> 63) <<< 31) + 0x7fc00000 + ((u.toNat >>> 29) % 0x400000)
        else u.toNat
      | none => if n == 4 then v.toFloat32.toBits.toNat else v.toBits.toNat
    return (natBytes bits n le,1)
  | .fixed n =>
    let s ← strArg name xs argNo
    if s.length > n then bad name argNo "string longer than given size"
    checkedSize n
    return (s ++ zeroBytes (n-s.length),1)
  | .sized n =>
    let s ← strArg name xs argNo
    if s.length ≥ 256^n then bad name argNo "string length does not fit in given size"
    return (natBytes s.length n le ++ s,1)
  | .terminated =>
    let s ← strArg name xs argNo
    if s.toList.contains (fromByte 0) then bad name argNo "string contains zeros"
    return (s ++ zeroBytes 1,1)
  | .pad => return (zeroBytes 1,0)
  | .skip => return ("",0)

def pack (name : String) (xs : List Val) (fs : List Field) : M (List Val) := do
  let rec go : List Field → Nat → Nat → List String → M String
    | [], _, _, acc => pure (String.join acc.reverse)
    | f :: rest, pos, j, acc => do
      let n := gap pos f.alignment
      let (text,used) ← packOne name xs j f
      let next := pos+n+text.length
      checkedSize next
      go rest next (j+used) (text :: zeroBytes n :: acc)
  return [.str (← go fs 0 2 [])]

def packsize (name : String) (fs : List Field) : M (List Val) := do
  let mut pos := 0
  for f in fs do
    match f.form with
    | .sized _ | .terminated => bad name 1 "variable-length format"
    | _ => pure ()
    pos := pos + gap pos f.alignment + f.form.width
    if pos > 2147483647 then bad name 1 "format result too large"
  return [intV pos]

def widen (u n : Nat) (signed : Bool) : M Int := do
  let modulus : Int := Int.ofNat (256^n)
  let v : Int := if signed && (u : Int) ≥ modulus/2 then (u : Int)-modulus else u
  if (signed && (v < -9223372036854775808 || v > 9223372036854775807)) ||
      (!signed && u ≥ 18446744073709551616) then
    failLua (toString n ++ "-byte integer does not fit into Lua Integer")
  return wrapInt v

def unpack (name : String) (xs : List Val) (fs : List Field) : M (List Val) := do
  let s := buf (← strArg name xs 2)
  let init := start (← optInt name xs 3 1) s.size
  if init > s.size then bad name 3 "initial position out of string"
  let rec go : List Field → Nat → List Val → M (List Val)
    | [], pos, acc => pure ((intV (pos+1) :: acc).reverse)
    | f :: rest, pos, acc => do
      let p := pos+gap pos f.alignment
      let next := p+f.form.width
      if next > s.size then bad name 2 "data string too short"
      match f.form with
      | .integer n signed =>
        let v ← widen (readNat s p n f.little) n signed
        go rest next (.int v :: acc)
      | .real n =>
        let bits := readNat s p n f.little
        let v : Val := if n != 4 then Val.fromBits bits.toUInt64
          else if (bits >>> 23)%256 == 255 && bits%0x800000 != 0 then
            .nan (((bits >>> 31) <<< 63) + 0x7ff8000000000000 + ((bits % 0x400000) <<< 29)).toUInt64
          else .float (Float32.ofBits bits.toUInt32).toFloat
        go rest next (v :: acc)
      | .fixed _ => go rest next (.str (slice s p next) :: acc)
      | .sized n =>
        let len := readNat s p n f.little
        let _ ← widen len n false
        if next+len > s.size then bad name 2 "data string too short"
        go rest (next+len) (.str (slice s next (next+len)) :: acc)
      | .terminated =>
        let rec terminator : Nat → Nat → Option Nat
          | 0, _ => none
          | k+1, i => if byte s i == 0 then some i else terminator k (i+1)
        let some stop := terminator (s.size-p) p | bad name 2 "unfinished string for format 'z'"
        go rest (stop+1) (.str (slice s p stop) :: acc)
      | .pad | .skip => go rest next acc
  go fs init []

def run (name : String) (xs : List Val) : M (List Val) := do
  let fmt ← strArg name xs 1
  let fs ← match parse fmt with | .ok v => pure v | .error e => bad name 1 e
  match name with
  | "string.pack" => pack name xs fs
  | "string.packsize" => packsize name fs
  | _ => unpack name xs fs

end LuaVM.StrPack

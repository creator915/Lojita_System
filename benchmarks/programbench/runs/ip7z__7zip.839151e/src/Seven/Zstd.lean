import LojitaCtx.Posix.Types
import Seven.Types
import Seven.ZstdEntropy
import Seven.ZstdBlocks
namespace Seven.Zstd
open Seven.Types LojitaCtx.Posix Seven.ZstdEntropy Seven.ZstdBlocks

-- XXH64, seed zero. Each concatenated frame is hashed independently.
private def prime1 : UInt64 := 0x9e3779b185ebca87
private def prime2 : UInt64 := 0xc2b2ae3d27d4eb4f
private def prime3 : UInt64 := 0x165667b19e3779f9
private def prime4 : UInt64 := 0x85ebca77c2b2ae63
private def prime5 : UInt64 := 0x27d4eb2f165667c5

private def rot (x k : UInt64) : UInt64 := (x <<< k) ||| (x >>> (64-k))

private def lane (a : ByteArray) (p n : Nat) : UInt64 := Id.run do
  let mut v := 0
  for i in [:n] do v := v ||| (a[p+i]!.toUInt64 <<< (8*i).toUInt64)
  return v

private def mix (x v : UInt64) : UInt64 := rot (x+v*prime2) 31 * prime1

private def mergeLane (h v : UInt64) : UInt64 := (h ^^^ mix 0 v)*prime1+prime4

def frameHash (a : ByteArray) (start : Nat) : UInt64 := Id.run do
  let n := a.size - start
  let mut p := start
  let mut h := prime5
  if n ≥ 32 then
    let mut v1 := prime1 + prime2
    let mut v2 := prime2
    let mut v3 := 0
    let mut v4 := 0 - prime1
    for _ in [:n/32] do
      v1 := mix v1 (lane a p 8)
      v2 := mix v2 (lane a (p+8) 8)
      v3 := mix v3 (lane a (p+16) 8)
      v4 := mix v4 (lane a (p+24) 8)
      p := p+32
    h := rot v1 1 + rot v2 7 + rot v3 12 + rot v4 18
    h := mergeLane (mergeLane (mergeLane (mergeLane h v1) v2) v3) v4
  h := h + n.toUInt64
  for _ in [:(a.size-p)/8] do
    h := rot (h ^^^ mix 0 (lane a p 8)) 27 * prime1 + prime4
    p := p+8
  if p+4 ≤ a.size then
    h := rot (h ^^^ (lane a p 4 * prime1)) 23 * prime2 + prime3
    p := p+4
  for i in [p:a.size] do
    h := rot (h ^^^ (a[i]!.toUInt64 * prime5)) 11 * prime1
  h := (h ^^^ (h >>> 33))*prime2
  h := (h ^^^ (h >>> 29))*prime3
  return h ^^^ (h >>> 32)

structure FrameHeader where
  next : Nat
  window : Nat
  contentSize : Option Nat
  hasChecksum : Bool

def frameHeader (a : Array UInt8) (p : Nat) : Result FrameHeader := do
  let d ← field a p 1 a.size
  if d &&& 8 != 0 then return ← invalid
  let single := d &&& 32 != 0
  let wd ← if single then pure 0 else field a (p+1) 1 a.size
  let q := p+1+(if single then 0 else 1)
  let dictFlag := d%4
  let dw := if dictFlag == 3 then 4 else dictFlag
  let did ← field a q dw a.size
  if did != 0 then throw ("Zstandard dictionary required: " ++ toString did)
  let fw := match d/64 with
            | 0 => if single then 1 else 0
            | 1 => 2
            | 2 => 4
            | _ => 8
  let sz ← field a (q+dw) fw a.size
  let size := sz + (if fw == 2 then 256 else 0)
  if fw == 8 && size ≥ 0xfffffffffffffffe then return ← invalid
  let base := 1 <<< (10 + wd/8)
  let window := if single then size else base + (base/8)*(wd%8)
  return ⟨q+dw+fw, window, (if fw == 0 then none else some size), d &&& 4 != 0⟩

def limitError {α : Type} : Result α := .error "Zstandard output limit exceeded"

def readFrame (a : Array UInt8) (hdr : FrameHeader) (out : ByteArray) (cap : Nat) :
    Result (ByteArray × Nat) := do
  let origin := out.size
  if let some n := hdr.contentSize then
    if origin+n > cap then return ← limitError
  let blockMax := min hdr.window 131072
  let mut h : History := {}
  let mut p := hdr.next
  let mut buf := out
  -- Every block advances by at least its three-byte header.
  for _ in [:(a.size-hdr.next)/3+1] do
    let bh ← field a p 3 a.size
    let kind := bh/2%4
    let n := bh/8
    if kind == 3 then return ← invalid
    let stored := if kind == 1 then 1 else n
    let q := p+3
    p := q+stored
    if p > a.size || n > blockMax || stored > blockMax then return ← invalid
    let maxEnd := buf.size+blockMax
    let endOut := match hdr.contentSize with
                  | some sz => min maxEnd (origin+sz)
                  | none => maxEnd
    if kind < 2 && buf.size+n > endOut then return ← invalid
    if kind == 0 then
      buf := appendBytes buf a q n
    else if kind == 1 then
      let v := a[q]!
      for _ in [:n] do buf := buf.push v
    else
      let (hh,bb) ← inflateBlock a q p origin hdr.window endOut h buf
      h := hh
      buf := bb
    if buf.size > cap then return ← limitError
    if bh%2 == 1 then
      if let some sz := hdr.contentSize then
        if buf.size-origin != sz then return ← invalid
      if hdr.hasChecksum then
        let check ← field a p 4 a.size
        if (frameHash buf origin).toUInt32.toNat != check then throw "CRC Failed"
        p := p+4
      return (buf,p)
  invalid

-- The caller can choose its own in-memory output budget. Never reserve a
-- buffer just because an untrusted frame declares a large window or size.
def unpack (a : Array UInt8) (cap : Nat) : Result ByteArray := do
  if a.isEmpty then return ← invalid
  let mut p := 0
  let mut out := ByteArray.empty
  for _ in [:a.size/4+1] do
    if p == a.size then return out
    let magic ← field a p 4 a.size
    if magic == 0xfd2fb528 then
      let hdr ← frameHeader a (p+4)
      let (bb,q) ← readFrame a hdr out cap
      out := bb
      p := q
    else if magic >>> 4 == 0x184d2a5 then
      let size ← field a (p+4) 4 a.size
      p := p+8+size
      if p > a.size then return ← invalid
    else
      return ← invalid
  invalid

def memberName (name : String) : String :=
  let leaf := (((name.replace "\\" "/").splitOn "/").getLast?).getD name
  let k := leaf.toLower
  let stem := if k.endsWith ".zst" then (leaf.dropEnd 4).toString
              else if k.endsWith ".zstd" then (leaf.dropEnd 5).toString
              else if k.endsWith ".tzst" then (leaf.dropEnd 5).toString ++ ".tar"
              else leaf ++ "~"
  if stem == "" || stem == "." || stem == ".." then "Content" else stem

def decode (name : String) (bs : Bytes) (o : Options) : Except String Archive := do
  let _ := o
  let a := bs.toArray
  let data ← unpack a (64*1024*1024)
  let e : Entry := {name := memberName name, size := data.size, data := data.data.toList}
  return {format := "zstd", size := a.size, entries := [e]}

end Seven.Zstd

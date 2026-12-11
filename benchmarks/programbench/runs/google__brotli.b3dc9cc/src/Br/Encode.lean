import LojitaCtx.Posix.Types
import Br.Types
import Br.EncodeBits
import Br.EncodeCommand
import Br.EncodeBlock
import Br.EncodeLZ
import Br.EncodeOptimal
import Br.EncodeMath
namespace Br.Encode

open Br.Types Br.EncodeBits Br.EncodeCommand Br.EncodeBlock Br.EncodeLZ

def effectiveWindow (opt : Opt) (size : Nat) (knownSize : Bool) : Nat :=
  let win := opt.window.getD 0
  let cap := if opt.largeWindow && opt.quality ≥ 3 then 30 else 24
  let defaultWin := if knownSize then fitWindow size else 24
  max (if opt.quality ≤ 1 then 18 else 10) (min cap (if win == 0 then defaultWin else win))

def streamHeader (opt : Opt) (lgwin : Nat) : Writer :=
  let w := window lgwin
  if opt.comment.isEmpty then w else metadata w opt.comment

private def capacity (q lgwin : Nat) : Nat :=
  if q ≤ 1 then 1 <<< min 20 lgwin
  else 1 <<< min 24 (1 + max lgwin (if q ≤ 3 then 14 else 16))

/-- Cheap preflight for the high-literal branch where the HQ parser flushes
    before the ordinary metadata-length cap. Test both byte spread and
    collisions in sampled 3-byte keys. -/
private def unstructured (s : Octets) (start stop : Nat) : Bool := Id.run do
  let n := min 2048 (stop-start)
  if n < 2048 then return false
  let mut hist := Array.replicate 256 0
  let mut seen := Array.replicate 4096 false
  let mut col := 0
  for j in [0:n] do
    let i := start + (stop-start-2)*j/n
    let b := s[i]!.toNat
    hist := hist.modify b (·+1)
    let h := (b*251 + s[i+1]!.toNat*61 + s[i+2]!.toNat) % 4096
    if seen[h]! then col := col+1
    seen := seen.set! h true
  return col < 800 && hist.all (· < 36)

private def keyFour (s : Octets) (i : Nat) : UInt32 :=
  (s[i]!.toNat ||| (s[i+1]!.toNat <<< 8) ||| (s[i+2]!.toNat <<< 16) ||| (s[i+3]!.toNat <<< 24)).toUInt32

/-- Only bypass the full entropy trial when the sampled byte contexts have
    near-uniform entropy *and* a scan for repeated substrings finds none. A
    repeated window of high-entropy data shouldn't be mistaken for noise. -/
private def noiseBlock (s : Octets) (start n window : Nat) : Bool := Id.run do
  if n < 8192 then return false
  let mut hist := Array.replicate 8 (Array.replicate 256 0)
  let mut same := 0
  for k in [0:8192] do
    let i := start+1+(n-1)*k/8192
    let p := s[i-1]!.toNat
    let b := s[i]!.toNat
    if b == p then same := same+1
    hist := hist.modify (p/32) (fun h => h.modify b (·+1))
  if same > 128 || hist.foldl (fun a h => a + Br.EncodeMath.entropy h) 0 < 7.70*8192.0 then return false
  let base := start - window
  let step := max 8 ((start-base)/65536)
  let mut history := Array.replicate (if start > 0 then 65536 else 0) 0
  for k in [0:(start-base)/step] do
    let i := base+k*step
    let bucket := ((keyFour s i * 0x1E35A7BD) >>> 16).toNat
    history := history.set! bucket (i+1)
  let mut table := Array.replicate 65536 0
  for i in [start:start+n-7] do
    let key := keyFour s i
    let bucket := ((key * 0x1E35A7BD) >>> 16).toNat
    if start > 0 then
      let prev := history[bucket]!
      if prev != 0 && i-prev+1 ≤ window && key == keyFour s (prev-1) && keyFour s (i+4) == keyFour s (prev+3) then return false
    let prev := table[bucket]!
    if prev != 0 && key == keyFour s (prev-1) && keyFour s (i+4) == keyFour s (prev+3) then return false
    if i%8 == 0 then table := table.set! bucket (i+1)
  return true

/-- General compressor; lookup captures a static dictionary index (or use
    noWords). The raw shared LZ77 dictionary is indexed separately. -/
def encodeWith (lookup : WordFinder) (opt : Opt) (dictionary src : Octets)
    (knownSize : Bool) : Octets := Id.run do
  let q := min 11 opt.quality
  let win := effectiveWindow opt src.size knownSize
  let mut w := streamHeader opt win
  if src.isEmpty then return (lastEmpty w).finish
  let cap := capacity q win
  if q ≤ 1 && src.size < (if q == 0 then 64 else 20) then return storedStream w src cap
  let dict := prepareDictionary dictionary q
  let mut h : Cache := {}
  let mut pos := 0
  let mut needEnd := true
  for _ in [0:src.size] do
    let mut n := min cap (src.size-pos)
    let unit := 1 <<< max 16 (min 18 win)
    let earlyCap := (cap/8/unit+1)*unit
    let trialN := if q ≥ 10 then min n earlyCap else n
    let highEntropy := dict.data.isEmpty && trialN ≥ 8192 && unstructured src pos (pos+trialN)
    if highEntropy && noiseBlock src pos trialN ((1 <<< win)-16) then
      n := trialN
      w := storedBlock w (src.extract pos (pos+n))
      pos := pos+n
      if pos == src.size then break
      continue
    let cmds := if q ≥ 10 && n ≤ 8192 then Br.EncodeOptimal.plan lookup dict src pos n q win h
      else parse lookup dict src pos n q win h
    let last := pos+n == src.size && q > 1
    let (cw,nextCache) := compressed w q win src pos n cmds last h
    let bytes := (cw.bitSize+7)/8 - w.out.size
    if bytes > n+4 then
      w := storedBlock w (src.extract pos (pos+n))
    else
      w := cw
      h := nextCache
      needEnd := !last
    pos := pos+n
    if pos == src.size then break
  return (if needEnd then lastEmpty w else w).finish

def encode (opt : Opt) (dictionary src : Octets) (knownSize : Bool) : Octets :=
  encodeWith noWords opt dictionary src knownSize

end Br.Encode


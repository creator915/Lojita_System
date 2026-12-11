import Ztool.Types
import Ztool.Entropy
import Ztool.Literals
import Ztool.Sequences
namespace Ztool.Decode

open Ztool.Types Ztool.Entropy Ztool.Literals Ztool.Sequences

-- The result is an in-memory Array, not a streaming sink. Bound its total
-- decoded length separately from both the window and per-block limits.
def outputCap : Nat := 64*1024*1024

private def windowLimit (o : Options) : Nat :=
  if o.memLimit > 0 then o.memLimit else
  match o.longLog with
  | none => 128*1024*1024
  | some k => 1 <<< min 42 k

private structure DictCtx where
  id : Nat := 0
  start : Nat := 0
  tree : Huff := {}
  tabs : Tables := {}
  reps : Reps := {}

private def dictionary (d : Data) (asPrefix : Bool) : Result DictCtx := do
  if asPrefix || d.size < 8 || getLE d 0 4 != 0xec30a437 then return {}
  if d.size < 8 then throw formatError
  let id := getLE d 4 4
  if id == 0 then throw formatError
  let (tree,p) ← readTree d 8 d.size
  let (off,p) ← readFse d p d.size 8 31
  let (ml,p) ← readFse d p d.size 9 52
  let (ll,p) ← readFse d p d.size 9 35
  let start := p+12
  if start > d.size then throw formatError
  let reps : Reps := ⟨getLE d p 4,getLE d (p+4) 4,getLE d (p+8) 4⟩
  for n in #[reps.a,reps.b,reps.c] do
    if n == 0 || n > d.size-start then throw formatError
  return ⟨id,start,tree,⟨ll,off,ml⟩,reps⟩

def dictValid (d : Data) (asPrefix : Bool) : Bool :=
  match dictionary d asPrefix with
  | .ok _ => true
  | .error _ => false

private structure Header where
  window : Nat
  size : Option Nat
  checksum : Bool
  nextPos : Nat

private def readHeader (o : Options) (d : Data) (p dictId : Nat) : Result Header := do
  if p ≥ d.size then throw "premature"
  let flags := octet d p
  if flags &&& 8 != 0 then throw "Unsupported frame parameter"
  let single := flags &&& 32 != 0
  let dicBytes := (#[0,1,2,4] : Array Nat)[flags%4]?.getD 0
  let sc := flags/64
  let sizeBytes := if sc == 0 then (if single then 1 else 0) else 1 <<< sc
  let dictPos := p+1 + (if single then 0 else 1)
  let sizePos := dictPos+dicBytes
  let q := sizePos+sizeBytes
  if q > d.size then throw "premature"
  let id := getLE d dictPos dicBytes
  if id != 0 && id != dictId then throw "Dictionary mismatch"
  let n := getLE d sizePos sizeBytes + (if sizeBytes == 2 then 256 else 0)
  let w := octet d (p+1)
  let base := 1 <<< (10+w/8)
  let window := if single then n else base + base/8*(w%8)
  if window > windowLimit o then throw memError
  return ⟨window,if sizeBytes == 0 then none else some n,flags &&& 4 != 0,q⟩

private def readFrame (o : Options) (d dict : Data) (p budget : Nat) (ctx : DictCtx) :
    Result (Data × Nat) := do
  let h ← readHeader o d p ctx.id
  if h.size.getD 0 > budget then throw memError
  let blockMax := min h.window 131072
  let mut pos := h.nextPos
  let mut out := #[]
  let mut tree := ctx.tree
  let mut tabs := ctx.tabs
  let mut reps := ctx.reps
  for _ in [:(d.size-h.nextPos)/3+1] do
    if pos+3 > d.size then throw "premature"
    let bh := getLE d pos 3
    let kind := bh/2 % 4
    let n := bh/8
    if kind == 3 || n > blockMax then throw formatError
    let start := pos+3
    let stop := start + (if kind == 1 then 1 else n)
    if stop > d.size then throw "premature"
    let upper := out.size+blockMax
    let limit := min upper (h.size.getD upper)
    if kind < 2 then
      if out.size+n > limit then throw formatError
      if out.size+n > budget then throw memError
      if kind == 0 then out := copyRange out d start stop
      else
        let b := d[start]?.getD 0
        for _ in [:n] do out := out.push b
    else
      let lit ← readLiterals d start stop (limit-out.size) tree
      let (out',tabs',reps') ← readSequences d lit.nextPos stop lit.bytes out dict
        h.window limit budget tabs reps ctx.start
      out := out'
      tree := lit.tree
      tabs := tabs'
      reps := reps'
    pos := stop
    if bh % 2 != 0 then
      if h.size.getD out.size != out.size then throw formatError
      if h.checksum then
        if pos+4 > d.size then throw "premature"
        if o.check then
          if (xxh64 out).toNat % 4294967296 != getLE d pos 4 then
            throw "Restored data doesn't match checksum"
        pos := pos+4
      return (out,pos)
  throw "premature"

def decode (o : Options) (src dict : Data) : Except String Data := do
  if src.size < 4 then throw "read"
  let ctx ← match dictionary dict o.patch with
    | .ok v => pure v
    | .error _ => throw "Dictionary is corrupted"
  let mut pos := 0
  let mut out := #[]
  for _ in [:src.size/8+1] do
    if pos == src.size then return out
    if pos+4 > src.size then throw "read"
    let magic := getLE src pos 4
    if magic == 0xfd2fb528 then
      let (frame,nextPos) ← readFrame o src dict (pos+4) (outputCap-out.size) ctx
      out := if out.isEmpty then frame else copyRange out frame 0 frame.size
      pos := nextPos
    else if magic/16 == 0x184d2a5 then
      if pos+8 > src.size then throw "premature"
      pos := pos+8 + getLE src (pos+4) 4
      if pos > src.size then throw "premature"
    else throw "unsupported"
  if pos == src.size then return out
  throw "premature"

end Ztool.Decode

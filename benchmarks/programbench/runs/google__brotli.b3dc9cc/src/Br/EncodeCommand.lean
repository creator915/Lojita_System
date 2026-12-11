import LojitaCtx.Posix.Types
namespace Br.EncodeCommand

/-- LZ77 command for a contiguous span of the source. insertLen counts bytes from
    the previous command's end. copyLen counts produced bytes. For a transformed
    word, set wordLen to its untransformed length and distance to its RFC distance;
    such a reference must not update the distance cache. A literal-only tail
    has copyLen = 0 and no distance. -/
structure Command where
  insertLen : Nat
  copyLen : Nat := 0
  distance : Nat := 0
  wordLen : Option Nat := none
  deriving Inhabited, Repr

structure Cache where
  a : Nat := 4
  b : Nat := 11
  c : Nat := 15
  d : Nat := 16
  deriving Inhabited, Repr

def Cache.push (h : Cache) (x : Nat) : Cache := ⟨x,h.a,h.b,h.c⟩

/-- The first four codes reuse a previous distance; the next twelve encode
    small offsets from the two most recent distances. -/
def Cache.lookup (h : Cache) (d : Nat) : Nat :=
  if d == h.a then 0 else if d == h.b then 1 else if d == h.c then 2 else if d == h.d then 3
  else if d+3 ≥ h.a && h.a+3 ≥ d then
    if d < h.a then 2+2*(h.a-d) else 3+2*(d-h.a)
  else if d+3 ≥ h.b && h.b+3 ≥ d then
    if d < h.b then 8+2*(h.b-d) else 9+2*(d-h.b)
  else 15+d

structure Field where
  sym : Nat
  width : Nat := 0
  extra : Nat := 0
  deriving Inhabited, Repr

def insBases : Array Nat :=
  #[0,1,2,3,4,5,6,8,10,14,18,26,34,50,66,98,130,194,322,578,1090,2114,6210,22594]

def insWidths : Array Nat :=
  #[0,0,0,0,0,0,1,1,2,2,3,3,4,4,5,5,6,7,8,9,10,12,14,24]

def copyBases : Array Nat :=
  #[2,3,4,5,6,7,8,9,10,12,14,18,22,30,38,54,70,102,134,198,326,582,1094,2118]

def copyWidths : Array Nat :=
  #[0,0,0,0,0,0,0,0,1,1,2,2,3,3,4,4,5,5,6,7,8,9,10,24]

def getLength (bases widths : Array Nat) (x : Nat) : Field := Id.run do
  for i in [0:bases.size] do
    let j := bases.size-1-i
    let base := bases[j]!
    if base ≤ x then return ⟨j,widths[j]!,x-base⟩
  return ⟨0,0,0⟩

def commandSymbol (i c : Nat) (same : Bool) : Nat :=
  let lo := (i%8)*8 + c%8
  if same && i < 8 && c < 16 then 64*(c/8) + lo
  else (#[2,3,6,4,5,8,7,9,10] : Array Nat)[3*(i/8)+c/8]! * 64 + lo

structure Params where
  postBits : Nat := 0
  direct : Nat := 0
  deriving Inhabited, Repr

def Params.alphabet (p : Params) (large : Bool) : Nat :=
  16 + p.direct + ((if large then 124 else 48) <<< p.postBits)

/-- Re-encode a cache or full distance code using the block distance parameters. -/
def Params.pack (p : Params) (code : Nat) : Field :=
  let top := 16+p.direct
  if code < top then ⟨code,0,0⟩ else
  let x := code-top
  let k := p.postBits
  let high := (x >>> k) + 4
  let n := high.log2 - 1
  let half := (high >>> n) - 2
  let hcode := 2*(n-1) + half
  ⟨top + (hcode <<< k) + x%(1 <<< k), n, high% (1 <<< n)⟩

/-- Offset and fields for one command before distance-parameter selection. -/
structure Token where
  literalStart : Nat
  insertLen : Nat
  ins : Field
  copy : Field
  symbol : Nat
  dist : Option Nat := none
  deriving Inhabited, Repr

def tokens (commands : Array Command) (start : Nat := 0) (cache : Cache := {}) :
    Array Token × Cache := Id.run do
  let mut pos := start
  let mut h := cache
  let mut ts := #[]
  for cmd in commands do
    let i := getLength insBases insWidths cmd.insertLen
    let c := getLength copyBases copyWidths
      (cmd.wordLen.getD (if cmd.copyLen == 0 then 4 else cmd.copyLen))
    let dc := if cmd.wordLen.isSome then 15+cmd.distance else h.lookup cmd.distance
    let sym := commandSymbol i.sym c.sym (cmd.copyLen != 0 && dc == 0)
    let d := if cmd.copyLen != 0 && sym ≥ 128 then some dc else none
    ts := ts.push ⟨pos,cmd.insertLen,i,c,sym,d⟩
    pos := pos + cmd.insertLen + cmd.copyLen
    if dc != 0 && cmd.copyLen != 0 && cmd.wordLen.isNone then h := h.push cmd.distance
  return (ts,h)

end Br.EncodeCommand


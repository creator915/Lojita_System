import LojitaCtx.Posix.Types
namespace Seven.FlateBits
open LojitaCtx.Posix

-- Entries are in symbol order. Codewords are canonical, but reversed for
-- packing into an LSB-first byte stream.
structure Code where
  bits : Nat := 0
  len : Nat := 0
  deriving Inhabited

def reverseN (n v : Nat) : Nat :=
  (List.range n).foldl (fun acc i => acc * 2 + ((v >>> i) &&& 1)) 0

def canonical (lengths : Array Nat) : Array Code := Id.run do
  let mut counts := Array.replicate 16 0
  for n in lengths do
    if n != 0 then counts := counts.modify n (· + 1)
  let mut next := Array.replicate 16 0
  for n in [1:16] do
    next := next.set! n ((next[n-1]! + counts[n-1]!) * 2)
  let mut codes := #[]
  for n in lengths do
    if n == 0 then codes := codes.push {}
    else
      let v := next[n]!
      codes := codes.push ⟨reverseN n v, n⟩
      next := next.set! n (v+1)
  return codes

def fixedLit : Array Nat :=
  Array.replicate 144 8 ++ Array.replicate 112 9 ++ Array.replicate 24 7 ++ Array.replicate 8 8

def fixedDist : Array Nat := Array.replicate 32 5

def lenBase : Array Nat :=
  #[3,4,5,6,7,8,9,10,11,13,15,17,19,23,27,31,35,43,51,59,67,83,99,115,131,163,195,227,258]

def lenExtra : Array Nat :=
  #[0,0,0,0,0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4,5,5,5,5,0]

def distBase : Array Nat :=
  #[1,2,3,4,5,7,9,13,17,25,33,49,65,97,129,193,257,385,513,769,1025,1537,2049,3073,4097,6145,8193,12289,16385,24577]

def distExtra : Array Nat :=
  #[0,0,0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,7,8,8,9,9,10,10,11,11,12,12,13,13]

def clenOrder : Array Nat := #[16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15]

end Seven.FlateBits

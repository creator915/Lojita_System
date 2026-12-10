import Tuc.Types
import Tuc.Split
import Tuc.Cut
namespace Tuc.Records
open Tuc.Types

structure State where
  tailRev : B := []
  ends : Tuc.Cut.Endpoints := #[]

private def scan (c : Config) (sep : UInt8) (ends : Tuc.Cut.Endpoints) : B → B → List B → State × Result
  | [], tailRev, outRev => (⟨tailRev,ends⟩,{out := outRev.reverse.flatten})
  | x :: xs, tailRev, outRev =>
    if x != sep then scan c sep ends xs (x::tailRev) outRev
    else
      let payload := if !c.zero && tailRev.head? == some 13 then tailRev.drop 1 else tailRev
      let (ends',r) := Tuc.Cut.stepRecord c ends payload.reverse
      if r.code == 0 then scan c sep ends' xs [] (r.out::outRev)
      else if r.code == 134 then ({},r)
      else ({},{r with out := (r.out::outRev).reverse.flatten})

def feed (c : Config) (s : State) (chunk : B) : State × Result :=
  scan c (Tuc.Cut.term c) s.ends chunk s.tailRev []

def finish (c : Config) (s : State) : Result :=
  if s.tailRev.isEmpty then {} else (Tuc.Cut.stepRecord c s.ends s.tailRev.reverse).2

end Tuc.Records

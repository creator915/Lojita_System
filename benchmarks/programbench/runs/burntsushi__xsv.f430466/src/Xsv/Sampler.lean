import Xsv.Types
import Xsv.Csv
import Xsv.RowRandom
namespace Xsv.Sampler
open Xsv.Types

structure Store where
  header : Rows := []
  slots : Array Row := #[]
  seen : Nat := 0
  gen : Xsv.RowRandom.Stream
  msg : String := ""

def start (a : Args) : Store :=
  {gen := Xsv.RowRandom.seeded (UInt64.ofNat (a.num "seed"))}

def append (k width : Nat) (noHead : Bool) (s : Store) (entry : Row × (Nat × Nat)) : Store :=
  let (r,ln,off) := entry
  if !s.msg.isEmpty then s
  else if s.seen == 0 && !noHead then {s with header := [r], seen := 1}
  else
    let i := s.seen - (if noHead then 0 else 1)
    let (j,g) := if i < k || k == 0 then (i,s.gen) else Xsv.RowRandom.uniform s.gen (i+1)
    let s' := {s with gen := g, seen := s.seen+1}
    if j >= k then s'
    else if r.length != width then
      {s' with msg := s!"CSV error: record {s.seen} (line: {ln}, byte: {off}): found record with {r.length} fields, but the previous record has {width} fields"}
    else if i < k then {s' with slots := s'.slots.push r}
    else {s' with slots := s'.slots.setIfInBounds j r}

def consume (a : Args) (s : Store) (p : Csv.Scan) : Store :=
  let k := (a.pos.headD "").toNat?.getD 0
  (p.rowsRev.zip (p.linesRev.zip p.startsRev)).foldr (fun entry acc => append k p.width a.noHead acc entry) s

def result (s : Store) : Output :=
  if !s.msg.isEmpty then fail s.msg (csv s.header)
  else {out := csv (s.header ++ s.slots.toList)}

end Xsv.Sampler

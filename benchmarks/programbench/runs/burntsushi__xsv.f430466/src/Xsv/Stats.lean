import Xsv.Types
import Xsv.Text
import Xsv.StatsColumn
import Xsv.StatsFreq
namespace Xsv.Stats
open Xsv.Types

structure Params where
  keys : List Nat
  labels : Row
  asc : Bool
  skip : Bool
  limit : Nat
  opts : StatsColumn.Options
  chunk : Nat

inductive Acc where
  | stats (cs : List StatsColumn.Column)
  | freq (fs : List StatsFreq.Table)

def Acc.row (p : Params) (row : Row) : Acc → Acc
  | .stats cs =>
    let arr := row.toArray
    .stats (List.zipWith (fun i c => StatsColumn.observe p.opts c (arr[i]?.getD [])) p.keys cs)
  | .freq fs =>
    let arr := row.toArray
    .freq (List.zipWith (fun i t =>
      let v := Text.trimmed (arr[i]?.getD [])
      if p.skip && v.isEmpty then t else StatsFreq.addCount t v 1) p.keys fs)

def Acc.merge (u v : Acc) : Acc :=
  match u, v with
  | .stats a, .stats b => .stats (List.zipWith StatsColumn.combine a b)
  | _, _ => v

def Acc.output (p : Params) : Acc → Rows
  | .stats cs =>
    StatsColumn.headings p.opts :: List.zipWith (StatsColumn.cells p.opts) cs p.labels
  | .freq fs =>
    [b "field",b "value",b "count"] :: (List.zipWith (fun label t => StatsFreq.rows p.asc p.limit label t) p.labels fs).flatten

structure Fold where
  p : Params
  emptyAcc : Acc
  acc : Acc
  prev : Option Acc := none
  inChunk : Nat := 0

def Fold.init (select : Selector) (a : Args) (header : Row) (chunk : Nat) : Except String Fold := do
  let ix ← select (a.val "select") header a.noHead
  let isFreq := a.cmd == "frequency"
  let nums := if isFreq then a.noHead else (if a.has "toggle-on" then a.has "original-no-headers" else a.noHead)
  let labels := ix.zipIdx.map fun (i,j) => if nums then b (toString (if isFreq then j+1 else j)) else header[i]?.getD []
  let keys := if isFreq then ix.mergeSort.eraseDups else ix
  let p := {keys, labels, asc := a.has "asc", skip := a.has "no-nulls", limit := a.num "limit" 10,
            opts := StatsColumn.options a, chunk := if isFreq then 0 else chunk}
  let base := if isFreq then Acc.freq (keys.map (StatsFreq.fresh (a.num "frequency-salt"))) else Acc.stats (keys.map (fun _ => {}))
  return {p := p, emptyAcc := base, acc := base}

def Fold.add (s : Fold) (r : Row) : Fold :=
  if s.p.chunk > 0 && s.inChunk == s.p.chunk then
    {s with prev := some (s.prev.elim s.acc (fun v => v.merge s.acc)),
            acc := s.emptyAcc.row s.p r, inChunk := 1}
  else {s with acc := s.acc.row s.p r, inChunk := s.inChunk+1}

inductive Session where
  | initial
  | active (s : Fold)
  | failed (msg : String)

def ingest (sel : Selector) (a : Args) (chunk : Nat) (st : Session) (rs : Rows) : Session :=
  match st with
  | .failed _ => st
  | .active s => .active (rs.foldl Fold.add s)
  | .initial =>
    match rs with
    | [] => st
    | h::rest =>
      match Fold.init sel a h chunk with
      | .error msg => .failed msg
      | .ok s => .active ((if a.noHead then rs else rest).foldl Fold.add s)

def emit (s : Fold) : Output :=
  let combined := s.prev.elim s.acc (fun v => v.merge s.acc)
  {out := csv (combined.output s.p)}

def result (sel : Selector) (a : Args) (s : Session) (err : String) : Output :=
  match s with
  | .failed msg => fail msg
  | .active f => if err.isEmpty then emit f else fail err
  | .initial =>
    if !err.isEmpty then fail err else
    match Fold.init sel a [] 0 with
    | .ok emptyFold => emit emptyFold
    | .error msg => fail msg

def run (sel : Selector) (a : Args) (d : Data) : Output :=
  let chunk := if d.indexed then (d.body a).length / (a.num "jobs" 1) else 0
  result sel a (ingest sel a chunk .initial d.rows) d.err

end Xsv.Stats

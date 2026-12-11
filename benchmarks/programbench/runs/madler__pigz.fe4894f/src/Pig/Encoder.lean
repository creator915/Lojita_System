import Pig.Types
import Pig.Match
import Pig.Stored
import Pig.Trees
import Pig.Zopf
namespace Pig.Encoder
open Pig.Types Pig.Trees

private def flushBoundary (w : Bits) (independent : Bool) : Bits := Id.run do
  if independent then return emitStored (emitStored w ByteArray.empty 0 0 false) ByteArray.empty 0 0 false
  if w.count % 2 == 1 then return emitStored w ByteArray.empty 0 0 false
  let mut w := w
  for _ in [:3] do
    if w.count == 0 then break
    w := emit w #[] ByteArray.empty 0 0 false
  return w

private def compressJob (cfg : Opts) (a : ByteArray) (base : Nat) (stops : Array Nat) : ByteArray := Id.run do
  if cfg.level == 0 then
    let mut w := ByteArray.empty
    let mut p := base
    for e in stops do
      w := Pig.Stored.buildChunk cfg a p (e-p) (e == a.size) w
      p := e
    return w
  if cfg.level == 11 then
    let mut out := ByteArray.empty
    let mut p := base
    for e in stops do
      let final := e == a.size
      let bits := Pig.Zopf.compress cfg a p (e-p) (if cfg.independent then 0 else min 32768 p) final
      let packed := if final then align bits else flushBoundary bits cfg.independent
      out := out ++ packed.bytes
      p := e
    return out
  let bs := Pig.Match.tokenizeJob cfg a base stops
  let mut w : Bits := {}
  for i in [:bs.size] do
    let b := bs[i]!
    let last := b.start+b.len == a.size && i+1 == bs.size
    w := emit w b.tokens a b.start b.len last
    if b.sync then w := flushBoundary w cfg.independent
  return (align w).bytes

structure Job where
  start : Nat
  stops : Array Nat
  deriving Inhabited

private def plan (cfg : Opts) (input : ByteArray) : Array Job := Id.run do
  let cuts := Pig.Match.cutPositions cfg input
  if cfg.processes == 1 then return #[⟨0,cuts⟩]
  let mut jobs := #[]
  let mut base := 0
  let mut last := 0
  let mut group := #[]
  let capacity := max 1 (cfg.blockKiB*1024)
  for e in cuts do
    if e-base > capacity && !group.isEmpty then
      jobs := jobs.push ⟨base, group⟩
      base := last
      group := #[]
    group := group.push e
    last := e
  return jobs.push ⟨base,group⟩

private def runJobs (cfg : Opts) (input : ByteArray) (jobs : Array Job) : ByteArray := Id.run do
  if jobs.size == 1 then return compressJob cfg input jobs[0]!.start jobs[0]!.stops
  let width := max 1 (min 32 cfg.processes)
  let mut out := ByteArray.empty
  for batch in [:((jobs.size+width-1)/width)] do
    let mut work : Array (Task ByteArray) := #[]
    for i in [batch*width:min jobs.size ((batch+1)*width)] do
      let j := jobs[i]!
      work := work.push (Task.spawn (fun _ => compressJob cfg input j.start j.stops))
    for task in work do out := out ++ task.get
  return out
def deflate (cfg : Opts) (input : ByteArray) : ByteArray :=
  runJobs cfg input (plan cfg input)

/-- A bounded group of whole pigz blocks. For a nonterminal group a sentinel
    lives beyond its final stop: it is consulted only in the BFINAL decision. -/
def batch (cfg : Opts) (history payload : ByteArray) (isFinal : Bool) : ByteArray := Id.run do
  let cap := max 1 (cfg.blockKiB*1024)
  let endPos := history.size + payload.size
  let mut jobs := #[]
  for i in [:max 1 ((payload.size+cap-1)/cap)] do
    let p := history.size+i*cap
    jobs := jobs.push ⟨p, #[min (p+cap) endPos]⟩
  let data := history ++ payload
  return runJobs cfg (if isFinal then data else data.push 0) jobs

end Pig.Encoder

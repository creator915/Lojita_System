import Tuc.Types
import Tuc.Bounds
import Tuc.Cli
import Tuc.Records
import Tuc.ByteCut
import Tuc.Streams
import Tuc.Fixed
import Tuc.Runtime
namespace Tuc.Pipeline
open Tuc.Types

inductive State where
  | record (s : Tuc.Records.State)
  | whole (chunksRev : List B)
  | forward (s : Tuc.Streams.Forward)
  | fixed (s : Tuc.Fixed.State)
  | complete

def start (c : Config) : State :=
  if c.fixedMem.isSome then .fixed (Tuc.Fixed.start c)
  else if c.mode == .bytes then .whole []
  else match Tuc.Streams.start c with
    | some s => .forward s
    | none => .record {}

def feed (c : Config) (s : State) (chunk : B) : State × Result :=
  match s with
  | .record t =>
    let (t',r) := Tuc.Records.feed c t chunk
    (.record t',r)
  | .whole xs => (.whole (chunk::xs),{})
  | .forward f =>
    let (f',out) := Tuc.Streams.feed f chunk
    if f'.done then
      let r := Tuc.Streams.finish f'
      (.complete,{r with out := out ++ r.out})
    else (.forward f',{out})
  | .fixed f =>
    let (f',r) := Tuc.Fixed.feed c f chunk
    (.fixed f',r)
  | .complete => (.complete,{})

def finish (c : Config) : State → Result
  | .record t => Tuc.Records.finish c t
  | .whole xs => Tuc.ByteCut.run c xs.reverse.flatten
  | .forward f => Tuc.Streams.finish f
  | .fixed f => Tuc.Fixed.finish c f
  | .complete => {}

def driver (ready : Config → Except String Config) : Tuc.Runtime.Driver State where
  parse := Tuc.Cli.parseRaw Tuc.Bounds.parse
  configure := ready
  start := start
  feed := feed
  finish := finish
  finished := fun | .complete => true | _ => false

end Tuc.Pipeline

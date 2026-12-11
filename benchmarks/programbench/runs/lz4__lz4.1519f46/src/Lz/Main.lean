import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import Lz.Types
import Lz.Block
import Lz.Frame
import Lz.Decode
import Lz.Args
import Lz.Listing
import Lz.Bench
import Lz.Platform
import Lz.Pool
import Lz.Files
import Lz.Driver
namespace Lz.Main

open LojitaCtx.Posix Lz.Types Lz.Platform

def encode (cfg : Config) (known : Bool) (dict data : Buf) : Action Buf := letI := actionMonad; do
  let parts ← Lz.Pool.encode cfg cfg.threads dict data
  match parts with
  | some records => return Lz.Frame.wrapPieces cfg known data records
  | none => return Lz.Frame.encode Lz.Block.compress cfg known dict data

def command : Lz.Driver.Command where
  codec := ⟨encode, Lz.Decode.decode⟩
  parse := Lz.Args.parseWithTrailer
  list := Lz.Listing.run
  bench := fun cfg dict => Lz.Bench.runTimed (fun c _ data => Lz.Block.compress c dict data) (Lz.Decode.unpack dict) cfg
  shortUsage := Lz.Args.shortUsage
  version := Lz.Args.version

def select (ordinary : Action UInt32) : Action UInt32 := letI := actionMonad; do
  let exe ← perform (.getAttr .argv0) hEnv
  if let .ok name := exe then
    if str name == Lz.Pool.workerName then
      let .ok av ← perform (.getAttr .args) hEnv | return 1
      return ← Lz.Pool.work Lz.Frame.piece (av.map str)
  return ← ordinary

def app := runAction (select (Lz.Driver.execute command))

end Lz.Main

import LojitaCtx.Posix.Program
import LojitaCtx.Posix.Types
import Pig.Types
import Pig.Cli
import Pig.Zone
import Pig.Files
import Pig.Pipe
import Pig.Encoder
import Pig.Wrap
import Pig.Inflate
import Pig.Reader
namespace Pig.Main
open Pig.Types Pig.Files
def encode (z : Pig.Zone.Info) (cfg : Opts) (input : ByteArray) (f : Option String) (mtime now mode : Nat) :=
  Pig.Wrap.encodeAt (Pig.Zone.localStamp z) cfg input (Pig.Encoder.deflate cfg input) f mtime now mode
def decode (z : Pig.Zone.Info) (cfg : Opts) (b : ByteArray) (path : String) (now : Nat) (first : Bool) : ProductData :=
  let r := Pig.Reader.readWithZone z now cfg b path 0 first
    (fun data off => let res := Pig.Inflate.inflate data off; (res.out,res.next,res.error))
    Pig.Wrap.crc32 Pig.Wrap.adler32
  ⟨r.data, r.storedName, r.stamp, r.listing, r.err, r.code, r.accepted⟩

def streamOps (z : Pig.Zone.Info) (cfg : Opts) (file : Option String) (mtime now : Nat) : Pig.Pipe.Ops :=
  let wall := Pig.Zone.localStamp z
  { head := Pig.Wrap.headAt wall cfg file mtime now
    batch := (max 1 (cfg.blockKiB*1024)) * (max 1 (min cfg.processes 4))
    history := if cfg.independent then 0 else 32768
    seed := Pig.Wrap.checkSeed cfg
    update := Pig.Wrap.updateCheck cfg
    chunk := Pig.Encoder.batch cfg
    tail := Pig.Wrap.tailAt wall cfg file mtime now }

def app := machine Pig.Cli.parseFrom { encode, decode, streamOps }
end Pig.Main

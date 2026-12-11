import Br.Types
import Br.Unix
import Br.Command
import Br.Args
import Br.DictData
import Br.Words
import Br.Entropy
import Br.Decode
import Br.EncodeBits
import Br.Encode
import Br.Pack
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
namespace Br.Main
open Br.Types Br.EncodeBits

def process (o : Opt) (dict src : Octets) (known : Bool) : Br.Command.Product :=
  if o.mode == .compress then
    { data := Br.Pack.compress o dict src known }
  else
    let r := Br.Decode.decode o dict src
    { data := r.data, ok := r.ok, diagnostic := r.reason, extras := r.extras }

def app := Br.Command.machine Br.Args.parse process

end Br.Main





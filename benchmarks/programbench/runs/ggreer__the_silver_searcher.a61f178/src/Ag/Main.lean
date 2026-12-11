import Ag.Types
import Ag.Runtime
import Ag.Driver
import Ag.Cli
import Ag.Pattern
import Ag.Walk
import Ag.Render
import Ag.Compressed
import Ag.Xz
import LojitaCtx.Posix.Program
namespace Ag.Main
open Ag.Types Ag.Driver

def compiler (o : Options) : Except String Find := do
  let p ← Ag.Pattern.compile o
  return Ag.Pattern.findAll p

def expand (d : ByteArray) : Option ByteArray :=
  (Ag.Compressed.decompress d).orElse fun _ => Ag.Xz.decompress d

def app := application Ag.Cli.parse compiler Ag.Walk.enumerate Ag.Render.render expand

end Ag.Main

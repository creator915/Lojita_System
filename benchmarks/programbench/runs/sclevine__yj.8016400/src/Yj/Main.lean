import Yj.Types
import Yj.Cli
import Yj.Input
import Yj.Runner
import Yj.Convert
import Yj.Json
import Yj.Yaml
import Yj.YamlOut
import Yj.Toml
import Yj.Hcl
namespace Yj.Main
open Yj.Types Yj.Cli

def convert (m : Mode) (data : ByteArray) : Except String String := do
  let s ← Yj.Input.decode m.srcFmt data
  let v ← match m.srcFmt with
    | 't' => Yj.Toml.parse m.opts s
    | 'c' => Yj.Hcl.parse m.opts s
    | 'j' => Yj.Json.parse m.opts s
    | _ => Yj.Yaml.parse m.opts s
  if let .absent := v then return ""
  let v := Yj.Convert.prepare m v
  match m.dstFmt with
  | 'y' => Yj.YamlOut.write m.opts v
  | 't' => Yj.Toml.write m.opts v
  | 'c' =>
    Yj.Convert.checkJsonOut 'c' v
    Yj.Hcl.write m.opts v
  | _ =>
    Yj.Convert.checkJsonOut 'j' v
    return renderJson m.opts v ++ "\n"

def app := Yj.Runner.machine convert

end Yj.Main

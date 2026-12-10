import Tuc.Types
import Tuc.Cli
import Tuc.Runtime
import Tuc.Pipeline
import Tuc.Regex
namespace Tuc.Main
open Tuc.Types

def prepare (raw : Config) : Except String Config := do
  let cfg ← Tuc.Cli.configure Tuc.Regex.parse raw
  let some pat := cfg.pattern | return cfg
  if cfg.regex.isNone || !(cfg.replaceDelim.any (fun rep => rep.contains 36)) then return cfg
  let rewrite ← Tuc.Regex.replacer pat
  let greedy ← if cfg.compress then some <$> Tuc.Regex.replacer ("(" ++ pat ++ ")+") else pure none
  return {cfg with regexReplace := some rewrite, regexCompress := greedy}

def app := Tuc.Runtime.machine (Tuc.Pipeline.driver prepare)

end Tuc.Main

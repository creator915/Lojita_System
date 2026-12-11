import Srgn.Types
import Srgn.Cli
import Srgn.Interpolation
import Srgn.Regex
import Srgn.Engine
import Srgn.Platform
import Srgn.Driver
import Srgn.Render
import Srgn.Language
import Srgn.LangPattern
import Srgn.Actions
import Srgn.Files
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.Types
namespace Srgn.Main
open Srgn.Types

def compileScope (cfg : Config) : Except Response Srgn.Regex.Program := do
  match Srgn.Files.checkGlob cfg with
  | .error e => throw {code:=2, err:=e}
  | .ok _ => pure ()
  match Srgn.Regex.compile (cfg.scope.getD ".*") (cfg.has "literal-string") with
  | .error e => throw {code:=1,err:=e}
  | .ok re => return re

def nameMatches (pat text : String) :=
  match Srgn.Regex.compile pat false with
  | .ok re => Srgn.Regex.isMatch re text
  | .error _ => false

def finish (cfg : Config) (re : Srgn.Regex.Program) : Except String Srgn.Engine.Pipeline := do
  for q in cfg.langs do
    if q.kind == "query" then
      let _ ← Srgn.LangPattern.parseQuery q.lang q.value.toList.toArray
  let replacement ← cfg.replacement.mapM (Srgn.Interpolation.escaped "replacement")
  let cfg := {cfg with replacement}
  return {
    scan := Srgn.Regex.findAll re
    region := Srgn.Language.ranges nameMatches
    action := Srgn.Actions.transform cfg
    render := Srgn.Render.render cfg
  }

def app := Srgn.Platform.run Srgn.Files.discover <| Srgn.Driver.launch Srgn.Cli.parse compileScope finish

end Srgn.Main

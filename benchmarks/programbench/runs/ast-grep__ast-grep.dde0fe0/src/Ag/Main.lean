import Ag.Types
import Ag.Cli
import Ag.Matcher
import Ag.Render
import Ag.Debug
import Ag.Driver
import Ag.Engine
import Ag.Lang
import Ag.Other
import Ag.Rules
namespace Ag.Main
open Ag.Types

def scanRules (o : Opts) (rs : Ag.Engine.RuleTexts) (ds : List Doc) : Except Reply (List Found) :=
  Ag.Rules.scan o rs ds Ag.Matcher.find Ag.Matcher.kinds Ag.Lang.canon Ag.Render.subst

def matchCase (rule input : Doc) : List Hit :=
  match scanRules {cmd := "scan", kv := [("stdin",""),("hint",""),("rule",rule.path)]} [(rule.path,rule.src)] [input] with
  | .error _ => []
  | .ok fs => fs.flatMap Found.hits

def backend : Ag.Engine.Backend where
  find := Ag.Matcher.find
  validate := Ag.Debug.validateWith
  debug := fun a b c d e f => Ag.Debug.debugWith a b c d e f
  warning := Ag.Debug.warning
  render := Ag.Render.render
  subst := Ag.Render.subst
  scan := scanRules
  other := Ag.Other.otherWith matchCase

def app := Ag.Driver.drive backend (Ag.Cli.parseWithLang (fun s => (Ag.Lang.canon s).isSome))

end Ag.Main

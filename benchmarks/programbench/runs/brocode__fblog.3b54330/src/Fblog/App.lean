import Fblog.Types
import Fblog.Cli
import Fblog.Config
import Fblog.ConfigError
import Fblog.Json
import Fblog.Normalize
import Fblog.Render
import Fblog.Line
import Fblog.Validate
import Fblog.Runtime
namespace Fblog.App

open Fblog.Types

def options (argv : List String) : Except (UInt32 × String × String) Fblog.Runtime.Plan :=
  (Fblog.Cli.parse argv).map fun p => ⟨p.input,p.config,fun base => Fblog.Cli.merge base p⟩

def configuration (s : String) : Except String Opts :=
  match Fblog.Config.parse s with
  | some cfg => .ok cfg
  | none => .error (Fblog.ConfigError.diagnose s)

def prepare (applyFilter : Opts → J → String × String × Bool) (o : Opts) : String → Emission :=
  let prepareFmt (name fmt : String) : J → Except String String :=
    match Fblog.Render.compile name fmt with
    | .error e => fun _ => .error e
    | .ok tmpl => Fblog.Render.renderCompiled tmpl
  let main := prepareFmt "main_line" o.mainFmt
  let extra := prepareFmt "additional_value" o.additionalFmt
  Fblog.Line.process Fblog.Json.parse Fblog.Normalize.context Fblog.Normalize.extras applyFilter main extra o

def program (applyFilter : Opts → J → String × String × Bool) :=
  Fblog.Runtime.run {
    parseArgs := options
    parseConfig := configuration
    check := Fblog.Validate.placeholder
    checkFormats := Fblog.Validate.templates
    prepare := prepare applyFilter }

end Fblog.App

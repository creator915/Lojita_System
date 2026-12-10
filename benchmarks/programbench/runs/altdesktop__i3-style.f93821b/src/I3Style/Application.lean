import I3Style.Types
import I3Style.Platform
import I3Style.Validator
import I3Style.Effects
namespace I3Style.Application

open I3Style.Types I3Style.Platform I3Style.Effects

/-- The embedded catalog has a stable display order independent of lookup. -/
def themeNames : List String := [
  "slate", "alphare", "ubuntu", "flat-gray", "purple", "archlinux",
  "default", "debian", "oceanic-next", "base16-tomorrow", "okraits", "icelines",
  "solarized", "deep-purple", "tomorrow-night-80s", "seti", "lime", "gruvbox", "mate"
]

def listMessage (resolve : String → Option Theme) : String :=
  let listing := themeNames.filterMap fun name => (resolve name).map (fun t => (name, t.description))
  let width := listing.foldl (fun w e => max w e.1.length) 0
  let row := fun (e : String × String) => "  " ++ e.1 ++
    String.ofList (List.replicate (width - e.1.length) ' ') ++ " - " ++ e.2 ++ "\n"
  "\nAvailable themes:\n\n" ++ String.join (listing.map row)

def needTheme (prog : String) : String := "USAGE:\n    " ++ prog ++ " [FLAGS] [OPTIONS] [theme]\n\nSelect a theme as the first argument. Use `--list-all` to see the themes.\n"

structure Interface where
  prog : String := "executable"
  parse : List String → ParseResult
  builtin : String → Option Theme
  decode : String → Result Theme
  encode : Theme → String
  extract : String → Theme
  applyTheme : Theme → String → String

def stop (code : UInt32) (stdout stderr : String) : Script UInt32 :=
  let endStatus : Script UInt32 := if stderr.isEmpty then .done code else
    .ask (.emit 2 stderr) fun r => match r with
      | .ok _ => .done code
      | .error _ => .done 1
  if stdout.isEmpty then endStatus else
    .ask (.emit 1 stdout) fun r => match r with
      | .ok _ => endStatus
      | .error _ => .done 1

def fail (msg : String) : Script UInt32 := stop 1 "" (msg ++ "\n")

def andCheck {α : Type} (onSuccess : α → Script UInt32) : Result α → Script UInt32
  | .ok a => onSuccess a
  | .error e => fail e

def loadTheme (spec : Interface) (which : String) : Script (Result Theme) :=
  match spec.builtin which with
  | some t => .done (.ok t)
  | none => .ask (.read which) fun
      | .ok yaml => .done (spec.decode yaml)
      | .error err => .done (.error ("Could not load theme " ++ which ++ ": " ++ err))

/-- Validate the candidate in a private file before opening (possibly truncating)
the requested destination. Failed validation leaves the destination untouched. -/
def commit (env : Env) (path data : String) : Script (Result Unit) :=
  .ask (.stage env.tmp data) fun
    | .error e => .done (.error e)
    | .ok tmp => .ask (.command env (.check tmp)) fun valid =>
        .ask (.discardStage tmp) fun removed =>
          match valid, removed with
          | .ok _, .ok _ => call (.write path data)
          | .error e, _ | _, .error e => .done (.error e)

theorem commit_writesChecked (env : Env) (path data : String) :
    writesChecked false (commit env path data) := by
  intro made
  cases made with
  | error _ => trivial
  | ok tmp =>
    intro validated removed
    cases validated <;> cases removed <;> simp [call, writesChecked, Except.isOk] <;> rfl

def outputPath (o : Options) (input : String) : Option String :=
  if o.save then some input else o.output

def applyToConfig (spec : Interface) (env : Env) (o : Options) (input cfg : String)
    (theme : Theme) : Script UInt32 :=
  let data := spec.applyTheme theme cfg
  let put := match outputPath o input with
    | none => call (.emit 1 data)
    | some path => commit env path data
  put.bind <| andCheck fun _ =>
    if o.reload then .ask (.command env .reload) (andCheck (fun _ => .done 0))
    else .done 0

def extractTheme (spec : Interface) (o : Options) (input cfg : String) : Script UInt32 :=
  let yaml := spec.encode (spec.extract cfg)
  let put := match outputPath o input with
    | none => call (.emit 1 yaml)
    | some path => call (.write path yaml)
  put.bind (andCheck (fun _ => .done 0))

def handleFile (spec : Interface) (env : Env) (o : Options) (input : String) : Script UInt32 :=
  .ask (.command env (.check input)) <| andCheck fun _ =>
    .ask (.read input) fun
      | .error e => fail ("Could not read i3 config " ++ input ++ ": " ++ e)
      | .ok cfg =>
        if o.toTheme.isSome then extractTheme spec o input cfg
        else (loadTheme spec (o.theme.getD "")).bind (andCheck (applyToConfig spec env o input cfg))

def configArg (o : Options) : Option String :=
  (o.toTheme.filter (!·.isEmpty)).orElse fun _ => o.config

def dispatch (spec : Interface) (o : Options) : Script UInt32 :=
  if o.listAll then stop 0 (listMessage spec.builtin) ""
  else if o.theme.isNone && o.toTheme.isNone then stop 1 (needTheme spec.prog) ""
  else .ask .environment fun env =>
    match configArg o with
    | some p => handleFile spec env o p
    | none => .ask (.locate env) fun
        | none => fail "Could not find i3 config"
        | some p => handleFile spec env o p

def program (spec : Interface) : Script UInt32 :=
  .ask .arguments fun argv => match spec.parse argv with
    | .stop code out err => stop code out err
    | .run o => dispatch spec o

end I3Style.Application

import Style.Types
import Style.Catalog
import Style.Platform
import Style.Effects
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Errno
namespace Style.Application
open Style.Types Style.Platform Style.Effects LojitaCtx.Posix

structure Language where
  parseArgs : List String → Command
  decodeTheme : String → Except String Theme
  applyTheme : String → Theme → String
  exportText : String → String

private def send (fd : Fd) (s : String) : Script Unit :=
  if s.isEmpty then .ret () else (perform (.writeFd fd (bytes s))).bind fun _ => .ret ()

private def failWith (s : String) : Script UInt32 :=
  (send 2 (s ++ "\n")).bind fun _ => .ret 1

private def configPath (env : Inputs) (o : Options) : Script (Option String) :=
  if !(o.toTheme.getD "").isEmpty then .ret o.toTheme else
    match o.config with
    | some p => .ret (some p)
    | none =>
      let old := env.home ++ "/.i3/config"
      let xdg := env.home ++ "/.config/i3/config"
      (perform (.existsPath old)).bind fun found =>
        if found then .ret (some old)
        else (perform (.existsPath xdg)).bind fun foundIt => .ret (if foundIt then some xdg else none)

private def asResult (r : Ret α) : Except String α :=
  match r with
  | .ok x => .ok x
  | .err e => .error (osError e)
  | .wouldBlock _ => .error (osError .EAGAIN)

private def readText (path : String) : Script (Except String String) :=
  (perform (.readFile path)).bind fun r => .ret <| do
    let data ← asResult r
    match String.fromUTF8? data.toByteArray with
    | some text => return text
    | none => throw "stream did not contain valid UTF-8"

private def validate (env : Inputs) (p : String) : Script (Except String Unit) :=
  (perform (.runCmd env.searchPath "i3" ["-C", "-c", p])).bind fun result =>
    .ret <| match asResult result with
      | .error e => .error ("Could not validate config with `i3 -C -c " ++ p ++ "` (is i3 in the PATH?) " ++ e)
      | .ok proc =>
        if proc.status == .exited 0 then .ok () else
          .error ("Invalid i3 config: " ++ p ++ (if proc.text.isEmpty then "" else "\n" ++ proc.text.trimAsciiEnd.toString))

private def reload (env : Inputs) : Script UInt32 :=
  (perform (.runCmd env.searchPath "i3-msg" ["reload"])).bind fun r =>
    match asResult r with
    | .error e => failWith ("Could not reload i3 with `i3-msg reload`: " ++ e)
    | .ok x => if x.status == .exited 0 then .ret 0 else failWith ("Could not reload i3: " ++ x.text.trimAsciiEnd.toString)

private def saveText (p s : String) : Script (Except String Unit) :=
  (perform (.writeFile p (bytes s))).bind fun r => .ret (asResult r)

private def saveConfig (env : Inputs) (p data : String) (refresh : Bool) : Script UInt32 :=
  (perform (.tempFile env.tmpDir (bytes data))).bind fun result =>
    match asResult result with
    | .error e => failWith ("Could not create temporary config: " ++ e)
    | .ok temp =>
      (validate env temp).bind fun status =>
        (perform (.unlink temp)).bind fun _ =>
          match status with
          | .error e => failWith e
          | .ok () => (saveText p data).bind fun written =>
            match written with
            | .error e => failWith ("Could not write config to " ++ p ++ ": " ++ e)
            | .ok () => if refresh then reload env else .ret 0

private def loadTheme (api : Language) (name : String) : Script (Except String Theme) :=
  (perform (.existsPath name)).bind fun foundIt =>
    if foundIt then (readText name).bind fun r => .ret (r.bind api.decodeTheme)
    else .ret (match Catalog.find name with
      | some theme => .ok theme
      | none => .error ("Could not find theme: " ++ name))

private def apply (api : Language) (env : Inputs) (o : Options) (p config : String) : Script UInt32 :=
  (loadTheme api (o.theme.getD "")).bind fun r =>
    match r with
    | .error e => failWith e
    | .ok t =>
      let rendered := api.applyTheme config t
      let dest := if o.save then some p else o.output
      match dest with
      | none => (send 1 rendered).bind fun _ => if o.reload then reload env else .ret 0
      | some out => saveConfig env out rendered o.reload

private def toTheme (api : Language) (o : Options) (config : String) : Script UInt32 :=
  let data := api.exportText config
  match o.output with
  | some out => (saveText out data).bind fun r =>
    match r with
    | .ok () => .ret 0
    | .error e => failWith ("Could not write theme to " ++ out ++ ": " ++ e)
  | none => (send 1 data).bind fun _ => .ret 0

private def themeRequest (api : Language) (env : Inputs) (opts : Options) : Script UInt32 :=
  (configPath env opts).bind fun config =>
    match config with
    | none => failWith "Could not find i3 config"
    | some p =>
      (validate env p).bind fun valid =>
        match valid with
        | .error err => failWith err
        | .ok () => (readText p).bind fun r =>
          match r with
          | .error err => failWith ("Could not read config " ++ p ++ ": " ++ err)
          | .ok cfg =>
            if opts.toTheme.isSome then toTheme api opts cfg else apply api env opts p cfg

private def ansiDiagnostics (s : String) : String :=
  if s.startsWith "error: " then
    let r := s.replace "error: " "\x1b[1;31merror:\x1b[0m "
    let r := r.replace "argument '" "argument '\x1b[33m"
    let r := r.replace "' which wasn't expected" "\x1b[0m' which wasn't expected"
    let r := r.replace "' requires a value" "\x1b[0m' requires a value"
    let r := r.replace "' was provided" "\x1b[0m' was provided"
    r.replace "For more information try --help" "For more information try \x1b[32m--help\x1b[0m"
  else s

def run (api : Language) (env : Inputs) : Script UInt32 :=
  let exeName := fun (s : String) => s.replace "\n    executable " ("\n    " ++ env.exe ++ " ")
  match api.parseArgs env.args with
  | .exit code out err =>
    (send 1 (exeName out)).bind fun _ =>
      (send 2 (exeName (if env.colorErrors then ansiDiagnostics err else err))).bind fun _ => .ret code
  | .run o =>
    if o.listAll then (send 1 Catalog.listing).bind fun _ => .ret 0
    else if o.toTheme.isNone && o.theme.isNone then
      (send 1 (exeName "USAGE:\n    executable [FLAGS] [OPTIONS] [theme]\n\nSelect a theme as the first argument. Use `--list-all` to see the themes.\n")).bind fun _ => .ret 1
    else themeRequest api env o

end Style.Application

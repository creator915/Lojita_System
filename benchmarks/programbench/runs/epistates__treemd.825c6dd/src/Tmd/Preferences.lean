import Tmd.Types
import Tmd.Runtime
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.FsLib
namespace Tmd.Preferences

open Tmd.Types Tmd.Runtime LojitaCtx.Posix LojitaCtx.Io

private def value (s : String) : String :=
  let v := strip ((s.splitOn "#").headD "")
  if v.length >= 2 && ((v.startsWith "\"" && v.endsWith "\"") || (v.startsWith "'" && v.endsWith "'"))
  then ((v.drop 1).dropEnd 1).toString else v

private def values (s : String) : List String :=
  let v := strip s
  if v.startsWith "[" && v.endsWith "]" then
    (((v.drop 1).dropEnd 1).toString.splitOn ",").map value
  else [value s]

def parse (cli : Opts) (s : String) : Opts := Id.run do
  let mut o := cli
  let mut groupKey := ""
  for line in s.splitOn "\n" do
    let t := strip line
    if t.startsWith "[" && t.endsWith "]" then
      groupKey := ((t.drop 1).dropEnd 1).toString.toLower
    else if !t.startsWith "#" then
      let key :: first :: rest := t.splitOn "=" | continue
      let k := (strip key).toLower
      let raw := String.intercalate "=" (first :: rest)
      let v := value raw
      if groupKey.contains "keybind" || groupKey == "keys" then
        for bind in values raw do
          o := {o with keymap := (bind,k) :: o.keymap}
      else if k == "theme" || (groupKey == "theme" && (k == "name" || k == "current")) then
        if cli.theme.isNone then o := {o with theme := some v}
      else if k == "color_mode" || (groupKey == "color" && k == "mode") then
        if cli.colorMode.isNone then o := {o with colorMode := some v.toLower}
      else if ["images","render_images","enable_images","show_images"].contains k ||
          (groupKey == "images" && k == "enabled") then
        if !cli.images && !cli.noImages then o := {o with noImages := v.toLower == "false"}
  return o

private def colorMode (env : Env) (o : Opts) : Opts :=
  let term := (getEnv env "TERM").toLower
  let program := (getEnv env "TERM_PROGRAM").toLower
  let g := if term.contains "kitty" || !(getEnv env "KITTY_WINDOW_ID").isEmpty then "kitty"
    else if ["iterm.app","wezterm"].contains program then "iterm"
    else if term.contains "sixel" || term.contains "mlterm" || term.startsWith "foot" then "sixel" else ""
  let o := {o with graphics := g}
  let current := (o.colorMode.getD "auto").toLower
  if current != "auto" then o else
  let c := (getEnv env "COLORTERM").toLower
  let m := if !(getEnv env "NO_COLOR").isEmpty || getEnv env "TERM" == "dumb" then "off"
    else if c == "truecolor" || c == "24bit" || (getEnv env "TERM").contains "direct" then "rgb" else "256"
  {o with colorMode := some m}

def loadOpts (env : Env) (cli : Opts) :=
  let xdg := getEnv env "XDG_CONFIG_HOME"
  let home := getEnv env "HOME"
  let dir := if xdg.isEmpty then joinPath home ".config" else xdg
  let path := bytes (joinPath dir "treemd/config.toml")
  let inspect : FreeSys CoreCaps Bool := do
    if xdg.isEmpty && home.isEmpty then return false
    let r ← FreeSys.call (PolyOp.getAttr (.stat (.atPath none path true))).toSys fsCap
    match r with
    | .ok f => return f.kind == .regular && f.size <= 262144
    | _ => return false
  (PosixMachine.ofFree inspect).bind fun ok =>
    dispatch <| if ok then .inr <| (FsLib.readFileAll ioCap fsCap path).map fun
      | .ok bs => colorMode env (parse cli (string bs))
      | _ => colorMode env cli
    else .inl (PosixMachine.ofFree (pure (colorMode env cli) : FreeSys CoreCaps Opts))

end Tmd.Preferences



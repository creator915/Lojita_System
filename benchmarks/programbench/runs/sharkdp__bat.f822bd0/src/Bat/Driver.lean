import Bat.Types
import Bat.Cli
import Bat.Catalog
import Bat.Engine
import Bat.Cache
import Bat.Notices
import Bat.Preview
import LojitaCtx.Posix.Types
import Bat.Select
namespace Bat.Driver
open Bat.Types Bat.Cli Bat.Engine Bat.Select Bat.Catalog

structure Context where
  cacheFile : Bool := false
  assets : Result Options := .ok []
  release : String := ""
  args : List String := []
  env : Options := []
  terminal : Option Nat := none


def xdg (env : Options) (var suffix : String) :=
  let x := getOpt env var
  if x.startsWith "/" then x else getOpt env "HOME" "/work" ++ suffix

def joinPath (dir name : String) :=
  if dir.isEmpty || dir.endsWith "/" then dir ++ name else dir ++ "/" ++ name

def configDir (env : Options) := joinPath (xdg env "XDG_CONFIG_HOME" "/.config") "bat"
def configPath (env : Options) := getOpt env "BAT_CONFIG_PATH" (joinPath (configDir env) "config")
def cacheDir (env : Options) := getOpt env "BAT_CACHE_PATH" (joinPath (xdg env "XDG_CACHE_HOME" "/.cache") "bat")

def langList (env : Options) (st : Settings) (maps : Options) : String := Id.run do
  let mut out := ""
  for (name,es) in registryFor st.cfg.opts do
    let custom := (maps.filter (fun m => m.2 == name)).map Prod.fst
    let cut := (es.takeWhile (fun s => !s.contains '*' && !s.contains '/' && !["BUILD","flake.lock","Containerfile",".gcloudignore"].contains s)).length
    let exts := es.take cut ++ custom ++ es.drop cut
    if !st.pretty then out := out ++ name ++ ":" ++ String.intercalate "," exts ++ "\n"
    else
      let mut pos := 26
      out := out ++ name ++ repeatChar (26-name.length) ' '
      for e in exts, i in [:exts.length] do
        if i != 0 then
          out := out ++ ", "
          pos := pos+2
        if pos+e.length+3 > st.cfg.width then
          out := out ++ "\n" ++ repeatChar 26 ' '
          pos := 26
        out := out ++ if st.cfg.color then "\x1b[32m\x1b[32m" ++ e ++ "\x1b[0m" else e
        pos := pos+e.length
      out := out ++ "\n"
  let dir := xdg env "XDG_CONFIG_HOME" "/.config"
  let home := getOpt env "HOME" "/work" ++ "/.config"
  let mut result := ""
  for (part,i) in (out.splitOn "/work/.config/").zipIdx do
    if i != 0 then result := result ++ (if (i % 2 == 1) != part.startsWith "containers/" then dir else home) ++ "/"
    result := result ++ part
  return result


def diagnostic (ctx : Context) (file : Option String) :=
  let keys := ["BAT_CACHE_PATH","BAT_CONFIG_PATH","BAT_OPTS","BAT_PAGER","BAT_PAGING","BAT_STYLE","BAT_TABS","BAT_THEME","BAT_WIDTH","BAT_THEME_DARK","BAT_THEME_LIGHT","COLORTERM","LANG","LC_ALL","LESS","MANPAGER","NO_COLOR","PAGER","SHELL","TERM","XDG_CACHE_HOME","XDG_CONFIG_HOME"]
  let env := String.join (keys.map (fun k => k ++ "=" ++ getOpt ctx.env k "<not set>" ++ "\n"))
  let quote := fun (s : String) => if s.toList.all (fun c => c.isAlphanum || "_./=:-".contains c) then s else "'" ++ s ++ "'"
  let line := String.intercalate " " (ctx.args.map quote)
  let missing := fun p => "Could not read contents of '" ++ p ++ "': No such file or directory (os error 2)."
  let config := match file with
    | some s => "```\n" ++ s ++ (if s.endsWith "\n" then "" else "\n") ++ "```"
    | none => missing (configPath ctx.env)
  let cache := cacheDir ctx.env
  "#### Software version\n\n" ++ version ++ "\n#### Operating system\n\n- OS: Linux (Ubuntu 22.04)\n- Kernel: " ++ ctx.release ++
  "\n\n#### Command-line\n\n```bash\n/workspace/executable " ++ line ++ " \n```\n\n#### Environment variables\n\n```bash\n" ++
  env ++ "```\n\n#### System Config file\n\n" ++ missing "/etc/bat/config" ++ "\n\n#### Config file\n\n" ++
  config ++ "\n\n#### Custom assets metadata\n\n" ++ missing (joinPath cache "metadata.yaml") ++
  "\n\n#### Custom assets\n\n'" ++ cache ++ "' not found\n\n#### Detected terminal color scheme" ++ "\n\nnot detected\n\n#### Compile time information\n\n- Profile: release\n- Target triple: x86_64-unknown-linux-gnu\n- Family: unix\n- OS: linux\n- Architecture: x86_64\n- Pointer width: 64\n- Endian: little\n- CPU features: fxsr,sse,sse2\n- Host: x86_64-unknown-linux-gnu\n\n#### Less version\n\n```\n> less --version \nless 590 (GNU regular expressions)\nCopyright (C) 1984-2021  Mark Nudelman\n\nless comes with NO WARRANTY, to the extent permitted by law.\nFor information about the terms of redistribution,\nsee the file named README in the less distribution.\nHome page: https://greenwoodsoftware.com/less\n```\n\n\n"

structure Batch where
  pager : Option (LojitaCtx.Posix.Fd × LojitaCtx.Posix.Fd) := none
  st : Settings
  sel : Selection
  files : List (String × String)
  first : Bool := true
  status : UInt32 := 0

inductive Action where
  | batch (b : Batch)
  | generate (path : String)
  | cache (req : Bat.Cache.Request)

def reply {α : Type} (out : String) : Result α := .error { out }

def prepare (ctx : Context) (file : Option String) : Result Action := do
  if let "cache" :: rest := ctx.args then
    if !ctx.cacheFile then return .cache (← Bat.Cache.parseArgs rest (configDir ctx.env) (cacheDir ctx.env))
  let cli ← parse ctx.args
  let env := ctx.env
  let args ← combine cli env (file.getD "")
  let os := args.opts
  if has os "diagnostic" then return ← reply (diagnostic ctx file)
  if has os "acknowledgements" then return ← reply Bat.Notices.licenses
  if has os "config-file" then return ← reply (configPath env ++ "\n")
  if has os "config-dir" then return ← reply (configDir env ++ "\n")
  if has os "cache-dir" then return ← reply (cacheDir env ++ "\n")
  if has os "generate-config-file" then
    return .generate (configPath env)
  if has os "completion" then
    return ← reply (match getOpt os "completion" with
      | "bash" => bashCompletion
      | "fish" => fishCompletion
      | "zsh" => zshCompletion
      | _ => ps1Completion)
  let extra ← ctx.assets
  let os := if has os "no-custom-assets" then os else os ++ extra
  let st := settings os cli.opts env ctx.terminal
  let maps ← (vals os "map-syntax").mapM mapping
  if has os "list-languages" then return ← reply (langList env st maps)
  if has os "list-themes" then return ← reply (if st.pretty then Bat.Preview.listThemes st.cfg (configDir env) else getOpt os "theme-data" themes)
  let sel ← selection os
  let ns := vals os "file-name"
  if !args.files.isEmpty && !ns.isEmpty && ns.length != args.files.length then
    throw (batError "Must be one file name per input type.")
  let inputs := if args.files.isEmpty then ["-"] else args.files
  let files := inputs.zipIdx.map fun (fileName,i) =>
    (fileName, ns[i]?.getD (if fileName == "-" then "STDIN" else fileName))
  return .batch { st, sel, files }

end Bat.Driver

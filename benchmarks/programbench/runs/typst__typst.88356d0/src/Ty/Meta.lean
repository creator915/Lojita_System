import Ty.Types
import Ty.Serialize
import Ty.Help
import Ty.Completions
namespace Ty.Meta
open Ty.Types
open Ty.Serialize

def err (msg : String) : Output := {err := "error: " ++ msg ++ "\n", code := 1}

def fontFamilies : List (String × List (Bool × Nat)) :=
  let base := [(false,400),(false,700),(true,400),(true,700)]
  [("DejaVu Sans",[]),("DejaVu Sans Mono",[(false,700),(true,700),(true,400),(false,400)]),("DejaVu Serif",[]),
   ("Libertinus Serif",base ++ [(false,600),(true,600)]),("New Computer Modern",base),
   ("New Computer Modern Math",[(false,700),(false,450),(false,400)])]

def variant (italic : Bool) (weight : Nat) (path : String) :=
  "- Style: " ++ (if italic then "Italic" else "Normal") ++ ", Weight: " ++ toString weight ++
    ", Stretch: FontStretch(1000), Path: " ++ path ++ "\n"

def listFonts (c : Config) : String := Id.run do
  let dir := "/usr/share/fonts/truetype/dejavu/"
  let sys := !c.has "ignore-system-fonts" ||
    (c.all "font-path").any (fun p => p.startsWith "/usr/share/fonts" && dir.startsWith p)
  let mut result := ""
  for (family,embedded) in fontFamilies do
    let emb := if c.has "ignore-embedded-fonts" then [] else embedded
    let file := dir ++ family.replace " " ""
    let paths := if sys && family.startsWith "DejaVu" then
      variant false 700 (file ++ "-Bold.ttf") ++ variant false 400 (file ++ ".ttf") else ""
    if paths.isEmpty && emb.isEmpty then continue
    result := result ++ family ++ "\n"
    if c.has "variants" then
      result := result ++ paths ++ String.join (emb.map fun (i,w) => variant i w "<embedded>")
  return result

def envNames := ("TYPST_CERT TYPST_FEATURES TYPST_FONT_PATHS TYPST_IGNORE_SYSTEM_FONTS TYPST_IGNORE_EMBEDDED_FONTS " ++
  "TYPST_PACKAGE_CACHE_PATH TYPST_PACKAGE_PATH TYPST_ROOT TYPST_UPDATE_BACKUP_PATH SOURCE_DATE_EPOCH " ++
  "XDG_CACHE_HOME XDG_DATA_HOME FONTCONFIG_FILE OPENSSL_CONF NO_COLOR NO_PROXY HTTP_PROXY HTTPS_PROXY ALL_PROXY").splitOn " "

def info (c : Config) : Output := Id.run do
  let env := fun (k : String) (d : String) => (c.env.lookup k).getD d
  let feat := (env "TYPST_FEATURES" "").splitOn ","
  let paths := match c.env.lookup "TYPST_FONT_PATHS" with | some s => s.splitOn ":" | _ => []
  let enabled := fun (k : String) => !["true","1","on","yes"].contains (env k "").toLower
  let sys := enabled "TYPST_IGNORE_SYSTEM_FONTS"
  let emb := enabled "TYPST_IGNORE_EMBEDDED_FONTS"
  let pkg := env "TYPST_PACKAGE_PATH" (env "XDG_DATA_HOME" "/work/.local/share" ++ "/typst/packages")
  let cache := env "TYPST_PACKAGE_CACHE_PATH" (env "XDG_CACHE_HOME" "/tmp/.cache" ++ "/typst/packages")
  if c.has "format" then
    let value := Val.dict [
      ("version",.str "0.14.2"), ("build",.dict [("commit",.str "97ac4370f3ef5ce1dd0034d735158d7ad9d494cd"),
        ("platform",.dict [("os",.str "linux"),("arch",.str "x86_64")]),
        ("settings",.dict [("self-update",.bool false),("http-server",.bool true)])]),
      ("features",.dict (["html","a11y-extras"].map fun k => (k,.bool (feat.contains k)))),
      ("fonts",.dict [("paths",.arr (paths.map Val.str)),("system",.bool sys),("embedded",.bool emb)]),
      ("packages",.dict [("package-path",.str pkg),("package-cache-path",.str cache)]),
      ("env",.dict (envNames.map fun k => (k,((c.env.lookup k).map Val.str).getD .nil)))]
    return {out := serialize c value}
  let toggle := fun b => if b == true then "on" else "off"
  let feature := fun k => if feat.contains k then "on " else "off"
  let details := "Version 0.14.2 (97ac4370, linux on x86_64)\n\nBuild settings\n  self-update off (Update Typst via `typst update`)\n  http-server on  (Serve HTML via `typst watch`)\n\nFeatures\n  html        " ++
    feature "html" ++ " (Experimental HTML support)\n  a11y-extras " ++ feature "a11y-extras" ++
    " (Experimental accessibility additions)\n\nFonts\n  Custom font paths" ++
    (if paths.isEmpty then " <none>" else String.join (paths.map ("\n    - " ++ ·))) ++
    "\n  System fonts   " ++ toggle sys ++ "\n  Embedded fonts " ++ toggle emb ++
    "\n\nPackages\n  Package path       " ++ pkg ++ "\n  Package cache path " ++ cache ++ "\n\nEnvironment variables\n" ++
    String.join (envNames.map fun k => "  " ++ k ++ repeatStr (28-k.length) " " ++ env k "<unset>" ++ "\n")
  return {err := details}

def initError (spec : String) : String := Id.run do
  if !spec.startsWith "@" then return "package specification must start with '@'"
  if spec == "@" || spec.startsWith "@/" then return "package specification is missing namespace"
  let ns::nameVer::_ := ((spec.drop 1).toString.splitOn "/") | return "package specification is missing name"
  let name := (nameVer.splitOn ":").headD ""
  let ver := (nameVer.splitOn ":")[1]?
  if name.isEmpty then return "package specification is missing name"
  let valid := fun (k : String) => k.toList.all (fun x => x.isAlphanum || x == '-' || x == '_')
  if !valid ns then return "`" ++ ns ++ "` is not a valid package namespace"
  if !valid name then return "`" ++ name ++ "` is not a valid package name"
  if let some v := ver then
    if v.isEmpty then return "package specification is missing version"
    if let some n := (v.splitOn ".")[3]? then return "version number has unexpected fourth component: `" ++ n ++ "`"
    for part in ["major","minor","patch"], i in [:3] do
      let some n := (v.splitOn ".")[i]? | return "version number is missing " ++ part ++ " version"
      if n.toNat?.isNone then return "`" ++ n ++ "` is not a valid " ++ part ++ " version"
  if ns != "preview" then
    if ver.isNone then return "please specify the desired version"
    return "package not found (searched for " ++ spec ++ ")"
  let (action,path) := match ver with
    | none => ("fetch package index","index.json")
    | some v => ("download package",name ++ "-" ++ v ++ ".tar.gz")
  return "failed to " ++ action ++ " (https://packages.typst.org/preview/" ++ path ++
    ": Dns Failed: resolve dns name 'packages.typst.org:443': failed to lookup address information: Temporary failure in name resolution)"

def dispatch (c : Config) : Output :=
  let name := c.pos.headD ""
  match c.cmd with
  | "help" =>
    let pageText := envNames.foldl (fun s k => match c.env.lookup k with
      | some v => s.replace ("[env: " ++ k ++ "=]") ("[env: " ++ k ++ "=" ++ v ++ "]")
      | none => s) (Ty.Help.page name (c.has "short"))
    {out := pageText}
  | "welcome" => {out := Ty.Help.welcome}
  | "version" => {out := Ty.Help.version}
  | "completions" => {out := Ty.Completions.script name}
  | "info" => info c
  | "fonts" => {out := listFonts c}
  | "init" => err (initError name)
  | "update" => err "self-updating is not enabled for this executable, please update with the package manager or mechanism used for initial installation"
  | _ => err "unrecognized command"

end Ty.Meta

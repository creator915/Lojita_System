import Yq.Types
import Yq.Yaml
import Yq.Json
import Yq.TextFmt
import Yq.OtherFmt
import Yq.Shell
namespace Yq.Codec
open Yq.Types

def decode (cfg : Settings) (fmt file data : String) : Except String (List Item) :=
  let r := match fmt with
    | "yaml" | "kyaml" => Yaml.parse cfg file data
    | "json" => Json.parse file data
    | "csv" | "tsv" | "props" | "ini" | "toml" => TextFmt.parse cfg fmt file data
    | _ => OtherFmt.parse cfg fmt file data
  r.mapError fun s => if s.startsWith "bad file '" || s.startsWith "hcl parse error:" then s
                      else "bad file '" ++ file ++ "': " ++ s

def decodeStream (cfg : Settings) (fmt file data : String) : List Item × Option String :=
  if fmt == "yaml" || fmt == "kyaml" then Yaml.parseStream cfg file data
  else if fmt == "json" then Json.parseSeq file data
  else match decode cfg fmt file data with
       | .ok ds => (ds,none)
       | .error why => ([],some why)

def chopLF (s : String) := if s.endsWith "\n" then (s.dropEnd 1).toString else s
def encode (cfg : Settings) (fmt : String) (v : Val) : Except String String := do
  match fmt with
  | "yaml" =>
    return Yaml.render (("indentless-sequences", toString (flag cfg "yaml-compact-seq-indent"))::cfg) v
  | "json" => return (← Json.renderChecked cfg v) ++ "\n"
  | "shell" => return Shell.render cfg v
  | "csv" | "tsv" | "ini" | "props" | "toml" =>
    if v.kind == "scalar" then return v.text ++ "\n"
    if fmt == "ini" && v.kind == "seq" then throw "INI encoder supports only MappingNode at the root level, got 1"
    if fmt == "toml" && v.kind == "seq" then throw "TOML encoder expects a mapping at the root level"
    TextFmt.render cfg fmt v
  | "base64" | "uri" => OtherFmt.render cfg fmt v
  | "xml" =>
    if v.kind == "scalar" then return v.text
    if v.kind == "seq" then throw "cannot encode !!seq to XML - only maps can be encoded"
    return (← OtherFmt.render cfg fmt v) ++ "\n"
  | "hcl" =>
    if v.kind == "scalar" then return v.text ++ "\n"
    if v.kind == "seq" then throw "failed to encode HCL: HCL encoder expects a mapping at the root level, got SequenceNode"
    return (← OtherFmt.render cfg fmt v) ++ "\n"
  | "lua" =>
    let opts := ("lua-unquoted-keys",toString (flag cfg "lua-unquoted"))::cfg
    let s ← OtherFmt.render opts fmt v
    return if opt cfg "lua-suffix" == "" && !cfg.any (fun kv => kv.1 == "lua-suffix") ||
              flag cfg "lua-globals" then s ++ "\n" else s
  | "kyaml" =>
    if v.kind == "scalar" && flag cfg "unwrapScalar" then return v.text ++ "\n"
    return (← OtherFmt.render cfg fmt v) ++ "\n"
  | _ => throw ("unsupported output format: " ++ fmt)

end Yq.Codec

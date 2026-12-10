import Yj.Types
namespace Yj.Cli
open Yj.Types

structure Mode where
  srcFmt : Char := 'y'
  dstFmt : Char := 'j'
  opts : Opts := {}
  deriving Inhabited

inductive Action where
  | run (mode : Mode)
  | showText (s : String)
  | failure (s : String)
  deriving Inhabited

def usage (cmd : String) : String :=
  "Usage: " ++ cmd ++ " [-][ytjcrneikhv]\n\nConvert between YAML, TOML, JSON, and HCL.\nPreserves map order.\n\n-x[x]  Convert using stdin. Valid options:\n          -yj, -y = YAML to JSON (default)\n          -yy     = YAML to YAML\n          -yt     = YAML to TOML\n          -yc     = YAML to HCL\n          -tj, -t = TOML to JSON\n          -ty     = TOML to YAML\n          -tt     = TOML to TOML\n          -tc     = TOML to HCL\n          -jj     = JSON to JSON\n          -jy, -r = JSON to YAML\n          -jt     = JSON to TOML\n          -jc     = JSON to HCL\n          -cy     = HCL to YAML\n          -ct     = HCL to TOML\n          -cj, -c = HCL to JSON\n          -cc     = HCL to HCL\n-n     Do not covert inf, -inf, and NaN to/from strings (YAML or TOML only)\n-e     Escape HTML (JSON out only)\n-i     Indent output (JSON or TOML out only)\n-k     Attempt to parse keys as objects or numeric types (YAML out only)\n-h     Show this help message\n-v     Show version\n\n"

def parseArgs (cmd : String) (args : List String) : Action := Id.run do
  let chars := (String.join args).toList
  let mut fmts : List Char := []
  let mut opts : Opts := {}
  let mut h := false
  let mut v := false
  let mut bad := []
  for c in chars do
    match c with
    | '-' | ' ' | '\t' => pure ()
    | 'y' | 't' | 'j' | 'c' => fmts := c :: fmts
    | 'r' => fmts := 'y' :: 'j' :: fmts
    | 'n' => opts := {opts with n := true}
    | 'e' => opts := {opts with e := true}
    | 'i' => opts := {opts with i := true}
    | 'k' => opts := {opts with k := true}
    | 'h' => h := true
    | 'v' => v := true
    | x => bad := String.singleton x :: bad
  let (src, dst) := match fmts with
    | [] => ('y','j')
    | [x] => (x,'j')
    | y :: x :: _ => (x,y)
  let err := fun s => Action.failure (usage cmd ++ "Error: " ++ s ++ "\n")
  if !bad.isEmpty then return err ("invalid flags specified: " ++ String.intercalate " " bad.reverse)
  if opts.k && dst != 'y' then return err "flag -k only valid for YAML output"
  if opts.e && dst != 'j' then return err "flag -e only valid for JSON output"
  if opts.i && dst != 'j' && dst != 't' then return err "flag -i only valid for JSON or TOML output"
  if h then return .showText (usage cmd)
  if v then return .showText "v0.0.0\n"
  return .run ⟨src, dst, opts⟩

end Yj.Cli

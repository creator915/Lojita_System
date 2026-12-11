import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import Css.Types
import Css.Syntax
import Css.Print
import Css.Pipeline
import Css.Files
namespace Css.Main
open Css.Types Css.Syntax Css.Files LojitaCtx.Posix

def products (o : Options) (p : Css.Print.Product) : List Output × Response := Id.run do
  let path := if o.dir != "" then joinPath o.dir (pathFile o.filename) else o.out
  if path == "" then
    let stdout := if o.modules then "{\"code\":" ++ json p.code ++ ",\"exports\":" ++ p.exports ++ "}\n" else p.code ++ "\n"
    return ([], {stdout,stderr := p.warnings})
  let mut files := []
  let mut css := p.code
  if o.sourcemap then
    let mapPath := path ++ ".map"
    files := [{path := mapPath, data := p.mappings}]
    css := css ++ "\n/*# sourceMappingURL=" ++ mapPath ++ " */\n"
  files := files ++ [{path,data := css,mkdir := true}]
  if o.modules then
    let name := if o.modPath != "" then o.modPath else joinPath (pathDir path) (bareName path ++ ".json")
    files := files ++ [{path := name,data := p.exports}]
  return (files,{stderr := p.warnings})

def one (opts : Options) (path : String) :=
  let o := if path == "" then opts else {opts with filename := path}
  ((load o path).map fun data =>
    match data.bind (Css.Pipeline.transform o) with
    | .error r => ([],r)
    | .ok p => products o p).bind fun (fs,r) => save fs r

def run (o : Options) :=
  let files := if o.files.isEmpty then [""] else o.files
  runLoop (B := Response) (files, "") fun (rest, warnings) =>
    optional <| match rest with
    | [] => .inl (.inr {stderr := warnings})
    | file :: more =>
      .inr <| (one o file).map fun r =>
        if more.isEmpty || r.status != 0 then .inr {r with stderr := warnings ++ r.stderr}
        else .inl (more, warnings ++ r.stderr)

def app :=
  let prepare := (PosixMachine.ofFree arguments).bind fun (a,e) =>
    optional <| match a with
    | .error r => .inl (.error r)
    | .ok o => .inr (configure o e)
  (prepare.bind fun res => optional <| match res with
    | .error r => .inl r
    | .ok o => .inr (run o)).bind fun result =>
      (PosixMachine.ofFree (diagnostic result)).bind send

end Css.Main

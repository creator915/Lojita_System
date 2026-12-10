import Tmd.Types
import Tmd.Runtime
import Tmd.Driver
import Tmd.Head
import Tmd.Blocks
import Tmd.QSelect
import Tmd.QFuncs
import Tmd.Query
import Tmd.Tui
import Tmd.Picture
import Tmd.Png
namespace Tmd.Main
open Tmd.Types Tmd.Runtime

def cli (o : Opts) (input : Input) : Out :=
  match o.query with
  | some expr =>
    let doc := QSelect.build input.src (Head.scan input.src) (Blocks.parse input.src 1)
    Query.run QSelect.run QFuncs.applyArgs doc expr o.queryOutput
  | none => Head.run Blocks.parse o input.src input.file

def thumbnail : Tui.Thumbnailer := fun bs w h =>
  (Png.thumbnail bs w h).orElse (fun _ => Picture.thumbnail bs w h)

def view (o : Opts) (input : Input) :=
  match input.dir with
  | some dir => Tui.picker Head.outlineHeads o dir input.paths (some thumbnail)
  | none =>
    if o.files.length > 1 then Tui.picker Head.outlineHeads o "." (o.files.filter (· != "-")) (some thumbnail)
    else if input.file.isSome then Tui.fromFile Head.outlineHeads o input.original input.file (some thumbnail)
    else Tui.viewer o input.src (Head.outlineHeads input.src) input.file (some thumbnail)

def app := Driver.run cli view

end Tmd.Main





import Bed.Types
import Bed.Help
import Bed.Runtime
import Bed.Validate
import Bed.Checks
import Bed.Inflate
import Bed.Bgz
import Bed.BamData
import Bed.Pair
import Bed.Unary
import Bed.Stats
import Bed.Columns
import Bed.Seq
import Bed.Random
import Bed.Binary
import Bed.Pairs
import Bed.Adapt
namespace Bed.Main
open Bed.Types

def dispatch (c : Ctx) : Res := match c.cmd with
  | "intersect" | "subtract" | "closest" | "window" | "coverage" => Bed.Pair.run c
  | "sort" | "merge" | "cluster" | "spacing" | "complement" | "shift" | "slop" | "flank" | "makewindows" => Bed.Unary.run c
  | "genomecov" | "fisher" | "jaccard" | "summary" | "reldist" | "annotate" | "multiinter" | "unionbedg" => Bed.Stats.run c
  | "groupby" | "map" | "expand" | "overlap" | "links" | "igv" | "bed12tobed6" => Bed.Columns.run c
  | "maskfasta" | "getfasta" | "nuc" => Bed.Seq.run c
  | "random" | "shuffle" | "sample" | "split" => Bed.Random.run c
  | "bedtobam" | "bedpetobam" | "bamtobed" | "bamtofastq" | "tag" | "multicov" => Bed.Binary.run c
  | "pairtopair" | "pairtobed" => Bed.Pairs.run c
  | _ => Bed.Help.help c.cmd

def runText (c : Ctx) : Res :=
  if let some e := Bed.Checks.check c then e else
    let r := dispatch c
    let r := if ["map","groupby","merge"].contains c.cmd && r.err.startsWith "\n*****\n***** ERROR:" then {r with code := 0} else r
    if r.code == 0 then {r with err := Bed.Checks.detectWarning c ++ r.err} else r

def app := Bed.Runtime.cli Bed.Inflate.unpack (Bed.Adapt.route runText)

end Bed.Main

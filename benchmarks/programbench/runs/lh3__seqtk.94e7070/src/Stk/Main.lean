import Stk.Types
import Stk.Gzip
import Stk.Runtime
import Stk.Misc
import Stk.Stats
import Stk.Transform
import Stk.Regions
import Stk.Reads
import Stk.Signals
namespace Stk.Main
open Stk.Types

def run (c : String) (o : Opts) (fs : Inputs) : Result :=
  match c with
  | "hrun" | "kfreq" | "listhet" | "randbase" => Stk.Misc.run c o fs
  | "comp" | "fqchk" | "hety" => Stk.Stats.run c o fs
  | "seq" | "sample" => Stk.Transform.run c o fs
  | "subseq" | "mutfa" | "famask" | "mergefa" => Stk.Regions.run c o fs
  | "trimfq" | "mergepe" | "dropse" | "rename" | "split" | "size" | "hpc" => Stk.Reads.run c o fs
  | "gc" | "telo" | "cutN" | "gap" => Stk.Signals.run c o fs
  | _ => usageFail c

def app := Stk.Runtime.appWith run Stk.Gzip.readStream

end Stk.Main

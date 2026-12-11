import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import Ztool.Types
import Ztool.Fs
import Ztool.Display
import Ztool.Files
import Ztool.Help
import Ztool.Cli
import Ztool.Listing
import Ztool.Driver
import Ztool.Encode
import Ztool.Decode
import Ztool.Train
import Ztool.Bench
namespace Ztool.Main
open LojitaCtx.Posix Ztool.Types Ztool.Fs

def message (m : Message) : Job UInt32 := letI := jobMonad; do
  put 1 m.out
  put 2 m.err
  return m.code

def encoder (o : Options) (src dict : Data) (known : Bool) : Data := Ztool.Encode.encode o src dict known

def execute : Job UInt32 := letI := jobMonad; do
  let args ← getArgs
  let env ← getEnv
  match Ztool.Cli.parse args env with
  | .error m => message m
  | .ok o =>
    put 2 (Ztool.Cli.processingPreamble o env)
    match ← Ztool.Files.expand o with
    | .error code => return code
    | .ok names =>
      if o.mode == "list" then
        let inputs ← Ztool.Files.listingInputs names
        return ← message (Ztool.Listing.run o inputs)
      else if o.mode == "train" then
        let inputs ← Ztool.Files.listingInputs names
        let (msg,out) := Ztool.Train.run o inputs
        let code ← message msg
        if let some d := out then
          let path := Ztool.Train.outputName o
          let wr ← writeFile path d false
          if let .err e := wr then
            put 2 ("Error 3 : cannot write dictionary " ++ path ++ ": " ++ strerror e ++ "\n")
            return 3
        return code
      else if o.mode == "bench" then Ztool.Bench.run o names encoder Ztool.Decode.decode
      else Ztool.Driver.run encoder o names

def app := execute.machine

end Ztool.Main

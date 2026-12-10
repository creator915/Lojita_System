import Gron.Fetch
import Gron.Driver
import Gron.Process
import Gron.Args
import Gron.Types
import Gron.Forward
import Gron.Parse
import Gron.Reverse
import Gron.Pretty
import Gron.JsonRows
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
namespace Gron.Main
open Gron.Driver Gron.Process Gron.Types LojitaCtx.Posix

def handlers : Handlers :=
  { parse := Gron.Parse.parseFirst, render := Gron.Forward.render
    reverse := fun o =>
      let parse := if o.ungron && o.json then Gron.JsonRows.parse else Gron.Parse.parseStrict
      Gron.Reverse.run o parse Gron.Pretty.render }

def app := appWith handlers
  Gron.Fetch.isURL
  (fun c => Gron.Fetch.fetch c.source c.proxy c.noProxy c.insecure)

end Gron.Main

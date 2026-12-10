import Dutree.Types
import Dutree.Runtime
import Dutree.Cli
import Dutree.Scan
import Dutree.Render
import LojitaCtx.Posix.Program
import LojitaCtx.Oracle.PosixFunctor
namespace Dutree.Main
open Dutree.Types LojitaCtx.Posix LojitaCtx.Oracle

def app := Dutree.Runtime.launch fun inv =>
  PosixMachine.doneOr <|
    match Dutree.Cli.parse inv.program inv.args inv.pid with
    | .finish reply => .inl reply
    | .checkedError paths reply => .inr <|
        (Dutree.Scan.scan {} paths true).map fun s =>
          if s.code == 0 then reply else { code := s.code, stderr := s.diagnostics }
    | .run parsed paths =>
      let opts := { parsed with collectColors := !parsed.ascii && !inv.palette.isEmpty }
      .inr <|
        (Dutree.Scan.scan opts paths).map fun s =>
          { code := s.code
            stdout := if s.code == 0 then Dutree.Render.render opts s.roots inv.width inv.palette else ""
            stderr := s.diagnostics }

end Dutree.Main

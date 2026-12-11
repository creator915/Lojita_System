import Scc.Types
import Scc.DetectNames
import Scc.DetectHints
namespace Scc.Detect

open Scc.Types

def detect (cfg : Config) (f : RawFile) : Option FileStat := do
  let filename := fname f.path
  let c ← Scc.DetectNames.candidate cfg filename
  let lang ← Scc.DetectHints.resolve cfg c.langs f.data
  return {
    filename := filename
    location := f.path
    symlocation := f.symlink
    lang := lang
    possible := c.langs
    ext := c.ext
    bytes := f.data.length
  }

end Scc.Detect


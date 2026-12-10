import Spin.Types
import Spin.ThemeSchema
import Spin.ThemeRegex
namespace Spin.Theme

open Spin.Types

def apply (opts : Options) (toml : String) : Except String Options := do
  let o ← Spin.ThemeSchema.load opts toml
  let _ ← Spin.ThemeRegex.prepare o
  return o

end Spin.Theme


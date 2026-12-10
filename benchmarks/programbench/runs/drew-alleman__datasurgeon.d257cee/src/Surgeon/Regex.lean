import Surgeon.Types
import Surgeon.RegexCode
import Surgeon.RegexParse
import Surgeon.RegexVM
namespace Surgeon.Regex

-- A compiled text regex. Offsets inside the VM count Unicode scalars;
-- whole-match text is returned without normalization or case conversion.
structure Rx where
  private mk ::
  pattern : String
  private program : Surgeon.RegexCode.Program := ⟨#[.accept], 0⟩
  deriving Inhabited

def compile (pattern : String) : Except String Rx := do
  let ast ← Surgeon.RegexParse.parse pattern
  let p ← Surgeon.RegexCode.assemble ast
  return ⟨pattern, p⟩

-- Unanchored search unless constrained by assertions in the pattern.
def isMatch (rx : Rx) (s : String) : Bool := Surgeon.RegexVM.isMatch rx.program s

-- Leftmost-first, ordered, non-overlapping whole matches (not captures).
def findAll (rx : Rx) (s : String) : List String := Surgeon.RegexVM.findAll rx.program s

end Surgeon.Regex

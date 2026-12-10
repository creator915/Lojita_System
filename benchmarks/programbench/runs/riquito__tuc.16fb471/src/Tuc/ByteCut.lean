import Tuc.Types
import Tuc.Cut
import Tuc.Split
namespace Tuc.ByteCut
open Tuc.Types

-- Address the whole stream, including line terminators. Byte mode has no
-- inter-selection separator, record framing, or per-field fallback.
def run (c : Config) (bs : B) : Result := Id.run do
  if bs.isEmpty then return {}
  let a := bs.toByteArray
  let mut out := ByteArray.empty
  for p in c.pieces do
    match p with
    | .lit v => out := out ++ v.toByteArray
    | .field b =>
      match Tuc.Cut.resolve true a.size b with
      | .error why => return {out := out.data.toList, code := 1, err := "Error: " ++ why ++ "\n"}
      | .ok (lo,hi) => out := a.copySlice lo out out.size (hi+1-lo) false
  return {out := out.data.toList}

end Tuc.ByteCut

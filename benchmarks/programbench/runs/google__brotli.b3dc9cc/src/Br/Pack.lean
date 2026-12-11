import Br.Types
import Br.Encode
import Br.ContextEncode
import Br.EncodeLZ
import Br.EncodeCommand
import Br.EncodeBits
import Br.Medium
import Br.Fast
import Br.Optimal
import Br.Words
namespace Br.Pack
open Br.Types Br.Encode Br.EncodeBits

private def wordIndex := Br.Optimal.indexFor 11

def compress (o : Opt) (dict src : Octets) (known : Bool) : Octets := Id.run do
  if let some encoded := Br.Fast.encode? o dict src known then return encoded
  let win := effectiveWindow o src.size known
  let w := streamHeader o win
  if src.isEmpty then return (lastEmpty w).finish
  let whole := 1 <<< min 24 (max 16 win + 1)
  if o.quality >= 10 && src.size <= whole then
    let cs := Br.Optimal.parseWithIndex wordIndex o.quality win dict src
    let (packed,_) := Br.ContextEncode.compressed w o.quality win src 0 src.size cs true
    if (packed.bitSize + 7) / 8 - w.out.size > src.size + 4 then return storedStream w src
    return packed.finish
  let find := Br.Medium.finder o.quality win dict.size src
  return Br.Encode.encodeWith find o dict src known

end Br.Pack


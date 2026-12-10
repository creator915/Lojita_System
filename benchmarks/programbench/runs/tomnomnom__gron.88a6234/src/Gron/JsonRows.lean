import Gron.Types
import Gron.Parse
import Gron.Decimal
namespace Gron.JsonRows
open Gron.Types

-- The JSON-lines inverse, unlike forward mode, decodes numbers through binary64.
private def numbers : (j : J) → Except String J
  | .num n => J.num <$> Gron.Decimal.normalize n
  | .arr xs => J.arr <$> xs.attach.mapM (fun x => numbers x.val)
  | .obj xs => J.obj <$> xs.attach.mapM (fun x => (fun y => (x.val.1, y)) <$> numbers x.val.2)
  | j => .ok j
termination_by j => sizeOf j
decreasing_by
  · have h := List.sizeOf_lt_of_mem x.property
    simp at *
    omega
  · obtain ⟨⟨_, _⟩, h⟩ := x
    have h' := List.sizeOf_lt_of_mem h
    simp at *
    omega

def parse (s : String) : Except String J := do
  let j ← Gron.Parse.parseStrict s
  match j with
  | .arr _ => numbers j
  | _ => return j

end Gron.JsonRows

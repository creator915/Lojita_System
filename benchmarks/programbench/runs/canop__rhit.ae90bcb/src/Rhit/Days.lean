import Rhit.Types
namespace Rhit.Days
open Rhit.Types

structure Bin where
  date : String
  hitsRev : List Hit
  deriving Inhabited

-- A bin is one run of the same date in file order. A date with no
-- surviving hits remains visible unless the date filter removed it.
def bins (calendar selected : List Hit) : List Bin := Id.run do
  let mut acc := []
  let mut day := ""
  let mut rev := []
  let mut remaining := selected
  for h in calendar do
    let d := h.date
    if day != d then
      if !day.isEmpty then acc := ⟨day,rev⟩ :: acc
      day := d
      rev := []
    if let h' :: tail := remaining then
      if h.raw == h'.raw then
        rev := h' :: rev
        remaining := tail
  if !day.isEmpty then acc := ⟨day,rev⟩ :: acc
  return acc.reverse

end Rhit.Days

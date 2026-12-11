import Cheat.Types
import Cheat.Query
namespace Cheat.Render
open Cheat.Types

def reply (cfg : Config) (o : Opts) (sheets : List Sheet) (paint : Query.Painter) : Reply :=
  if o.list || o.brief then Query.listSheets cfg o sheets
  else if o.tags then Query.allTags sheets
  else if !o.search.isEmpty then Query.search cfg o sheets paint
  else Query.view cfg o sheets paint

end Cheat.Render

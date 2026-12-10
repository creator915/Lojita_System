import Std.Data.HashMap.Basic
namespace Melody.Types

/-- Melody syntax before validation and lowering. Text payloads preserve their spelling. -/
inductive Node where
  | lit (content : String)
  | raw (content : String)
  | sym (name : String)
  | range (lo hi : String)
  | varRef (name : String)
  | block (kind name : String) (body : List Node)
  | neg (body : Node)
  | quant (kind lo hi : String) (isLazy : Bool) (body : Node)
  deriving Inhabited

abbrev Program := List Node
abbrev Result := Except String

end Melody.Types

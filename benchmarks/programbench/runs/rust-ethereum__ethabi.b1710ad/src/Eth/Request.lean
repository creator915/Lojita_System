import Eth.Types
namespace Eth.Request

inductive Cmd where
  | encParams (pairs : List (String × String)) (lenient : Bool)
  | decParams (types : List String) (dataStr : String)
  | encFunction (path name : String) (params : List String) (lenient : Bool)
  | decFunction (path name dataStr : String)
  | decLog (path name : String) (topics : List String) (dataStr : String)
  | emit (status : UInt32) (stdout stderr : String)
  deriving Inhabited

def Cmd.path? : Cmd → Option String
  | .encFunction path _ _ _ | .decFunction path _ _ | .decLog path _ _ _ => some path
  | _ => none

end Eth.Request

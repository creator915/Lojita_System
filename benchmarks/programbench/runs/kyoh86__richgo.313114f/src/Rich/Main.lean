import Rich.Driver
import Rich.Prefs
import Rich.Removal
namespace Rich.Main

def eraser (exprs : List String) : Except String (String → String) := do
  let pats ← exprs.mapM fun expr => do
    match Rich.Removal.compile expr with
    | .ok p => return p
    | .error e => throw ("panic: regexp: Compile(`" ++ expr ++ "`): " ++ e)
  return fun line => pats.foldl (fun s p => Rich.Removal.erase p s) line

def app := Rich.Driver.appWith Rich.Prefs.parse eraser

end Rich.Main

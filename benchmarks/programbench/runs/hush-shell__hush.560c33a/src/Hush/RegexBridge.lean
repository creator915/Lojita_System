import Hush.Raw
import Hush.Types
import Hush.Runtime
import Hush.Regex
namespace Hush.RegexBridge
open Hush.Runtime Hush.Types

private def wantStr (p : Pos) : Val → R String
  | .str s => pure s
  | v => typeErr p v "string"

def call (name : String) (args : List Val) (p : Pos) : R Val := do
  if name == "std.regex" then
    let [arg] := args | arityErr p args.length 1
    let pat ← wantStr p arg
    if let some e := Hush.Raw.utf8Issue pat then return .error "invalid regex" (.str e)
    match Regex.compile pat with
    | .error e => return .error "invalid regex" (.str e)
    | .ok pattern =>
      let st ← get
      let id := st.patterns.size
      set {st with patterns := st.patterns.push pattern}
      newDict (["match","replace","split"].map fun k =>
          (k, .native ("std.regex<" ++ k ++ ">\x00" ++ toString id)))
  else
    let pre := (name.splitOn "\x00").headD ""
    let id := (name.drop (pre.length+1)).toString.toNat?.getD 0
    let some compiled := (← get).patterns[id]? | failAt p "invalid regex"
    let count := if pre == "std.regex<replace>" then 2 else 1
    if args.length != count then arityErr p args.length count
    let value ← wantStr p (args.headD .nil)
    if pre == "std.regex<match>" then return .bool (Regex.isMatch compiled value)
    if pre == "std.regex<split>" then return ← newArray ((Regex.split compiled value).map Val.str)
    return .str (Regex.replaceAll compiled value (← wantStr p (args[1]?.getD .nil)))

end Hush.RegexBridge

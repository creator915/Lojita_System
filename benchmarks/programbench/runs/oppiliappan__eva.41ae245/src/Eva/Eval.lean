import Eva.Types
import Eva.Parser
import Eva.Math
import Eva.Number
namespace Eva.Eval
open Eva.Types

private def cell (s : String) : String := String.ofList (List.replicate (8 - s.length) ' ') ++ s

-- The expression-level help tables have a per-session iteration order.
private def shuffle (seed : UInt64) (ls : List String) : List String × UInt64 := Id.run do
  let mut a := ls.toArray
  let mut v := seed
  for off in [:a.size] do
    let i := a.size - off - 1
    v := v * 6364136223846793005 + 1442695040888963407
    let j := (v >>> 32).toNat % (i+1)
    let x := a[i]?.getD ""
    let y := a[j]?.getD ""
    a := (a.setIfInBounds i y).setIfInBounds j x
  return (a.toList,v)

def menu (seed : UInt64) : String :=
  let (cs, seed) := shuffle seed ["pi","e"]
  let (fs, seed) := shuffle seed functions
  let (ops, _) := shuffle seed ["+", "/", "*", "%", "^", "-", "!"]
  let rows := fs.zipIdx.map fun (f,i) =>
    (if i > 0 && i % 9 == 0 then "\n" else "") ++ cell f
  "Constants\n" ++ String.join (cs.map cell) ++ "\n\nFunctions\n" ++
    String.join rows ++ "\n\nOperators\n" ++ String.intercalate " " ops ++ "\n"

def evaluate (seed : UInt64) (cfg : Settings) (prev : Previous) (s : String) : Except String Reply := do
  let cs := Parser.compact s
  if cs == ['h','e','l','p'] then throw (menu seed)
  let code ← Parser.parseCompact cs prev.isSome
  let x ← Eva.Math.run Eva.Number.readNumber cfg (prev.getD 0) code
  return Eva.Number.present cfg x

end Eva.Eval

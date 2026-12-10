import Repeat.Types
namespace Repeat.Substitution
open Repeat.Types

private def nested : List Char → Nat → Option Char → List Char → Option (String × List Char)
  | [], _, _, _ => none
  | '\\'::x::xs, n, some '\'', acc => nested xs n (if x == '\'' then none else some '\'') (x::'\\'::acc)
  | '\\'::x::xs, n, q, acc => nested xs n q (x::'\\'::acc)
  | c::cs, n, some q, acc => nested cs n (if c == q then none else some q) (c::acc)
  | ')'::cs, 0, none, acc => some (String.ofList acc.reverse, cs)
  | ')'::cs, n+1, none, acc => nested cs n none (')'::acc)
  | '('::cs, n, none, acc => nested cs (n+1) none ('('::acc)
  | c::cs, n, none, acc => nested cs n (if c == '\'' || c == '"' || c == '`' then some c else none) (c::acc)

private def ticks : List Char → List Char → Option (String × List Char)
  | [], _ => none
  | '\\'::x::xs, acc => ticks xs (if x == '`' || x == '$' || x == '\\' then x::acc else x::'\\'::acc)
  | '`'::cs, acc => some (String.ofList acc.reverse, cs)
  | c::cs, acc => ticks cs (c::acc)

private def scan : List Char → Option Char → List Char → Option (String × String × String)
  | [], _, _ => none
  | c::cs, some '\'', acc => scan cs (if c == '\'' then none else some '\'') (c::acc)
  | '\\'::x::cs, q, acc => scan cs q (x::'\\'::acc)
  | '$'::'('::'('::cs, q, acc => scan cs q ('('::'('::'$'::acc)
  | '$'::'('::cs, _, acc => (nested cs 0 none []).map fun (cmd,t) => (String.ofList acc.reverse,cmd,String.ofList t)
  | '`'::cs, _, acc => (ticks cs []).map fun (cmd,t) => (String.ofList acc.reverse,cmd,String.ofList t)
  | c::cs, some q, acc => scan cs (if c == q then none else some q) (c::acc)
  | c::cs, none, acc => scan cs (if c == '\'' || c == '"' then some c else none) (c::acc)

def find (word : String) : Option (String × String × String) := scan word.toList none []

def changeOne (key : String) (args : List String) (rs : List Redir) : Option (String × Cmd) := Id.run do
  for (w,i) in args.zipIdx do
    if let some (pre,cmd,post) := find w then
      return some (cmd, .simple (args.set i (pre ++ "${" ++ key ++ "}" ++ post)) rs)
  for (r,i) in rs.zipIdx do
    if let some (pre,cmd,post) := find r.arg then
      return some (cmd, .simple args (rs.set i {r with arg := pre ++ "${" ++ key ++ "}" ++ post}))
  return none

def command (key : String) : Cmd → Option (String × Cmd)
  | .simple as rs => changeOne key as rs
  | .forIn name (some ws) b => do
    let (sub, .simple newWs _) ← changeOne key ws [] | none
    return (sub,.forIn name (some newWs) b)
  | .caseOf w cases => do
    let (pre,cmd,post) ← find w
    return (cmd,.caseOf (pre ++ "${" ++ key ++ "}" ++ post) cases)
  | .redirected rs b => do
    let (sub,.simple _ rs') ← changeOne key [] rs | none
    return (sub,.redirected rs' b)
  | _ => none

end Repeat.Substitution

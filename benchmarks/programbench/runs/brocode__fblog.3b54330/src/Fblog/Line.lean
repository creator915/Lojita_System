import Fblog.Types
namespace Fblog.Line

open Fblog.Types

def esc := String.singleton (Char.ofNat 27)
def unparsed (line : String) : String := esc ++ "[1;38;2;255;135;22m??? >" ++ esc ++ "[0m " ++ line ++ "\n"

def ws (c : Char) : Bool :=
  let n := c.toNat
  (9 ≤ n && n ≤ 13) || n == 32 || n == 0x85 || n == 0xa0 || n == 0x1680 ||
    (0x2000 ≤ n && n ≤ 0x200a) || n == 0x2028 || n == 0x2029 || n == 0x202f || n == 0x205f || n == 0x3000

def splitPrefix (s : String) : String × String :=
  let (p,r) := s.toList.span (· != '{')
  (String.ofList (((p.dropWhile ws).reverse.dropWhile ws).reverse), String.ofList r)

private def panicCause (e : String) : Option (String × String) :=
  let trunc := "assertion failed: self.is_char_boundary(new_len)"
  if e.endsWith (": " ++ trunc) then some ("src/template.rs:61:15",trunc)
  else (if e.endsWith ": @fblog-rgb-r" then some "46" else if e.endsWith ": @fblog-rgb-g" then some "69"
        else if e.endsWith ": @fblog-rgb-b" then some "92" else none).map fun col =>
    ("src/template.rs:38:" ++ col,"called `Result::unwrap()` on an `Err` value: TryFromIntError(())")

private def writeRendered (result : Except String String) (acc : Emission) (isExtra : Bool) : Emission :=
  match result with
  | .ok s => {acc with out := acc.out ++ s ++ "\n"}
  | .error e =>
    match panicCause e with
    | some p => {acc with fatal := some p}
    | none =>
      let key := if isExtra then "   ??? >" else "??? >"
      let kind := if isExtra then "additional value" else "line"
      {acc with out := acc.out ++ esc ++ "[1;31m" ++ key ++ esc ++ "[0m Failed to process " ++ kind ++ ": " ++ e ++ "\n"}

def process (parse : String → Option J) (context : Opts → String → J → J)
    (extras : Opts → J → List (String × String)) (applyFilter : Opts → J → String × String × Bool)
    (main extra : J → Except String String) (o : Opts) (s : String) : Emission := Id.run do
  let (pre, payload) := if o.withPrefix then splitPrefix s else ("",s)
  let some (.obj ps) := parse payload | return {out := unparsed s}
  let raw := J.obj ps
  let (lua,err,keep) := applyFilter o raw
  let mut res : Emission := {out := lua,err := err}
  if !keep then return res
  res := writeRendered (main (context o pre raw)) res false
  if (o.dumpAll || !o.additional.isEmpty) && res.fatal.isNone then
    for (k,v) in extras o raw do
      res := writeRendered (extra (.obj [("key",.str k),("value",.str v)])) res true
      if res.fatal.isSome then break
  return res

end Fblog.Line

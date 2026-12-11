import Rnr.Types
import Rnr.RxBase
import Rnr.RxCase
import Rnr.RxParse
import Rnr.RxMachine
namespace Rnr.Regex

open Rnr.Types Rnr.RxBase Rnr.RxParse Rnr.RxMachine

inductive Piece where
  | literal (s : String)
  | capture (idx : Nat)
  deriving Inhabited

def captureNum (m : Machine) (name : String) : Option Nat :=
  let digits := (name.dropPrefix "+").toString
  digits.toNat? <|> (m.names.lookup name)

-- Bare $names are maximal ASCII word runs. Braces instead take everything
-- through the next '}', so dotted group names work here. Unknown captures
-- expand to the empty string; a dollar with no capture syntax stays literal.
def templateAux (m : Machine) (s : Input) : Nat → Nat → List Piece → List Piece
  | 0, _, acc => acc.reverse
  | fuel+1, i, acc => Id.run do
    if i ≥ s.size then return acc.reverse
    if atChar s i != '$' then
      let j := adv s i (· != '$')
      return templateAux m s fuel j (.literal (part s i j) :: acc)
    if atChar s (i+1) == '$' then return templateAux m s fuel (i+2) (.literal "$" :: acc)
    let braces := atChar s (i+1) == '{'
    let start := i + if braces then 2 else 1
    let j := if braces then adv s start (· != '}') else adv s start asciiWord
    if (braces && j ≥ s.size) || (!braces && start == j) then
      return templateAux m s fuel (i+1) (.literal "$" :: acc)
    let n := captureNum m (part s start j)
    let acc := match n with
      | some k => if k ≤ m.groups then .capture k :: acc else acc
      | none => acc
    return templateAux m s fuel (if braces then j+1 else j) acc

def template (m : Machine) (r : String) : List Piece :=
  let s := r.toList.toArray
  templateAux m s (s.size+1) 0 []

def expand (tpl : List Piece) (s : Input) (h : Hit) : String :=
  String.join (tpl.map fun
    | .literal t => t
    | .capture 0 => part s h.lo h.hi
    | .capture n =>
      let a := h.tags[2*n]?.getD s.size
      let b := h.tags[2*n+1]?.getD s.size
      part s a b)

def replaceAux (m : Machine) (tpl : List Piece) (xf : String → String) (limit : Nat) (s : Input) :
    Nat → Nat → Nat → Nat → List String → String
  | 0, _, pos, _, acc => String.join ((part s pos s.size :: acc).reverse)
  | fuel+1, i, pos, hits, acc =>
    if i > s.size || (limit != 0 && hits ≥ limit) then String.join ((part s pos s.size :: acc).reverse)
    else match search m s i with
    | none => String.join ((part s pos s.size :: acc).reverse)
    | some h =>
      let emptyMatch := h.lo == h.hi
      if emptyMatch && hits > 0 && pos == h.lo then
        replaceAux m tpl xf limit s fuel (h.hi+1) pos hits acc
      else
        let replacement := xf (expand tpl s h)
        let acc := replacement :: part s pos h.lo :: acc
        let j := if emptyMatch then h.hi+1 else h.hi
        replaceAux m tpl xf limit s fuel j h.hi (hits+1) acc

def rename (m : Machine) (tpl : List Piece) (xf : String → String) (limit : Nat) (name : String) : String :=
  let s := name.toList.toArray
  replaceAux m tpl xf limit s (s.size+1) 0 0 0 []

def errorText (cfg : Config) (why : String) : String :=
  if cfg.color == "always" then
    "\x1b[31mError: \x1b[0mBad expression provided\n\n\x1b[31m" ++ why ++ "\x1b[0m\n"
  else "Error: Bad expression provided\n\n" ++ why ++ "\n"

def prepare (cfg : Config) (ascii : String → String) : Except String (String → String) := do
  match cfg.mode with
  | .toAscii => return ascii
  | .fromFile => return id
  | .regex =>
    let chars := cfg.expression.toList.toArray
    let pat ← (parse chars).mapError (fun err => errorText cfg (showProblem chars err))
    let m ← (build pat).mapError (errorText cfg)
    let xf := match cfg.transform with
      | "upper" => Rnr.RxCase.upper
      | "lower" => Rnr.RxCase.lower
      | "ascii" => ascii
      | _ => id
    return rename m (template m cfg.replacement) xf cfg.limit

end Rnr.Regex

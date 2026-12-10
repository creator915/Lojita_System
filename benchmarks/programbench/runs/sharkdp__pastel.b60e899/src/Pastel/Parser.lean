import Pastel.Core
namespace Pastel.Parser
open Pastel.Core

-- Only the trim at the outer input boundary uses Unicode White_Space.
-- Inside parentheses the space grammar is SP/HT, not all whitespace.
private def nameKey (s : String) : String :=
  match s.toLower with
  | "cyan" => "aqua"
  | "magenta" => "fuchsia"
  | "grey" => "gray"
  | "darkgrey" => "darkgray"
  | "dimgrey" => "dimgray"
  | "lightgrey" => "lightgray"
  | "slategrey" => "slategray"
  | "darkslategrey" => "darkslategray"
  | "lightslategrey" => "lightslategray"
  | k => k

private def nibble (c : Char) : Option Nat :=
  let n := c.toNat
  if 48 <= n && n <= 57 then some (n-48)
  else if 65 <= n && n <= 70 then some (n-55)
  else if 97 <= n && n <= 102 then some (n-87)
  else none

private def fields (s : String) : Option (List String) := do
  let groups ← ((s.replace "\t" " ").splitOn ",").mapM fun g => do
    let ws := (g.splitOn " ").filter (!·.isEmpty)
    guard (!ws.isEmpty)
    return ws
  return groups.flatten

private def num (s : String) : Option Float :=
  if s.toLower == "inf" then some (1/0) else if s.toLower == "nan" then some (0/0) else number s

private def pct (s : String) : Option Float := do
  guard (s.endsWith "%")
  return (← num (s.dropEnd 1).toString) / 100

private def frac (s : String) : Option Float :=
  if s.endsWith "%" then pct s else num s

private def angle (s : String) : Option Float := do
  if s.endsWith "turn" then return (← num (s.dropEnd 4).toString) * 360
  if s.endsWith "grad" then return (← num (s.dropEnd 4).toString) * 0.9
  if s.endsWith "rad" then return (← num (s.dropEnd 3).toString) * (180 / 3.141592653589793)
  if s.endsWith "deg" then return ← num (s.dropEnd 3).toString
  if s.endsWith "°" then return ← num (s.dropEnd 1).toString
  num s

private def hexColor (s : String) : Option Color := do
  let u := if s.startsWith "#" then (s.drop 1).toString else s
  guard (u.length == 3 || u.length == 4 || u.length == 6 || u.length == 8)
  match ← u.toList.mapM nibble with
  | [r,g,b] => return fromBytes (17*r) (17*g) (17*b)
  | [r,g,b,a] => return fromBytes (17*r) (17*g) (17*b) (fl (17*a) / 255)
  | [r,i,g,j,b,k] => return fromBytes (16*r+i) (16*g+j) (16*b+k)
  | [r,i,g,j,b,k,a,l] => return fromBytes (16*r+i) (16*g+j) (16*b+k) (fl (16*a+l) / 255)
  | _ => none

private def channel (percent : Bool) (s : String) : Option Nat := do
  let x ← if percent then (pct s).map (· * 255) else num s
  return if x.isNaN || x >= 255 then 255 else if x <= 0 then 0 else x.round.toUInt64.toNat

private def tripleColor (sp : Spaces) (tag x y z : String) (a : Float) : Option Color := do
  match tag with
  | "rgb" | "rgba" =>
    let p := x.endsWith "%"
    return fromBytes (← channel p x) (← channel p y) (← channel p z) a
  | "hsl" | "hsla" =>
    return ⟨wrap (← angle x), clamp (← pct y), clamp (← pct z), a⟩
  | "hsv" | "hsva" =>
    let h := wrap (← angle x)
    let c := sp.fromHsv (h, ← pct y, ← pct z) a
    return if h == 360 then {c with h := 360} else c
  | _ =>
    match tag.toLower with
    | "lab" | "cielab" => return sp.fromLab (← num x, ← num y, ← num z) a
    | "lch" | "cielch" => return sp.fromLch (← num x, ← num y, ← angle z) a
    | "oklab" => return sp.fromOklab (← num x, ← num y, ← num z) a
    | "oklch" => return sp.fromOklch (← num x, ← num y, ← angle z) a
    | _ => none

private def applyColor (sp : Spaces) (tag args : String) : Option Color := do
  let xs ← fields args
  if tag == "gray" then
    let [s] := xs | none
    let v ← frac s
    guard (v >= 0)
    let b := byte v
    return fromBytes b b b
  match xs with
  | [x,y,z] => tripleColor sp tag x y z 1
  | [x,y,z,a] => tripleColor sp tag x y z (clamp (← frac a))
  | _ => none

def parse (sp : Spaces) (named : String → Option Color) (input : String) : Option Color := do
  let s := trimInput input
  match s.splitOn "(" with
  | [bare] => hexColor bare <|> applyColor sp "rgb" bare <|> named (nameKey bare)
  | [tag,rest] =>
    guard (rest.endsWith ")")
    applyColor sp tag (rest.dropEnd 1).toString
  | _ => none

end Pastel.Parser

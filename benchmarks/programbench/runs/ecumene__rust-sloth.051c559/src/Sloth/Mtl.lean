import Sloth.Types
import Sloth.ModelText
namespace Sloth.Mtl

open Sloth.Types Sloth.ModelText

-- Newest binding first, as material tables can redefine a name.
abbrev Library := List (String × RGB)

def channel (x : Float) : Nat :=
  let y := (x.toFloat32 * 255).toFloat
  if !(y > 0) then 0 else if y ≥ 255 then 255 else y.toUInt32.toNat

def diffuse (v : Vec) : RGB :=
  ⟨channel v.x, channel v.y, channel v.z⟩

def stash (name : String) (color : RGB) (lib : Library) : Library :=
  if name.isEmpty then lib else (name, color) :: lib

def syntaxError {α : Type} : Except String α := .error "MaterialParseError"

def parseLines (lines : List (Option String)) : Except String Library := do
  let mut name := ""
  let mut rgb : RGB := ⟨0,0,0⟩
  let mut lib := []
  for line in lines do
    let some s := line | throw "ReadError"
    match fields s with
    | [] => pure ()
    | key :: vals =>
      match key with
      | "newmtl" =>
        lib := stash name rgb lib
        name := afterKey s
        if name.isEmpty then throw "InvalidObjectName"
        rgb := ⟨0,0,0⟩
      | "Kd" | "Ka" | "Ks" =>
        let some v := vec vals | syntaxError
        if key == "Kd" then rgb := diffuse v
      | "Ns" | "Ni" | "d" =>
        let some _ := vals.head? >>= scalar | syntaxError
      | "illum" =>
        let some n := vals.head? >>= String.toNat? | syntaxError
        if n > 255 then syntaxError
      | "map_Ka" | "map_Kd" | "map_Ks" | "map_Ns" | "map_ns" | "map_d" |
        "map_Bump" | "map_bump" | "bump" =>
        if vals.isEmpty then syntaxError
      | _ => pure ()
  return stash name rgb lib

def lookup (lib : Library) (name : String) : Option RGB :=
  (lib.find? (fun kv => kv.1 == name)).map Prod.snd

end Sloth.Mtl

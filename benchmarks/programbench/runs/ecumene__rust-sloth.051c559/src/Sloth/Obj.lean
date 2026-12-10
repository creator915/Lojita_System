import Sloth.Types
import Sloth.ModelText
import Sloth.Mtl
namespace Sloth.Obj

open Sloth.Types Sloth.ModelText

def fault (file why : String) := loadError file ("tobj couldnt load/parse OBJ. " ++ why)

def libIndexPanic (loc : String) (n i : Nat) : Panic :=
  ⟨"/usr/local/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/tobj-3.2.2/src/lib.rs:" ++ loc,
   "index out of bounds: the len is " ++ toString n ++ " but the index is " ++ toString i⟩

structure Corner where
  p : Int := -1
  t : Int := -1
  n : Int := -1

abbrev Binding := Nat × RGB

structure ObjState where
  positions : Array Vec := #[]
  colorFloats : Nat := 0
  uvs : Nat := 0
  normals : Nat := 0
  facesRev : List (List Corner) := []
  materials : List (String × Binding) := []
  numMaterials : Nat := 0
  selected : Option Binding := none
  lastLibError : Option String := none
  trisRev : List Tri := []
  unassigned : Bool := false

def acceptMtl (s : ObjState) : Except String Mtl.Library → ObjState
  | .error e => {s with lastLibError := some e}
  | .ok newestFirst => Id.run do
    let mut n := s.numMaterials
    let mut table := s.materials
    for (name, rgb) in newestFirst.reverse do
      table := (name, n, rgb) :: table
      n := n+1
    return {s with numMaterials := n, materials := table}

def signedIndex (s : String) : Option Int := do
  let i ← match s.toList with
    | '+' :: t => (String.ofList t).toNat?.map Int.ofNat
    | _ => s.toInt?
  if i < -9223372036854775808 || i > 9223372036854775807 then none else some i

def relativeIndex (i : Int) (length : Nat) :=
  if i < 0 then (length : Int) + i else i - 1

def corner (file : String) (s : ObjState) (token : String) : Except Panic Corner := do
  let mut k := 0
  let mut v : Corner := {}
  for p in token.splitOn "/" do
    if !p.isEmpty then
      let some i := signedIndex p | throw (fault file "face parse error")
      match k with
      | 0 => v := {v with p := relativeIndex i s.positions.size}
      | 1 => v := {v with t := relativeIndex i s.uvs}
      | 2 => v := {v with n := relativeIndex i s.normals}
      | _ => throw (libIndexPanic "733:25" 3 k)
    k := k+1
  return v

def outOfRange (i : Int) (n : Nat) : Bool := i < 0 || n ≤ i.toNat

def point (file : String) (s : ObjState) (v : Corner) : Except Panic Vec := do
  if outOfRange v.p s.positions.size then throw (fault file "face vertex index out of bounds")
  if s.colorFloats != 0 && 3 * v.p.toNat + 2 ≥ s.colorFloats then
    throw (fault file "face vertex color index out of bounds")
  if s.uvs != 0 && v.t != -1 && outOfRange v.t s.uvs then
    throw (fault file "face texcoord index out of bounds")
  if s.normals != 0 && v.n != -1 && outOfRange v.n s.normals then
    throw (fault file "face normal index out of bounds")
  let some pt := s.positions[v.p.toNat]? | throw (fault file "face vertex index out of bounds")
  return pt

-- Positive indices are resolved at a model boundary, not at the face line.
-- An unknown material ID does not split the model if it was already unknown.
def flush (file : String) (s : ObjState) : Except Panic ObjState := do
  let mut rev := s.trisRev
  let mut unassigned := s.unassigned
  let color := (s.selected.map Prod.snd).getD ⟨1,1,1⟩
  for face in s.facesRev.reverse do
    match face with
    | [] => throw (libIndexPanic "949:37" 0 0)
    | i :: j :: k :: ks =>
      let a ← point file s i
      let mut b ← point file s j
      for idx in k :: ks do
        let c ← point file s idx
        rev := {a, b, c, color} :: rev
        b := c
      if s.selected.isNone then unassigned := true
    | _ => pure ()
  return {s with facesRev := [], trisRev := rev, unassigned}

def objLine (file line : String) (s : ObjState) : List String → Except Panic ObjState
  | "v" :: vals => do
    let some p := vec vals | throw (fault file "position parse error")
    let extra := ((vals.drop 3).take 3).takeWhile (fun w => (scalar w).isSome)
    return {s with positions := s.positions.push p, colorFloats := s.colorFloats + extra.length}
  | "vn" :: vals => do
    let some _ := vec vals | throw (fault file "normal parse error")
    return {s with normals := s.normals+1}
  | "vt" :: vals => do
    match vals with
    | u :: v :: _ =>
      if (scalar u).isSome && (scalar v).isSome then return {s with uvs := s.uvs+1}
      else throw (fault file "texcoord parse error")
    | _ => throw (fault file "texcoord parse error")
  | "f" :: vals | "l" :: vals => do
    let face ← vals.mapM (corner file s)
    return {s with facesRev := face :: s.facesRev}
  | "o" :: _ | "g" :: _ => flush file s
  | "usemtl" :: _ => do
    let name := afterKey line
    if name.isEmpty then throw (fault file "material parse error")
    let newMat := (s.materials.find? (fun kv => kv.1 == name)).map Prod.snd
    if newMat.map Prod.fst == s.selected.map Prod.fst then return s
    let s' ← flush file s
    return {s' with selected := newMat}
  | _ => .ok s

def finish (file : String) (state : ObjState) : Except Panic Mesh := do
  let s ← flush file state
  if s.numMaterials == 0 then
    if let some e := s.lastLibError then throw (badMaterials e)
  else if s.unassigned then
    throw ⟨"src/geometry.rs:110:60", "called `Option::unwrap()` on a `None` value"⟩
  return s.trisRev.reverse.toArray

inductive ParseStep where
  | done (result : Except Panic Mesh)
  | material (name : String) (state : ObjState) (rest : List (Option String))

def resume (file : String) (lines : List (Option String)) (s : ObjState) : ParseStep :=
  match lines with
  | [] => .done (finish file s)
  | none :: _ => .done (.error (fault file "read error"))
  | some line :: rest =>
    match fields line with
    | "mtllib" :: path :: _ => .material path s rest
    | ["mtllib"] => .done (.error (fault file "material parse error"))
    | ts =>
      match objLine file line s ts with
      | .ok next => resume file rest next
      | .error e => .done (.error e)

end Sloth.Obj

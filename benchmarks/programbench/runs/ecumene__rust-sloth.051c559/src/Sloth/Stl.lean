import Sloth.Types
import Sloth.ModelText
import LojitaCtx.Posix.Types
namespace Sloth.Stl

open Sloth.Types Sloth.ModelText LojitaCtx.Posix

def finite (x : Float) : Except String Float :=
  if x.isNaN then .error "expected finite f32, got NaN which is Nan"
  else if x.isInf then
    .error ("expected finite f32, got " ++ (if x < 0 then "-inf" else "inf") ++
      " which is Infinite")
  else .ok x

def number (s : String) : Except String Float := do
  let some x := scalar s | throw "invalid float literal"
  finite x

def xyz (x y z : String) : Except String Vec := do
  return ⟨← number x, ← number y, ← number z⟩

def showTokens (t : List String) := "[" ++ ", ".intercalate (t.map debugString) ++ "]"

inductive Phase where
  | facet | outer | vertexA | vertexB (a : Vec) | vertexC (a b : Vec)
  | endLoop (a b c : Vec) | endFacet (a b c : Vec)

def expected : Phase → String
  | .facet => "facet or endsolid."
  | .outer => showTokens ["outer", "loop"]
  | .vertexA | .vertexB _ | .vertexC _ _ => "vertex"
  | .endLoop .. => showTokens ["endloop"]
  | .endFacet .. => showTokens ["endfacet"]

def matchLine (ph : Phase) (got want : List String) : Except String Unit :=
  if got == want then .ok ()
  else .error ("expected " ++ expected ph ++ ", got " ++ showTokens got)

def vertex : List String → Except String Vec
  | ["vertex", x, y, z] => xyz x y z
  | got => .error ("vertex f32 f32 f32, got " ++ showTokens got)

/-- The first line has already selected the ASCII grammar. Each production
consumes an entire nonblank line; diagnostics quote the actual token vector. -/
def textFacets (lines : List (Option String)) : Except String Mesh := do
  let mut phase := Phase.facet
  let mut tris : Mesh := #[]
  for line in lines do
    let some s := line | throw "stream did not contain valid UTF-8"
    let ts := fields s
    if !ts.isEmpty then
      match phase with
      | .facet =>
        match ts with
        | "endsolid" :: _ => return tris
        | ["facet", "normal", x, y, z] =>
          let _ ← xyz x y z
          phase := .outer
        | _ => throw ("invalid facet header: " ++ showTokens ts)
      | .outer =>
        matchLine phase ts ["outer", "loop"]
        phase := .vertexA
      | .vertexA => phase := .vertexB (← vertex ts)
      | .vertexB a => phase := .vertexC a (← vertex ts)
      | .vertexC a b => phase := .endLoop a b (← vertex ts)
      | .endLoop a b c =>
        matchLine phase ts ["endloop"]
        phase := .endFacet a b c
      | .endFacet a b c =>
        matchLine phase ts ["endfacet"]
        tris := tris.push {a, b, c}
        phase := .facet
  throw ("EOF while expecting " ++ expected phase)

def u32le (bytes : ByteArray) (i : Nat) : UInt32 :=
  let u := fun j => (bytes[i+j]?.getD 0).toUInt32
  u 0 ||| (u 1 <<< 8) ||| (u 2 <<< 16) ||| (u 3 <<< 24)

def shortRead := "failed to fill whole buffer"

def binaryFloat (bytes : ByteArray) (i : Nat) : Except String Float :=
  if i + 4 ≤ bytes.size then .ok (Float32.ofBits (u32le bytes i)).toFloat
  else .error shortRead

def binaryVec (bytes : ByteArray) (i : Nat) : Except String Vec := do
  return ⟨← binaryFloat bytes i, ← binaryFloat bytes (i+4), ← binaryFloat bytes (i+8)⟩

def binary (bytes : ByteArray) : Except String Mesh := do
  if bytes.size < 84 then throw shortRead
  let count := (u32le bytes 80).toNat
  let mut tris : Mesh := #[]
  for k in [0:count] do
    let i := 84 + 50*k
    let _ ← binaryVec bytes i
    let a ← binaryVec bytes (i+12)
    let b ← binaryVec bytes (i+24)
    let c ← binaryVec bytes (i+36)
    if i + 50 > bytes.size then throw shortRead
    tris := tris.push {a, b, c}
  return tris

def parse (bs : Bytes) : Except String Mesh :=
  if bs.take 6 == "solid ".toUTF8.data.toList then
    match linesOfBytes bs with
    | some _ :: tail => textFacets tail
    | _ => binary bs.toByteArray
  else binary bs.toByteArray

end Sloth.Stl

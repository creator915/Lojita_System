import Sloth.Types
namespace Sloth.Frames
open Sloth.Types

structure Settings where
  image : Bool
  width : Nat
  height : Nat
  plain : Bool
  angles : Vec
  frames : Option Int
  deriving Inhabited, Repr

private def failure (ty kind : String) : Output :=
  { code := 1, err := "Error: Parse" ++ ty ++ "Error { kind: " ++ kind ++ " }\n" }

private def digits (limit : Nat) (overflow : String) (n : Nat) : List Char → Except Output Nat
  | [] => .ok n
  | c :: cs =>
    if !c.isDigit then .error (failure "Int" "InvalidDigit")
    else
      let k := 10*n + (c.toNat - '0'.toNat)
      if k > limit then .error (failure "Int" overflow) else digits limit overflow k cs

private def integer (signed : Bool) (s : String) : Except Output Int := do
  if s.isEmpty then throw (failure "Int" "Empty")
  let (neg, cs) := match s.toList with
    | '+' :: cs => (false, cs)
    | '-' :: cs => (true, cs)
    | cs => (false, cs)
  if cs.isEmpty || (neg && !signed) then throw (failure "Int" "InvalidDigit")
  let limit := if signed then (if neg then 2147483648 else 2147483647) else 18446744073709551615
  let n ← digits limit (if neg then "NegOverflow" else "PosOverflow") 0 cs
  return if neg then -(Int.ofNat n) else Int.ofNat n

private def angle : Option String → Except Output Float
  | none => .ok 0
  | some s =>
    match decimal s with
    | some v => .ok v
    | none => .error (failure "Float" (if s.isEmpty then "Empty" else "Invalid"))

private def angles (x y z : Option String) : Except Output Vec := do
  let a ← angle x
  let b ← angle y
  let c ← angle z
  return ⟨a,b,c⟩

def configure (o : Options) : Except Output Settings := do
  let root ← angles o.parentYaw o.parentPitch o.parentRoll
  if !o.image then return ⟨false,0,0,o.plain,root,none⟩
  let w ← integer false (o.width.getD "")
  let h ← match o.height with | some s => integer false s | none => pure w
  let rot ← angles o.yaw o.pitch o.roll
  let frames ← o.frames.mapM (integer true)
  return ⟨true,w.toNat,h.toNat,o.plain,rot,frames⟩

private def rgbText (sep : String) (c : RGB) :=
  toString c.r ++ sep ++ toString c.g ++ sep ++ toString c.b

def fragment (plain web : Bool) (pixels : Array Pixel) (first stop : Nat) : String := Id.run do
  let mut acc := ""
  let mut last : Option RGB := none
  let mut header := ""
  for i in [first:min stop pixels.size] do
    let p := pixels[i]!
    if plain then acc := acc.push p.ch
    else
      if last != some p.color then
        last := some p.color
        header := if web then "<span style=\"color:rgb(" ++ rgbText "," p.color ++ ")\">"
                  else "\x1b[48;2;25;25;25m\x1b[38;2;" ++ rgbText ";" p.color ++ "m"
      acc := (acc ++ header).push p.ch
      if !web then acc := acc ++ "\x1b[49m\x1b[39m"
  return acc

def format (plain web : Bool) (pixels : Array Pixel) : String :=
  let text := fragment plain web pixels 0 pixels.size
  if plain then text.push '\n' else text

def panicText (pid : Nat) (p : Panic) : String :=
  "\nthread 'main' (" ++ toString pid ++ ") panicked at " ++ p.loc ++ ":\n" ++ p.msg ++
  "\nnote: run with `RUST_BACKTRACE=1` environment variable to display a backtrace\n"

end Sloth.Frames

import LojitaCtx.Posix.Types
import Diffr.Types
namespace Diffr.Colors
open LojitaCtx.Posix

-- Keep named and indexed inks distinct: intense changes only the former.
private inductive Ink where
  | named (slot : Nat)
  | indexed (n : Nat)
  | rgb (r g b : Nat)

private structure Style where
  fg : Option Ink := none
  bg : Option Ink := none
  bold : Bool := false
  dimmed : Bool := false
  italic : Bool := false
  underline : Bool := false
  intense : Bool := false

private def refined (bg : Nat) : Style :=
  { bold := true, fg := some (.rgb 255 255 255), bg := some (.named bg) }

private structure Palette where
  added : Style := { fg := some (.named 2) }
  removed : Style := { fg := some (.named 1) }
  refineAdded : Style := refined 2
  refineRemoved : Style := refined 1

private def namedSlot (s : String) : Option Nat :=
  match s.toLower with
  | "black" => some 0
  | "red" => some 1
  | "green" => some 2
  | "yellow" => some 3
  | "blue" => some 4
  | "magenta" => some 5
  | "cyan" => some 6
  | "white" => some 7
  | _ => none

-- 16 is outside both accepted radices.
private def digit (c : Char) : Nat :=
  if '0' ≤ c && c ≤ '9' then c.toNat - '0'.toNat
  else if 'a' ≤ c && c ≤ 'f' then c.toNat - 'a'.toNat + 10
  else if 'A' ≤ c && c ≤ 'F' then c.toNat - 'A'.toNat + 10
  else 16

private def numeral (s : String) : Nat × List Char :=
  match s.toList with
  | '0' :: 'x' :: cs => (16, cs)
  | cs => (10, cs)

private def byteValue (s : String) : Option Nat :=
  let (radix, cs) := numeral s
  let ds := match cs with | '+' :: tail => tail | rest => rest
  if ds.isEmpty then none
  else ds.foldlM (fun n c =>
    let d := digit c
    let v := n * radix + d
    if d < radix && v < 256 then some v else none) 0

private def rgbError (s : String) : String :=
  "unexpected color value: unrecognized RGB color triple, should be '[0-255],[0-255],[0-255]' (or a hex triple), but is '" ++ s ++ "'\n"

private def parseInk (s : String) : Except String (Option Ink) :=
  match s.splitOn "," with
  | [r, g, b] =>
    match byteValue r, byteValue g, byteValue b with
    | some x, some y, some z => .ok (some (.rgb x y z))
    | _, _, _ => .error (rgbError s)
  | [_] =>
    if s == "none" then .ok none
    else match namedSlot s with
      | some k => .ok (some (.named k))
      | none =>
        match byteValue s with
        | some n => .ok (some (.indexed n))
        | none =>
          if s.toList.all (fun c => digit c < 16) then
            .error ("unexpected color value: unrecognized ansi256 color number, should be '[0-255]' (or a hex number), but is '" ++ s ++ "'\n")
          else
            .error ("unexpected color value: unrecognized color name '" ++ s ++ "'. Choose from: black, blue, green, red, cyan, magenta, yellow, white\n")
  | _ => .error (rgbError s)

private def flag (s : Style) : String → Option Style
  | "bold" => some { s with bold := true }
  | "nobold" => some { s with bold := false }
  | "italic" => some { s with italic := true }
  | "noitalic" => some { s with italic := false }
  | "underline" => some { s with underline := true }
  | "nounderline" => some { s with underline := false }
  | "dimmed" => some { s with dimmed := true }
  | "nodimmed" => some { s with dimmed := false }
  | "intense" => some { s with intense := true }
  | "nointense" => some { s with intense := false }
  | "none" => some {}
  | _ => none

private def attributes (face : String) (s : Style) : List String → Except String Style
  | [] => .ok s
  | key :: more =>
    if key == "foreground" || key == "background" then
      match more with
      | [] => .error ("error parsing color: missing color value for face '" ++ face ++ "'\n")
      | v :: rest => do
        let ink ← parseInk v
        attributes face (if key == "foreground" then { s with fg := ink } else { s with bg := ink }) rest
    else match flag s key with
      | some next => attributes face next more
      | none => .error ("unexpected attribute name: got '" ++ key ++ "', expected foreground|background|italic|noitalic|bold|nobold|dimmed|nodimmed|intense|nointense|underline|nounderline|none\n")

private def faceError (s : String) : String :=
  "unexpected face name: got '" ++ s ++ "', expected added|refine-added|removed|refine-removed\n"

private def applySpec (p : Palette) (spec : String) : Except String Palette := do
  match spec.splitOn ":" with
  | [] => throw (faceError "")
  | face :: keys =>
    let update := fun s => attributes face s keys
    match face with
    | "added" => return { p with added := ← update p.added }
    | "removed" => return { p with removed := ← update p.removed }
    | "refine-added" => return { p with refineAdded := ← update p.refineAdded }
    | "refine-removed" => return { p with refineRemoved := ← update p.refineRemoved }
    | _ => throw (faceError face)

private def inkCode (bg intense : Bool) (ink : Ink) : String :=
  let extended := if bg then "48;" else "38;"
  match ink with
  | .named i =>
    if intense then extended ++ "5;" ++ toString (8 + i)
    else toString ((if bg then 40 else 30) + i)
  | .indexed n => extended ++ "5;" ++ toString n
  | .rgb r g b => extended ++ "2;" ++ toString r ++ ";" ++ toString g ++ ";" ++ toString b

private def encode (s : Style) : Bytes :=
  let sgr := fun (params : String) => "\x1b[" ++ params ++ "m"
  let attr := fun enabled params => if (enabled : Bool) then sgr params else ""
  let color := fun bg (ink : Option Ink) =>
    match ink with
    | none => ""
    | some c => sgr (inkCode bg s.intense c)
  Types.b (attr s.bold "1" ++ attr s.dimmed "2" ++ attr s.italic "3" ++ attr s.underline "4" ++
    color false s.fg ++ color true s.bg)

def parse (specs : List String) : Except String Diffr.Types.Colors := do
  let p ← specs.foldlM applySpec ({} : Palette)
  return { added := encode p.added, removed := encode p.removed,
           refineAdded := encode p.refineAdded, refineRemoved := encode p.refineRemoved }

end Diffr.Colors

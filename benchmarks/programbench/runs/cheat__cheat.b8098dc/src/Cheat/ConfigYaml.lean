import Cheat.Types
import Cheat.ConfigFlow
namespace Cheat.ConfigYaml
open Cheat.Types Cheat.ConfigFlow

structure SourceLine where
  no : Nat
  col : Nat
  txt : String
  deriving Inhabited

def dash (s : String) : Bool :=
  s == "-" || s.startsWith "- " || s.startsWith "-\t"

def docLines (input : String) : Except String (List SourceLine) := do
  let mut ls := []
  let mut n := 0
  let mut began := false
  for raw in ((input.replace "\r\n" "\n").replace "\r" "\n").splitOn "\n" do
    n := n+1
    let r := if n == 1 && raw.toList.head? == some (Char.ofNat 0xfeff) then
      String.ofList (raw.toList.drop 1) else raw
    let col := (r.toList.takeWhile (· == ' ')).length
    let t := trim (stripComment r)
    if t.isEmpty then continue
    if col == 0 && (t == "---" || t == "..." || t.startsWith "--- ") then
      if began || t == "..." then break
      began := true
      let after := trim (String.ofList (t.toList.drop 3))
      if !after.isEmpty then ls := ⟨n,0,after⟩ :: ls
      continue
    began := true
    if (r.toList.drop col).head? == some '\t' then
      if ls.isEmpty || ls.head?.any (fun l : SourceLine => l.txt.endsWith ":") then
        throw (atLine (if n == 1 then 0 else n) "found character that cannot start any token")
      throw (atLine (max 2 (n-1)) "found a tab character that violates indentation")
    ls := ⟨n,col,t⟩ :: ls
  return ls.reverse

def collectionStart (s : String) : Option (Char × List Char) := do
  let s := if dash s then trim (String.ofList (s.toList.drop 1)) else s
  let s := match splitKey s false with | (_, some v) => trim v | _ => s
  let s := match startsAnchor s with | some (_,v) => v | none => s
  match s.toList with
  | '[' :: cs => some (']',cs)
  | '{' :: cs => some ('}',cs)
  | _ => none

def flowOpen (s : String) : Bool :=
  match collectionStart s with
  | none => false
  | some (e,rest) => (cutRaw (fun c _ _ => c == e) true 0 none false [] rest).2.isNone

/-- Join physical continuation lines of flow-style YAML values. -/
def logicalLines (ls : List SourceLine) : List SourceLine := Id.run do
  let mut lines : List SourceLine := []
  let mut pending : Option SourceLine := none
  let mut lastN := 0
  for l in ls do
    let line := match pending with
      | none => l
      | some head => {head with txt := head.txt ++ String.ofList (List.replicate (l.no-lastN) '\n') ++ l.txt}
    if flowOpen line.txt then pending := some line
    else
      lines := line :: lines
      pending := none
    lastN := l.no
  return ((pending.toList) ++ lines).reverse

abbrev ParseLines := List SourceLine → Except String YVal

def literalBlock (n : Nat) (indicator : String) (children : List SourceLine) : YVal := Id.run do
  let refCol := (children.head?.map SourceLine.col).getD 0
  let mut prev := n
  let mut out := ""
  for l in children do
    let gap := l.no - (prev+1)
    let sep := if prev == n then "" else if indicator.startsWith ">" && gap == 0 then " " else "\n"
    out := out ++ sep ++ String.ofList (List.replicate gap '\n') ++
      String.ofList (List.replicate (l.col-refCol) ' ') ++ l.txt
    prev := l.no
  if !children.isEmpty && !indicator.endsWith "-" then out := out ++ "\n"
  return .atom n out true

def decodePiece (sub : ParseLines) (n : Nat) (s : String)
    (children : List SourceLine) : Except String YVal := do
  let anch := startsAnchor s
  let expr := (anch.map Prod.snd).getD s
  let value ←
    if expr.isEmpty then
      if children.isEmpty then pure (.atom n "" false) else sub children
    else if ["|","|-","|+",">",">-",">+"].contains expr then
      pure (literalBlock n expr children)
    else do
      if dash expr then throw (atLine (if n == 1 then 0 else n) "block sequence entries are not allowed in this context")
      if (splitKey expr false).2.isSome then
        throw (atLine (if n == 1 then 0 else n) "mapping values are not allowed in this context")
      for l in children do
        if (splitKey l.txt false).2.isSome then
          throw (atLine l.no "mapping values are not allowed in this context")
      let joined := " ".intercalate (expr :: children.map SourceLine.txt)
      flow (joined.length+2) n joined
  return match anch with | some (a,_) => .anchor n a value | none => value

def fields (sub : ParseLines) (col : Nat) : Nat → List SourceLine →
    Except String (List (Nat × String × YVal))
  | 0, _ => .error "yaml: exceeded maximum nesting depth"
  | _+1, [] => pure []
  | fuel+1, l :: ls => do
    if l.col != col || dash l.txt then throw (atLine (l.no-1) "did not find expected key")
    let (key,rest) := splitKey l.txt false
    let some v := rest | throw (atLine l.no "could not find expected ':'")
    if key.isEmpty then throw (atLine (l.no-1) "did not find expected key")
    let (name,_) ← quoteValue (trim key) l.no
    let v := trim v
    let bare := (startsAnchor v |>.map Prod.snd).getD v
    let nestedSeq := bare.isEmpty
    let child := ls.takeWhile (fun x => x.col > col || (nestedSeq && x.col == col && dash x.txt))
    let y ← decodePiece sub l.no v child
    let tail ← fields sub col fuel (ls.drop child.length)
    return (l.no,name,y) :: tail

def items (sub : ParseLines) (col : Nat) (firstNo : Nat) : Nat →
    List SourceLine → Except String (List YVal)
  | 0, _ => .error "yaml: exceeded maximum nesting depth"
  | _+1, [] => pure []
  | fuel+1, l :: ls => do
    if l.col != col || !dash l.txt then
      throw (atLine (firstNo-1) "did not find expected '-' indicator")
    let after := l.txt.toList.drop 1
    let col2 := col + 1 + (after.takeWhile Char.isWhitespace).length
    let v := trim (String.ofList after)
    let child := ls.takeWhile (·.col > col)
    let y ←
      if v.isEmpty && child.isEmpty then pure (.atom l.no "" false)
      else if v.isEmpty then sub child
      else if (splitKey v false).2.isSome || dash v then
        match child.find? (·.col < col2) with
        | some _ => throw (atLine (firstNo-1) "did not find expected '-' indicator")
        | none => sub (⟨l.no,col2,v⟩ :: child)
      else decodePiece sub l.no v child
    return y :: (← items sub col firstNo fuel (ls.drop child.length))

def block : Nat → ParseLines
  | 0, _ => .error "yaml: exceeded maximum nesting depth"
  | _+1, [] => pure (.atom 1 "" false)
  | fuel+1, l :: ls => do
    let sub := block fuel
    if dash l.txt then
      return .arr l.no (← items sub l.col l.no (ls.length+2) (l::ls))
    else if (splitKey l.txt false).2.isSome then
      return .obj l.no (← fields sub l.col (ls.length+2) (l::ls))
    else
      return ← decodePiece sub l.no l.txt ls

abbrev Anchors := List (String × YVal)

def resolve : Nat → YVal → StateT Anchors (Except String) YVal
  | 0, _ => throw "yaml: exceeded maximum nesting depth"
  | k+1, y => do
    match y with
    | .atom .. => return y
    | .arr n xs => return .arr n (← xs.mapM (resolve k))
    | .obj n kv =>
      let entries ← kv.mapM fun (ln,key,v) => do
        let v' ← resolve k v
        return (ln,key,v')
      return .obj n entries
    | .alias _ name =>
      let anchors ← get
      let some (_,v) := anchors.find? (fun e => e.1 == name)
        | throw ("yaml: unknown anchor '" ++ name ++ "' referenced")
      return v
    | .anchor _ name val =>
      let v ← resolve k val
      modify ((name,v) :: ·)
      return v

def parse (input : String) : Except String YVal := do
  let ls := logicalLines (← docLines input)
  let y ← block (ls.length*2+4) ls
  let (v,_) ← (resolve (input.length+4) y).run []
  return v

end Cheat.ConfigYaml

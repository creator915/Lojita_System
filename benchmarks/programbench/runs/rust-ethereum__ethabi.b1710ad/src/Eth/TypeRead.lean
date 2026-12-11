import Eth.Types
namespace Eth.TypeRead

open Eth.Types

private def badName {α : Type} (name : String) : R α :=
  .error ("Invalid name: " ++ name)

private def badSize {α : Type} (why : String) : R α :=
  .error ("Integer parsing error: " ++ why ++ "\n\nCaused by:\n    " ++ why)

private def readDigits : List Char → Nat → R Nat
  | [], n => .ok n
  | c :: cs, n =>
    if '0' ≤ c && c ≤ '9' then
      let n' := 10*n + (c.toNat - 48)
      if n' > 18446744073709551615 then badSize "number too large to fit in target type"
      else readDigits cs n'
    else badSize "invalid digit found in string"

private def readSize : List Char → R Nat
  | [] => badSize "cannot parse integer from empty string"
  | ['+'] => badSize "invalid digit found in string"
  | '+' :: cs => readDigits cs 0
  | cs => readDigits cs 0

private def baseType (name : String) : R Ty :=
  match name with
  | "address" => .ok .address
  | "bool" => .ok .bool
  | "string" => .ok .string
  | "bytes" => .ok .bytes
  | "int" => .ok (.sint 256)
  | "uint" => .ok (.uint 256)
  | "tuple" => .ok (.tuple [])
  | _ =>
    if name.startsWith "uint" then Ty.uint <$> readSize (name.toList.drop 4)
    else if name.startsWith "int" then Ty.sint <$> readSize (name.toList.drop 3)
    else if name.startsWith "bytes" then Ty.fixedBytes <$> readSize (name.toList.drop 5)
    else .ok (.uint 8)

private def missingBracket {α : Type} (name : String) (dynamic : Bool) : R α :=
  let pos := if dynamic then "130:53" else "135:53"
  .error ("PANIC:\nthread 'main' (7) panicked at ethabi/src/param_type/reader.rs:" ++ pos ++
    ":\nbyte index 18446744073709551615 is out of bounds of `" ++ name ++
    "`\nnote: run with `RUST_BACKTRACE=1` environment variable to display a backtrace")

-- A span keeps both the field and the scanner's original tail. A nested
-- close can commit an inline tuple before the surrounding close is reached.
private structure Field where
  chars : List Char
  tailFromStart : List Char

private def addField (revPiece tailFromStart : List Char) (acc : List Field) : List Field :=
  if revPiece.isEmpty then acc else ⟨revPiece.reverse, tailFromStart⟩ :: acc

private def scanFields (whole : String) : List Char → Nat → List Char → List Char →
    List Field → R (List Field)
  | [], _, revPiece, tailFromStart, acc => .ok (addField revPiece tailFromStart acc).reverse
  | c :: cs, depth, revPiece, tailFromStart, acc =>
    if c == ',' && depth == 0 then
      scanFields whole cs 0 [] cs (addField revPiece tailFromStart acc)
    else if c == '(' then
      scanFields whole cs (depth+1) (c :: revPiece) tailFromStart acc
    else if c == ')' && depth == 0 then badName whole
    else
      scanFields whole cs (if c == ')' then depth-1 else depth) (c :: revPiece) tailFromStart acc

private def fieldsOf (whole : String) (cs : List Char) : R (List Field) :=
  scanFields whole cs 0 [] cs []

-- Split at the corresponding close; end of input also ends a pending field.
private def groupBody : List Char → Nat → List Char → List Char × List Char
  | [], _, acc => (acc.reverse, [])
  | c :: cs, depth, acc =>
    if c == ')' && depth == 0 then (acc.reverse, cs)
    else
      let d := if c == '(' then depth+1 else if c == ')' then depth-1 else depth
      groupBody cs d (c :: acc)

private def groupOf (f : Field) : Option (List Char × List Char) :=
  match f.chars.dropWhile (· != '(') with
  | '(' :: cs => some (groupBody cs 0 [])
  | _ => none

private def spelling (body suffix : List Char) : String :=
  String.ofList ('(' :: (body ++ ')' :: suffix))

private def isEmptyTuple : Ty → Bool
  | .tuple [] => true
  | _ => false

-- Within a first-level component the scanner has a single pending group.
-- Finishing a deeper inline spelling emits the pending group and starts a
-- fresh one. The raw mark for a nonempty remainder is the most recent open.
private def inlineGroups (read : String → R Ty) (whole : String) :
    List Field → List Ty → List Ty → Option (List Char) → R (List Ty)
  | [], pending, acc, mark => do
    if !pending.isEmpty then
      if let some start := mark then
        let last ← read (String.ofList (start ++ [')']))
        return (last :: acc).reverse
      return (.tuple pending.reverse :: acc).reverse
    return acc.reverse
  | f :: fs, pending, acc, mark => do
    match groupOf f with
    | none =>
      -- After a nested group, keep the mark until either the next group
      -- opens or the surrounding close consumes the remaining spelling.
      let t ← read (String.ofList f.chars)
      inlineGroups read whole fs (t :: pending) acc mark
    | some (inside, suffix) =>
      if suffix.contains '(' then badName whole
      else
        let t ← read (spelling inside suffix)
        let members := if isEmptyTuple t then pending else t :: pending
        let acc' := if members.isEmpty then acc else Ty.tuple members.reverse :: acc
        inlineGroups read whole fs [] acc' (some (f.tailFromStart.dropWhile (· != '(')))

private def fieldTypes (read : String → R Ty) (whole : String) (f : Field) : R (List Ty) := do
  match groupOf f with
  | none => return [← read (String.ofList f.chars)]
  | some (inside, suffix) =>
    if suffix.contains '(' then badName whole
    else if inside.isEmpty then
      if suffix.isEmpty then return []
      else return [← read (String.ofList suffix)]
    else if !inside.contains '(' then
      let t ← read (spelling inside suffix)
      return if isEmptyTuple t then [] else [t]
    else
      let fs ← fieldsOf whole inside
      if let [sole] := fs then
        if let some (sub, []) := groupOf sole then
          if sub.contains '(' then
            let t ← read (spelling inside [])
            if let .tuple parts := t then
              return parts ++ (← if suffix.isEmpty then pure [] else do pure [← read (String.ofList suffix)])
      let gs ← inlineGroups read whole fs [] [] none
      if suffix.isEmpty then return gs
      return gs ++ [← read (String.ofList suffix)]

private def typeSlice (s loc : String) (a b : Nat) : R String :=
  checkedSlice s s.toUTF8 (some ("ethabi/src/param_type/reader.rs:" ++ loc)) a b

-- With no nested parentheses, completed comma fields can be parsed immediately.
private def flatTuple (read : String → R Ty) (s : String) (bs : ByteArray) :
    List Char → Nat → Nat → List Ty → R Ty
  | [], _, _, rev => .ok (.tuple rev.reverse)
  | c :: cs, i, start, rev => do
    if c == ',' || c == ')' then
      let acc ← if i == start then pure rev else do
        let loc := if c == ',' then "97:36" else "55:41"
        let sub ← checkedSlice s bs (some ("ethabi/src/param_type/reader.rs:" ++ loc)) start i
        pure ((← read sub) :: rev)
      if c == ')' then
        if cs.isEmpty then return .tuple acc.reverse else badName s
      else flatTuple read s bs cs (i+1) (i+1) acc
    else flatTuple read s bs cs (i+1) start rev

private def readType : Nat → String → R Ty
  | 0, name => badName name
  | k+1, name => do
    match name.toList.reverse with
    | ']' :: rev =>
      let dim := (rev.takeWhile (· != '[')).reverse
      let elem := rev.dropWhile (· != '[')
      if dim.isEmpty then
        match elem with
        | '[' :: rest => return .array (← readType k (← typeSlice name "130:53" 0 rest.length))
        | _ => missingBracket name true
      else
        let size ← readSize dim
        match elem with
        | '[' :: rest => return .fixedArray (← readType k (← typeSlice name "135:53" 0 rest.length)) size
        | _ => missingBracket name false
    | ')' :: rev =>
      match rev.reverse with
      | '(' :: body =>
        if !body.contains '(' then
          return ← flatTuple (readType k) name name.toUTF8 (body ++ [')']) 1 1 []
        let fields ← fieldsOf name body
        let groups ← fields.mapM (fieldTypes (readType k) name)
        return .tuple groups.flatten
      | _ => badName name
    | _ => baseType name

def parseTy (s : String) : R Ty := readType (s.length+1) s

mutual
  def tyName : Ty → String
    | .address => "address"
    | .bool => "bool"
    | .string => "string"
    | .bytes => "bytes"
    | .uint n => "uint" ++ toString n
    | .sint n => "int" ++ toString n
    | .fixedBytes n => "bytes" ++ toString n
    | .array el => tyName el ++ "[]"
    | .fixedArray el n => tyName el ++ "[" ++ toString n ++ "]"
    | .tuple els => "(" ++ String.intercalate "," (typeNames els) ++ ")"

  private def typeNames : List Ty → List String
    | [] => []
    | t :: ts => tyName t :: typeNames ts
end

end Eth.TypeRead

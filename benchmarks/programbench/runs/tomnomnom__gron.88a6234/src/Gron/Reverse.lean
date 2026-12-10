import Gron.Types
import Gron.Ident
import Gron.Parse
import Std.Data.HashMap.Basic
namespace Gron.Reverse

open Gron.Types

-- Like ScanLines: an LF terminates a line; it doesn't start a phantom
-- empty line at EOF. The distinction matters in the JSON-lines format.
private def lines (s : String) : List String :=
  if s.isEmpty then [] else
    let xs := s.splitOn "\n"
    let xs := if s.endsWith "\n" then xs.dropLast else xs
    xs.map fun x => if x.endsWith "\r" then (x.dropEnd 1).toString else x

private def readRun (p : Char → Bool) (cs : List Char) : String × List Char :=
  let rec go (rev : List Char) : List Char → String × List Char
    | [] => (String.ofList rev.reverse, [])
    | c :: rest => if p c then go (c :: rev) rest else (String.ofList rev.reverse, c :: rest)
  go [] cs

private abbrev idStart := Gron.Ident.identStart
private abbrev idChar := Gron.Ident.identRest

-- Keep the source spelling of a string token, including its delimiters.
-- Decoding is separate: an ill-escaped but terminated string IS a token.
private def quoted (rest : List Char) : Option (String × List Char) :=
  let rec go (rev : List Char) : List Char → Option (String × List Char)
    | [] => none
    | '"' :: cs => some (String.ofList (('"' :: rev).reverse), cs)
    | '\\' :: c :: cs => go (c :: '\\' :: rev) cs
    | c :: cs => go (c :: rev) cs
  go ['"'] rest

private inductive RawKey where
  | name (s : String)
  | quotedName (s : String)
  | digits (s : String)

private inductive LexEnd where
  | ignore
  | badPath
  | missing
  | complete

private structure LexLine where
  stop : LexEnd
  parts : List String := []     -- token spellings, last first
  keys : List RawKey := []      -- path components, last first
  rhs : Option String := none   -- a lexed value need not have a semicolon

private def rhsEnd (keys : List RawKey) (parts : List String) (tok : String)
    (rest : List Char) : LexLine :=
  match rest.dropWhile (· == ' ') with
  | ';' :: _ => ⟨.complete, ";" :: tok :: parts, keys, some tok⟩
  | _ => ⟨.missing, tok :: parts, keys, some tok⟩

private def keyword (keys : List RawKey) (parts : List String) (word : String)
    (cs : List Char) : LexLine :=
  let rec go (rev : List Char) : List Char → List Char → LexLine
    | [], rest => rhsEnd keys parts word rest
    | h :: t, c :: tail =>
      if h == c then go (c :: rev) t tail
      else rhsEnd keys parts (String.ofList rev.reverse) (c :: tail)
    | _ :: _, [] => rhsEnd keys parts (String.ofList rev.reverse) []
  go [] word.toList cs

private def lexRhs (keys : List RawKey) (parts : List String) (cs : List Char) : LexLine :=
  let cs := cs.dropWhile (· == ' ')
  match cs with
  | [] => rhsEnd keys parts "" []
  | ';' :: rest => rhsEnd keys parts "" (';' :: rest)
  | '"' :: tail =>
    match quoted tail with
    | some (tok, rest) => rhsEnd keys parts tok rest
    | none => ⟨.missing, String.ofList cs :: parts, keys, none⟩
  | '[' :: ']' :: rest => rhsEnd keys parts "[]" rest
  | '{' :: '}' :: rest => rhsEnd keys parts "{}" rest
  | '[' :: _ => ⟨.missing, "[" :: parts, keys, none⟩
  | '{' :: _ => ⟨.missing, "{" :: parts, keys, none⟩
  | 'n' :: _ => keyword keys parts "null" cs
  | 'f' :: _ => keyword keys parts "false" cs
  | 't' :: _ => keyword keys parts "true" cs
  | _ =>
    let (tok, rest) := readRun (· != ';') cs
    rhsEnd keys parts tok rest

-- Each successful iteration consumes at least one '.' or '['. The length
-- bound allows chunked, tail-recursive consumption, also on very long paths.
private def lexTail : Nat → List Char → List String → List RawKey → Bool → LexLine
  | 0, _, parts, keys, _ => ⟨.badPath, parts, keys, none⟩
  | fuel + 1, cs, parts, keys, bare =>
    match cs with
    | '.' :: c :: rest =>
      if idStart c then
        let (name, tail) := readRun idChar (c :: rest)
        lexTail fuel tail (name :: "." :: parts) (.name name :: keys) false
      else ⟨.badPath, "." :: parts, keys, none⟩
    | '.' :: [] => ⟨.badPath, "." :: parts, keys, none⟩
    | '[' :: tail =>
      let parts := "[" :: parts
      match tail with
      | '"' :: rest =>
        match quoted rest with
        | some (tok, ']' :: afterKey) =>
          lexTail fuel afterKey ("]" :: tok :: parts) (.quotedName tok :: keys) false
        | some (tok, _) => ⟨.badPath, tok :: parts, keys, none⟩
        | none => ⟨.badPath, String.ofList tail :: parts, keys, none⟩
      | c :: _ =>
        if c.isDigit then
          let (ds, rest) := readRun Char.isDigit tail
          match rest with
          | ']' :: afterKey => lexTail fuel afterKey ("]" :: ds :: parts) (.digits ds :: keys) false
          | _ => ⟨.badPath, ds :: parts, keys, none⟩
        else ⟨.badPath, parts, keys, none⟩
      | [] => ⟨.badPath, parts, keys, none⟩
    | '-' :: _ =>
      let (tok, rest) := readRun (· != ';') cs
      let parts := tok :: parts
      ⟨.missing, if rest.isEmpty then parts else ";" :: parts, keys, none⟩
    | '=' :: rest => lexRhs keys (" = " :: parts) rest
    | [] => ⟨if bare then .ignore else .missing, parts, keys, none⟩
    | ' ' :: tail =>
      match tail.dropWhile (· == ' ') with
      | '=' :: rest => lexRhs keys (" = " :: parts) rest
      | _ => ⟨if bare then .ignore else .missing, parts, keys, none⟩
    | c :: _ =>
      if idStart c then
        let (name, tail) := readRun idChar cs
        lexTail fuel tail (name :: parts) (.name name :: keys) false
      else ⟨.badPath, parts, keys, none⟩

private def lexLine (s : String) : LexLine :=
  let cs := s.toList
  match cs with
  | [] => { stop := .ignore }
  | c :: _ =>
    if c == ' ' || c == '=' then
      match cs.dropWhile (· == ' ') with
      | '=' :: tail => lexRhs [] [" = "] tail
      | _ => {stop := .ignore}
    else if idStart c then
      let (root, rest) := readRun idChar cs
      lexTail (rest.length + 1) rest [root] (if root == "json" then [] else [.name root]) true
    else if c == '.' || c == '[' then lexTail (cs.length + 1) cs [] [] false
    else { stop := .badPath }

private def asIndex (s : String) : Except String Nat :=
  if s == "-0" then .ok 0 else
    match s.toList with
    | [] => bad
    | cs => readDigits 0 cs
where
  bad : Except String Nat := .error ("invalid integer key `" ++ s ++ "`")
  -- Reject overflow without constructing an unbounded bignum; leading
  -- zeroes alone don't cause overflow.
  readDigits (acc : Nat) : List Char → Except String Nat
    | [] => .ok acc
    | c :: rest =>
      if !c.isDigit then bad else
        let n := acc * 10 + (c.toNat - '0'.toNat)
        if n > 9223372036854775807 then bad else readDigits n rest

private def cookKey (parseStrict : String → Except String J) : RawKey → Except String Key
  | .name s => .ok (.field s)
  | .digits ds => Key.index <$> asIndex ds
  | .quotedName tok =>
    match parseStrict tok with
    | .ok (.str s) => .ok (.field s)
    | _ => .error ("invalid quoted key `" ++ tok ++ "`")

private def textValue (parseStrict : String → Except String J) (tok : String) : Except String J :=
  match tok with
  | "true" => .ok (.bool true)
  | "false" => .ok (.bool false)
  | "null" => .ok .null
  | "{}" => .ok (.obj [])
  | "[]" => .ok (.arr [])
  | _ =>
    if tok.startsWith "\"" then
      match parseStrict tok with
      | .ok (.str s) => .ok (.str s)
      | _ => bad
    else
      match Gron.Parse.parseFirst tok with
      | .ok v => .ok v
      | .error _ => bad
where
  bad := Except.error ("invalid value `" ++ tok ++ "`")

private abbrev Fragment := Path × J

private def failedFor (stmt reason : String) : String :=
  "ungron failed for `" ++ stmt ++ "`: " ++ reason

private def fromText (parseStrict : String → Except String J) (s : String) :
    Except String (Option Fragment) :=
  let l := lexLine s
  let failWith := fun why => Except.error (failedFor (String.join l.parts.reverse) why)
  match l.stop with
  | .ignore => .ok none
  | .badPath => failWith "invalid statement"
  | .missing => failWith "statement has no value"
  | .complete => do
    let some tok := l.rhs | failWith "statement has no value"
    -- Ungron validates index construction first, then the value at the
    -- tip, then decodes quoted field names while wrapping from tip to root.
    for key in l.keys.reverse do
      if let .digits ds := key then
        if let .error e := asIndex ds then return ← failWith e
    match textValue parseStrict tok with
    | .error e => failWith e
    | .ok v => match l.keys.mapM (cookKey parseStrict) with
      | .error e => failWith e
      | .ok path => return some (path.reverse, v)

private def valueOnly (parseStrict : String → Except String J) (l : LexLine) : Option String := do
  let tok ← l.rhs
  if tok == "[]" || tok == "{}" then none
  else if tok.startsWith "\"" then
    match parseStrict tok with
    | .ok (.str str) => some str
    | _ => none
  else some tok


private def isLayoutKey : J → Bool
  | .str _ | .num _ => true
  | _ => false

private def isLayoutValue : J → Bool
  | .arr xs => xs.isEmpty
  | .obj xs => xs.isEmpty
  | _ => true

private def layoutKey : J → Except String Key
  | .str s => .ok (.field s)
  | .num n => Key.index <$> asIndex n
  | _ => .error "invalid JSON layout"

private def showRow (pretty : Bool → J → String) (ks : List J) (v : J) : String :=
  let subs := ks.map fun k => "[" ++ pretty false k ++ "]"
  "json" ++ String.join subs ++ " = " ++ pretty false v ++ ";"

private def fromJson (parseStrict : String → Except String J) (pretty : Bool → J → String)
    (s : String) : Except String (Option Fragment) := do
  if s.isEmpty then throw "unexpected end of JSON input"
  let row ← parseStrict s
  let typeError := fun t => Except.error ("json: cannot unmarshal " ++ t ++
    " into Go value of type []interface {}")
  match row with
  | .arr [.arr ks, v] =>
    if !ks.all isLayoutKey || !isLayoutValue v then throw "invalid JSON layout"
    match ks.mapM layoutKey with
    | .error msg => throw (failedFor (showRow pretty ks v) msg)
    | .ok path => return some (path, v)
  | .arr _ | .null => throw "invalid JSON layout"
  | .str _ => typeError "string"
  | .num _ => typeError "number"
  | .bool _ => typeError "bool"
  | .obj _ => typeError "object"

-- Merge fragments at their paths rather than building a padded array for
-- every input line. Children in this table are allocated after their parent.
private inductive Cell where
  | scalar (val : J)
  | object (children : Std.HashMap String Nat)
  | array (length : Nat) (children : Std.HashMap Nat Nat)

private abbrev Cells := Array Cell

private def emptyCell : Cell := .scalar .null

private def arrClash : String := "failed to merge statements: cannot merge array with non-array"
private def objClash : String := "failed to merge statements: cannot merge object with non-object"

private def enterField (cs : Cells) (parent : Nat) (k : String) : Except String (Nat × Cells) := do
  let kids : Std.HashMap String Nat ← match cs[parent]?.getD emptyCell with
    | .object m => .ok m
    | .array .. => .error arrClash
    | .scalar _ => .ok {}
  if let some child := kids[k]? then return (child, cs)
  let child := cs.size
  -- Release the old reference to the map before growing it.
  let cs := cs.setIfInBounds parent emptyCell
  let cs := cs.setIfInBounds parent (.object (kids.insert k child))
  return (child, cs.push emptyCell)

private def enterIndex (cs : Cells) (parent k : Nat) : Except String (Nat × Cells) := do
  let (len, kids) : Nat × Std.HashMap Nat Nat ← match cs[parent]?.getD emptyCell with
    | .array len m => .ok (len, m)
    | .object _ => .error objClash
    | .scalar _ => .ok (0, {})
  if let some child := kids[k]? then return (child, cs)
  let child := cs.size
  let cs := cs.setIfInBounds parent emptyCell
  let cs := cs.setIfInBounds parent (.array (max len (k + 1)) (kids.insert k child))
  return (child, cs.push emptyCell)

private def putLeaf (cs : Cells) (i : Nat) (v : J) : Except String Cells :=
  match cs[i]?.getD emptyCell, v with
  | .object _, .obj _ | .array .., .arr _ => .ok cs
  | .object _, _ => .error objClash
  | .array .., _ => .error arrClash
  | .scalar _, _ =>
    let newCell := match v with
      | .arr _ => Cell.array 0 {}
      | .obj _ => Cell.object {}
      | _ => Cell.scalar v
    .ok (cs.setIfInBounds i newCell)

private def mergeAt : Path → Nat → Cells → J → Except String Cells
  | [], i, cs, v => putLeaf cs i v
  | .field k :: ks, i, cs, v => do
    let (child, cs) ← enterField cs i k
    mergeAt ks child cs v
  | .index k :: ks, i, cs, v => do
    let (child, cs) ← enterIndex cs i k
    -- A null entry in an incoming array is indistinguishable from a
    -- padding hole. It can extend the length but doesn't replace a value.
    match ks, v with
    | [], .null => return cs
    | _, _ => mergeAt ks child cs v

private def emitCell (built : Array J) : Cell → J
  | .scalar v => v
  | .object m =>
    let pairs := m.toList.mergeSort (fun a b => decide (a.1 ≤ b.1))
    .obj (pairs.map fun (k, i) => (k, built[i]?.getD .null))
  | .array len m =>
    let items := m.fold (fun a k i => a.setIfInBounds k (built[i]?.getD .null))
      (Array.replicate len J.null)
    .arr items.toList

private def assemble (cs : Cells) : J :=
  let rec go : Nat → Array J → J
    | 0, built => built[0]?.getD .null
    | i + 1, built =>
      let val := emitCell built (cs[i]?.getD emptyCell)
      go i (built.setIfInBounds i val)
  go cs.size (Array.replicate cs.size J.null)

-- Expand a compound value as well as its container marker. Ordinarily the
-- text lexer yields only empty containers, but the generic scalar token can
-- contain arbitrary JSON (for example if introduced by a horizontal tab).
private def mergeValue (cs : Cells) (path : Path) (v : J) : Except String Cells := do
  let cs ← mergeAt path 0 cs v
  match v with
  | .arr xs =>
    let (_, cs) ← xs.attach.foldlM (fun ((i, cells) : Nat × Cells) x => do
      let next ← mergeValue cells (path ++ [.index i]) x.val
      pure (i+1, next)) (0, cs)
    return cs
  | .obj xs =>
    xs.attach.foldlM (fun cells x => mergeValue cells (path ++ [.field x.val.1]) x.val.2) cs
  | _ => return cs
termination_by sizeOf v
decreasing_by
  · have h := List.sizeOf_lt_of_mem x.property
    simp at *
    omega
  · obtain ⟨⟨_, _⟩, h⟩ := x
    have h' := List.sizeOf_lt_of_mem h
    simp at *
    omega

private def rebuild (decode : String → Except String (Option Fragment)) (xs : List String) :
    Except String J := do
  let all ← xs.mapM decode
  let fs := all.filterMap id
  if fs.isEmpty then throw "no statements were parsed"
  let cs ← fs.foldlM (fun cells (path, v) => mergeValue cells path v) #[emptyCell]
  return assemble cs

private def valuesOf (parseStrict : String → Except String J) (out : String) : List String → Result
  | [] => {out}
  | s :: xs =>
    if s.utf8ByteSize >= 65536 then {out} else
    let l := lexLine s
    if l.parts == ["json"] && (match l.stop with | .ignore => true | _ => false) then
      {out, err := "failed to parse '" ++ s ++ "' as gron statement\n", code := 2}
    else if l.parts.isEmpty && (match l.stop with | .ignore => true | _ => false) then
      {out, err := "failed to parse '" ++ s ++ "' as gron statement\n", code := 5}
    else
      match valueOnly parseStrict l with
      | none => valuesOf parseStrict out xs
      | some v => valuesOf parseStrict ((out ++ v).push '\n') xs

def run (o : Opts) (parseStrict : String → Except String J) (pretty : Bool → J → String)
    (input : String) : Result :=
  let xs := lines input
  if !o.ungron && o.values then
    valuesOf parseStrict "" xs
  else if xs.any (fun x => x.utf8ByteSize >= 1048576) then
    {err := "failed to read input statements\n", code := 2}
  else
    let decode := if o.json then fromJson parseStrict pretty else fromText parseStrict
    match rebuild decode xs with
    | .ok j => { out := pretty o.color j ++ "\n" }
    | .error msg => { err := msg ++ "\n", code := 5 }

end Gron.Reverse

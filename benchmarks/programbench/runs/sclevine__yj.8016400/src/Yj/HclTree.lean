import Yj.Types
namespace Yj.HclTree

open Yj.Types

-- A body contains ordered items. Keeping all labels on an item until decoding
-- distinguishes repeated unlabeled blocks from several blocks with shared labels.
inductive Term where
  | atom (v : Val)
  | list (ts : List Term)
  | body (fields : List (List String × Term))
  deriving Inhabited

abbrev Fields := List (List String × Term)

def Term.isBody : Term → Bool | .body _ => true | _ => false
def Term.isAtom : Term → Bool | .atom _ => true | _ => false

-- A label group and a sequence of unlabeled objects have different merge
-- rules even when they eventually print as the same JSON array of objects.
inductive Slot where
  | value (v : Val)
  | labels (fields : List (String × Slot))

abbrev Slots := List (String × Slot)

def updateSlot (k : String) (f : Option Slot → Except String Slot) :
    Slots → Except String Slots
  | [] => return [(k, ← f none)]
  | (key,v)::xs => do
    if key == k then return (key, ← f (some v))::xs
    return (key,v)::(← updateSlot k f xs)

-- The conflict messages use Go's literal representation (including the
-- slice type); the missing closing quote in these messages is intentional.
def literal : Nat → Val → String
  | 0, _ => "..."
  | _+1, .absent | _+1, .null => "<nil>"
  | _+1, .bool b => if b then "true" else "false"
  | _+1, .int s => s
  | _+1, .binary bs => binaryQuote bs
  | _+1, .float s => renderFloat s 'j'
  | _+1, .str s | _+1, .time s => jsonQuote s
  | f+1, .arr xs =>
    "[]interface {}{" ++ String.intercalate ", " (xs.map (literal f)) ++ "}"
  | f+1, .obj xs =>
    "order.MapSlice{" ++ String.intercalate ", " (xs.map fun (k,x) =>
      "order.MapItem{Key:" ++ jsonQuote k ++ ", Value:" ++ literal f x ++ "}") ++ "}"

def appendSlot (vs : List Val) : Option Slot → Except String Slot
  | none => .ok (.value (.arr vs))
  | some (.value (.arr old)) => .ok (.value (.arr (old ++ vs)))
  | some (.value old) => .error ("cannot append '" ++ literal 4096 (vs.headD .null) ++ "' to '" ++ literal 4096 old)
  | some (.labels _) => .error "empty key at line 0"

def setSlot (v : Val) : Option Slot → Except String Slot
  | some (.value (.arr xs)) =>
    .error ("cannot set '" ++ literal 4096 v ++ "' over '" ++ literal 4096 (.arr xs))
  | some (.labels _) => .error "empty key at line 0"
  | _ => .ok (.value v)

def addPath (v : Val) : List String → Slots → Except String Slots
  | [], fields => .ok fields
  | [k], fields =>
    match v with
    | .arr [] => .ok fields
    | .arr vs => updateSlot k (appendSlot vs) fields
    | .obj _ => updateSlot k (appendSlot [v]) fields
    | _ => updateSlot k (setSlot v) fields
  | k::k'::ks, fields =>
    updateSlot k (fun
      | some (.value _) => .error "empty key at line 0"
      | some (.labels xs) => return .labels (← addPath v (k'::ks) xs)
      | none => return .labels (← addPath v (k'::ks) [])) fields

def slotVal : Nat → Slot → Val
  | 0, _ => .null
  | _+1, .value v => v
  | f+1, .labels xs => .arr [.obj (xs.map fun (k,s) => (k,slotVal f s))]

def decode : Nat → Term → Except String Val
  | 0, _ => .error "nesting too deep"
  | _+1, .atom .null | _+1, .atom .absent => .ok (.str "")
  | _+1, .atom v => .ok v
  | f+1, .list ts => return .arr (← ts.mapM (decode f))
  | f+1, .body items => do
    let fields ← items.foldlM (fun acc (ks,t) => do addPath (← decode f t) ks acc) []
    return .obj (fields.map fun (k,s) => (k, slotVal (f+1) s))

def wireAtom (opts : Opts) : Val → Val
  | .absent => .null
  | .time s => .str s
  | .float s =>
    if special s then
      if !opts.n then .str s
      else if s == "NaN" then .null else .float (renderFloat s 'j')
    else .float s
  | v => v

def jsonObj : Val → Bool | .obj _ => true | _ => false

def rootDescription (opts : Opts) (v : Val) : String :=
  match wireAtom opts v with
  | .absent | .null => "NULL null"
  | .bool b => "BOOL " ++ (if b then "true" else "false")
  | .int s => "NUMBER " ++ s
  | .float s =>
    let txt := renderFloat s 'j'
    (if txt.contains '.' || txt.contains 'e' then "FLOAT " else "NUMBER ") ++ txt
  | .str s | .time s => "STRING " ++ jsonQuote s opts.e
  | .binary bs => "STRING " ++ binaryQuote bs opts.e
  | .arr _ => "LBRACK ["
  | .obj _ => "LBRACE {"

-- The HCL-JSON list reader ignores '[' within a list and ends the list on
-- the first ']'. A trailing chain of arrays thus contributes its elements,
-- but a sibling after an inner ']' is scanned as the start of a field.
def jsonListElems (opts : Opts) : Nat → List Val → Except String (List Val)
  | 0, _ => .error "nesting too deep"
  | f+1, xs => do
    let isFlat : Val → Bool := fun | .arr _ => false | _ => true
    let front := xs.takeWhile isFlat
    match xs.dropWhile isFlat with
    | .arr inner :: tail =>
      let more ← jsonListElems opts f inner
      if let v::rest := tail then
        let kind := String.ofList ((rootDescription opts v).toList.takeWhile (· != ' '))
        if kind == "STRING" then throw ("expected: COLON got: " ++ (if rest.isEmpty then "RBRACK" else "COMMA"))
        throw ("expected: STRING got: " ++ kind)
      return front ++ more
    | _ => return front

structure Lowered where
  node : Term
  -- Item(s) emitted when this value is encountered under an object key;
  -- paths here are relative to that outer key.
  items : Fields

def leaf (t : Term) : Lowered := ⟨t,[([],t)]⟩

-- Convert JSON grouping into HCL items before either printing or decoding.
-- An array of records emits repeated items; an object of objects contributes
-- block labels. In particular a one-element array isn't just a plain object.
def lowerJson (opts : Opts) : Nat → Val → Except String Lowered
  | 0, _ => .error "nesting too deep"
  | f+1, .obj pairs => do
    let parts ← pairs.mapM fun (k,x) => do
      let p ← lowerJson opts f x
      pure (p.items.map fun (ks,t) => (k::ks,t))
    let fields := parts.flatten
    let b := Term.body fields
    if !pairs.isEmpty && pairs.all (fun p => jsonObj p.2) then
      return ⟨b, fields⟩
    else return leaf b
  | f+1, .arr xs => do
    let elems ← jsonListElems opts (f+1) xs
    let xs := (elems.map (wireAtom opts)).filter (fun | .bool _ => false | _ => true)
    let ps ← xs.mapM (fun
      | .null => Except.error "unexpected token while parsing list: NULL"
      | x => lowerJson opts f x)
    let t := Term.list (ps.map Lowered.node)
    if !xs.isEmpty && xs.all jsonObj then
      return ⟨t,(ps.map Lowered.items).flatten⟩
    else return leaf t
  | _+1, x => .ok (leaf (.atom (wireAtom opts x)))

def atomText (opts : Opts) : Val → String
  | .absent | .null => ""
  | .bool b => if b then "true" else "false"
  | .binary bs => binaryQuote bs opts.e
  | .int s => s
  | .float s => renderFloat s 'j'
  | .str s | .time s => jsonQuote s opts.e
  | _ => ""

def printFields (opts : Opts) (depth : Nat) (go : Term → String) (fields : Fields) : String :=
  String.intercalate "\n\n" (fields.map fun (keys,t) =>
    spaces (2*depth) ++ String.intercalate " " (keys.map (fun k => jsonKey k opts.e)) ++
      (if keys.length > 1 && t.isBody then " " else " = ") ++ go t)

def printTerm (opts : Opts) (depth : Nat) : Nat → Term → String
  | 0, _ => ""
  | _+1, .atom v => atomText opts v
  | f+1, .list ts =>
    let values := ts.map (printTerm opts (depth+1) f)
    if ts.all Term.isAtom then "[" ++ String.intercalate ", " values ++ "]"
    else "[\n" ++ String.join (values.map (spaces (2*(depth+1)) ++ · ++ ",\n")) ++ spaces (2*depth) ++ "]"
  | f+1, .body fields =>
    if fields.isEmpty then "{}" else
      "{\n" ++ printFields opts (depth+1) (printTerm opts (depth+1) f) fields ++ "\n" ++ spaces (2*depth) ++ "}"

def writeObject (opts : Opts) (v : Val) : Except String String := do
  let .obj _ := v | throw ("Expected object, got unknown token: 1:1 " ++ rootDescription opts v)
  let root ← lowerJson opts (depthOf v+1) v
  let .body fields := root.node | throw "expected object"
  return printFields opts 0 (printTerm opts 0 (depthOf v+1)) fields

end Yj.HclTree

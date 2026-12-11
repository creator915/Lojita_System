import Eth.Types
import Eth.Json
namespace Eth.Contract

open Eth.Types (R Ty Param Item)
open Eth.Json (Value Cursor Pos)

abbrev TypeReader := String → R Ty

def missing (k : String) := "missing field `" ++ k ++ "`"
def duplicate (k : String) := "duplicate field `" ++ k ++ "`"

def requireField {α : Type} (k : String) : Option α → R α
  | none => .error (missing k)
  | some a => .ok a

def fresh (k : String) (seen : Bool) : R Unit :=
  if seen then .error (duplicate k) else .ok ()

def stringValue : Value → R String
  | .str s => .ok s
  | v => .error (Eth.Json.invalid v "a string")

def boolValue : Value → R Bool
  | .bool b => .ok b
  | v => .error (Eth.Json.invalid v "a boolean")

def listOf {α : Type} (f : Value → R α) : Value → R (List α)
  | .seq vs => vs.mapM f
  | v => .error (Eth.Json.invalid v "a sequence")

def unknownVariant (s : String) (options : List String) :=
  let opts := options.map (fun k => "`" ++ k ++ "`")
  "unknown variant `" ++ s ++ "`, expected one of " ++ String.intercalate ", " opts

def opNames := ["constructor", "function", "event", "error", "fallback", "receive"]
def mutabilities := ["pure", "view", "nonpayable", "payable"]

def parseIntError (kind : String) :=
  "ParseInt(ParseIntError { kind: " ++ kind ++ " })"

-- JSON errors expose the type parser's reason, not a second CLI error chain.
def typeReason (msg : String) : String :=
  if msg.contains "invalid digit" || msg.contains "InvalidDigit" then parseIntError "InvalidDigit"
  else if msg.contains "too large" || msg.contains "PosOverflow" then parseIntError "PosOverflow"
  else if msg.contains "empty string" || msg.contains "kind: Empty" then parseIntError "Empty"
  else if msg.startsWith "Invalid name: " then
    "InvalidName(" ++ Eth.Json.quoted (String.ofList (msg.toList.drop 14)) ++ ")"
  else if msg == "Invalid data" then "InvalidData"
  else msg

-- In a JSON type descriptor, "tuple" stands for a shape to be supplied separately.
-- Preserve every surrounding dimension while filling that shape.
def tupleNotation (s : String) : Option Ty := do
  let hd :: suffix := s.splitOn "[" | none
  if hd != "tuple" then none else
    suffix.foldlM (fun t ds => do
      let ']' :: rev := ds.toList.reverse | none
      if rev.isEmpty then return Ty.array t
      let n ← (String.ofList rev.reverse).toNat?
      if n <= 18446744073709551615 then return Ty.fixedArray t n else none) (Ty.tuple [])

def declarationType (parseTy : TypeReader) (v : Value) : R Ty := do
  let .str s := v | throw (Eth.Json.invalid v "a correct name of abi-encodable parameter type")
  match tupleNotation s with
  | some t => return t
  | none =>
    match parseTy s with
    | .ok t => return t
    | .error m => .error (typeReason m)

def withComponents (parts : Option (List Param)) : Ty → R Ty
  | .array t => return .array (← withComponents parts t)
  | .fixedArray t n => return .fixedArray (← withComponents parts t) n
  | .tuple _ => return .tuple ((← requireField "components" parts).map Param.ty)
  | t => return t

inductive ParamRole where
  | regular
  | eventInput
  | component
  deriving DecidableEq

structure Fields where
  name : Option String := none
  ty : Option Ty := none
  parts : Option (List Param) := none
  indexed : Option Bool := none
  internalSeen : Bool := false

def paramField (parseTy : TypeReader) (child : Value → R Param) (role : ParamRole)
    (a : Fields) (kv : String × Value) : R Fields := do
  let (k,v) := kv
  match k with
  | "name" =>
    fresh k a.name.isSome
    return {a with name := some (← stringValue v)}
  | "type" =>
    fresh "kind" a.ty.isSome
    return {a with ty := some (← declarationType parseTy v)}
  | "components" =>
    fresh k a.parts.isSome
    return {a with parts := some (← listOf child v)}
  | "indexed" =>
    if role != .eventInput then return a
    fresh k a.indexed.isSome
    return {a with indexed := some (← boolValue v)}
  | "internalType" =>
    if role == .eventInput then return a
    fresh k a.internalSeen
    let _ ← stringValue v
    return {a with internalSeen := true}
  | _ => return a

def param (parseTy : TypeReader) : Nat → ParamRole → Value → R Param
  | 0, _, _ => .error "recursion limit exceeded"
  | n+1, role, v => do
    let .obj fs := v | .error (Eth.Json.invalid v (if role == .component then "a valid tuple parameter spec" else "a valid event parameter spec"))
    let a ← fs.foldlM (paramField parseTy (param parseTy n .component) role) {}
    let name ← if role == .component then .ok (a.name.getD "") else requireField "name" a.name
    let t ← requireField "kind" a.ty
    return ⟨name, ← withComponents a.parts t, a.indexed.getD false⟩

def sanitizeName (s : String) : String :=
  String.ofList (s.toList.takeWhile (· != '('))

def checkMutability (v : Value) : R Unit := do
  let s ← match v with
    | .str name => pure name
    | .obj [(name,.null)] => pure name
    | .obj [(name,x)] =>
      if !mutabilities.contains name then throw (unknownVariant name mutabilities)
      throw (Eth.Json.invalid x "unit")
    | _ => throw (Eth.Json.invalid v "string or map")
  if !mutabilities.contains s then throw (unknownVariant s mutabilities)

structure OpFields where
  name : Option String := none
  inputs : Option (List Param) := none
  outputs : Option (List Param) := none
  anonymous : Option Bool := none
  constantSeen : Bool := false
  mutSeen : Bool := false

def named (kind : String) := kind == "function" || kind == "event" || kind == "error"

def opField (parseTy : TypeReader) (kind : String) (a : OpFields)
    (kv : String × Value) : R OpFields := do
  let (k,v) := kv
  match k with
  | "name" =>
    if !(named kind) then return a
    fresh k a.name.isSome
    return {a with name := some (sanitizeName (← stringValue v))}
  | "inputs" =>
    if !named kind && kind != "constructor" then return a
    fresh k a.inputs.isSome
    let role : ParamRole := if kind == "event" then .eventInput else .regular
    return {a with inputs := some (← listOf (param parseTy 128 role) v)}
  | "outputs" =>
    if kind != "function" then return a
    fresh k a.outputs.isSome
    return {a with outputs := some (← listOf (param parseTy 128 .regular) v)}
  | "anonymous" =>
    if kind != "event" then return a
    fresh k a.anonymous.isSome
    return {a with anonymous := some (← boolValue v)}
  | "constant" =>
    if kind != "function" then return a
    fresh k a.constantSeen
    match v with
    | .null => pure ()
    | _ => let _ ← boolValue v; pure ()
    return {a with constantSeen := true}
  | "stateMutability" =>
    if kind != "function" then return a
    fresh k a.mutSeen
    checkMutability v
    return {a with mutSeen := true}
  | _ => return a

def item (parseTy : TypeReader) (kind : String) (fields : List (String × Value)) : R Item := do
  let a ← fields.foldlM (opField parseTy kind) {}
  let name ← if named kind then requireField "name" a.name else pure ""
  let inputs ← if named kind || kind == "constructor" then requireField "inputs" a.inputs else pure []
  let outputs ← if kind == "function" then requireField "outputs" a.outputs else pure []
  let anonymous ← if kind == "event" then requireField "anonymous" a.anonymous else pure false
  return ⟨kind,name,inputs,outputs,anonymous⟩

-- The envelope is internally tagged. Tag errors belong to the tag's location;
-- the payload is decoded only after buffering all of the other fields in order.
def readTag : Eth.Json.Read String := fun s => do
  let u := Eth.Json.skip s
  match Eth.Json.uncons u with
  | some ('"', t) =>
    let (k,e) ← Eth.Json.readString t
    if opNames.contains k then return (k,e)
    else Eth.Json.failAt e.pos (unknownVariant k opNames)
  | _ => Eth.Json.reject u "variant identifier"

structure Envelope where
  kind : Option String := none
  fieldsRev : List (String × Value) := []

def member (a : Envelope) (k : String) : Eth.Json.Read Envelope := fun s => do
  if k == "type" then
    if a.kind.isSome then Eth.Json.failAt s.pos (duplicate "type") else
      let (v,t) ← readTag s
      return ({a with kind := some v}, t)
  else
    let (v,t) ← Eth.Json.value 125 s
    return ({a with fieldsRev := (k,v) :: a.fieldsRev}, t)

def payloadPos (s : Cursor) : Pos :=
  let u := Eth.Json.skip s
  match Eth.Json.uncons u with
  | some (',', t) => Eth.Json.lookPos (Eth.Json.skip t)
  | _ => Eth.Json.lookPos u

def payload {α : Type} (v : R α) (s : Cursor) : R (α × Cursor) :=
  match v with
  | .ok x => .ok (x,s)
  | .error msg => if msg.startsWith "PANIC:" then .error msg else Eth.Json.failAt (payloadPos s) msg

def slotNames (kind : String) : List String :=
  match kind with
  | "constructor" => ["inputs"]
  | "function" => ["name","inputs","outputs","constant","stateMutability"]
  | "event" => ["name","inputs","anonymous"]
  | "error" => ["name","inputs"]
  | _ => []

def sequenceItem (parseTy : TypeReader) (kind : String) (vs : List Value) : R Item := do
  let names := slotNames kind
  let pairs := names.zip vs
  let _ ← pairs.foldlM (opField parseTy kind) {}
  let minSize := if kind == "function" then 4 else names.length
  let n := vs.length
  let elements := toString names.length ++ (if names.length == 1 then " element" else " elements")
  if n < minSize then
    throw ("invalid length " ++ toString n ++ ", expected struct " ++ kind.capitalize ++ " with " ++ elements)
  if n > names.length then
    throw ("invalid length " ++ toString n ++ ", expected " ++ elements ++ " in sequence")
  item parseTy kind pairs

def seqMember (a : Option String × List Value) : Eth.Json.Read (Option String × List Value) := fun s => do
  if a.1.isNone then
    let (k,e) ← readTag s
    return ((some k, []),e)
  else
    let (v,e) ← Eth.Json.value 125 s
    return ((a.1,v :: a.2),e)

def readOp (parseTy : TypeReader) : Eth.Json.Read Item := fun s => do
  match Eth.Json.uncons s with
  | some ('{', t) =>
    let (a,e) ← Eth.Json.objectFold member {} t
    let some k := a.kind | Eth.Json.failAt e.pos (missing "type")
    payload (item parseTy k a.fieldsRev.reverse) e
  | some ('[', t) =>
    let ((tag,rev),e) ← Eth.Json.arrayFold seqMember (none,[]) t
    let some k := tag | Eth.Json.failAt e.pos (missing "type")
    payload (sequenceItem parseTy k rev.reverse) e
  | _ => Eth.Json.reject s "internally tagged enum Operation"

def document (parseTy : TypeReader) (bs : Eth.Types.Bytes) : R (List Item) := do
  let s := Eth.Json.skip (Eth.Json.startBytes bs)
  let some ('[', t) := Eth.Json.uncons s | Eth.Json.reject s "valid abi spec file"
  let (items,e) ← Eth.Json.arrayOf (readOp parseTy) t
  let z := Eth.Json.skip e
  if z.rest.isEmpty then return items
  else Eth.Json.failAt (Eth.Json.lookPos z) "trailing characters"

def parseBytes (parseTy : String → R Ty) (bs : Eth.Types.Bytes) : R (List Item) :=
  match document parseTy bs with
  | .ok items => .ok items
  | .error msg => if msg.startsWith "PANIC:" then .error msg else .error ("Serialization error: " ++ msg ++ "\n\nCaused by:\n    " ++ msg.replace "\n" "\n    ")

def parseABI (parseTy : String → R Ty) (s : String) : R (List Item) :=
  parseBytes parseTy s.toUTF8.data.toList

end Eth.Contract

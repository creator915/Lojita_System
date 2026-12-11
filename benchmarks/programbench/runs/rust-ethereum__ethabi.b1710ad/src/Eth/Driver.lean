import Eth.Types
import Eth.Request
namespace Eth.Driver
open Eth.Types Eth.Request

/-- The format and ABI algorithms are pure. Only the outer machine resolves file paths. -/
structure Library where
  parseTy : String → R Ty
  tyName : Ty → String
  parseVal : Ty → String → Bool → R Val
  encode : List Val → Bytes
  decode : List Ty → Bytes → R (List Val)
  showVal : Val → String
  hashString : String → Bytes
  parseFile : Bytes → R (List Item)

def paramNames (lib : Library) (ps : List Param) : String :=
  "(" ++ String.intercalate "," (ps.map fun p => lib.tyName p.ty) ++ ")"

def inputSig (lib : Library) (f : Item) : String := f.name ++ paramNames lib f.inputs

def fullSig (lib : Library) (f : Item) : String :=
  inputSig lib f ++
    (if f.kind == "function" && !f.outputs.isEmpty then ":" ++ paramNames lib f.outputs else "")

def resolve (lib : Library) (items : List Item) (kind key : String) : R Item := do
  let stem := String.ofList (key.toList.takeWhile (· != '('))
  let group := items.filter (fun f => f.kind == kind && f.name == stem)
  let first :: more := group | throw ("Invalid name: " ++ stem)
  if stem == key then
    if !more.isEmpty then
      throw ("More than one function found for name `" ++ key ++ "`, try providing the full signature")
    return first
  if let some f := group.find? (fun f => fullSig lib f == key) then return f
  if kind == "event" then
    let h := lib.hashString key
    throw ("Invalid signature `0x" ++ hex (h.take 2) ++ "…" ++ hex (h.drop 30) ++ "`")
  throw ("invalid function signature `" ++ key ++ "`")

def renderParams (lib : Library) (types : List Ty) (dataStr : String) : R String := do
  let bs ← readHex dataStr
  let vs ← lib.decode types bs
  return String.intercalate "\n" (List.zipWith (fun t v => lib.tyName t ++ " " ++ lib.showVal v) types vs)

def topicSpace (c : Char) : Bool :=
  c == ' ' || c == '\n' || c == '\r' || c == '\t'

private def topicDigits : List Char → Nat → Nat → List Char → R Bytes
  | [], _, n, acc => if n == 64 then readHex (String.ofList acc.reverse) else .error "Invalid input length"
  | c :: cs, p, n, acc =>
    if topicSpace c then topicDigits cs (p+1) n acc
    else if n ≥ 64 then .error "Invalid input length"
    else if (nybble c).isSome then topicDigits cs (p+1) (n+1) (c :: acc)
    else .error ("Invalid character '" ++ String.singleton c ++ "' at position " ++ toString p)

def parseTopic (s : String) : R Bytes :=
  topicDigits ((if s.startsWith "0x" then (s.drop 2).toString else s).toList) 0 0 []

def topicTy (ty : Ty) : Ty :=
  match ty with
  | .array _ | .fixedArray _ _ | .tuple _ | .bytes | .string => .fixedBytes 32
  | _ => ty

def renderLog (lib : Library) (event : Item) (topicStrs : List String) (dataStr : String) : R String := do
  let topics ← topicStrs.mapM parseTopic
  let bs ← readHex dataStr
  let hashes ← if event.anonymous then pure topics else
    match topics with
    | [] => throw "Invalid data"
    | h :: rest => if h == lib.hashString (inputSig lib event) then pure rest else throw "Invalid data"
  let indexed := event.inputs.filter (·.indexed)
  let unindexed := event.inputs.filter (fun p => !p.indexed)
  let a ← lib.decode (indexed.map fun p => topicTy p.ty) hashes.flatten
  if a.length != hashes.length then throw "Invalid data"
  let b ← lib.decode (unindexed.map (·.ty)) bs
  let pairs := ((indexed.map (·.name)).zip a ++ (unindexed.map (·.name)).zip b).reverse
  let rows ← event.inputs.mapM fun p => do
    let some (_, v) := pairs.find? (fun nv => nv.1 == p.name) | throw "Invalid data"
    return p.name ++ " " ++ lib.showVal v
  return String.intercalate "\n" rows

def execute (lib : Library) (cmd : Cmd) (abi : R Bytes) : R String := do
  match cmd with
  | .encParams pairs lenient =>
    let ts ← pairs.mapM (fun p => lib.parseTy p.1)
    let vs ← (ts.zip pairs).mapM (fun (t,p) => lib.parseVal t p.2 lenient)
    return hex (lib.encode vs)
  | .decParams types s => renderParams lib (← types.mapM lib.parseTy) s
  | .encFunction _ key params lenient =>
    let f ← resolve lib (← lib.parseFile (← abi)) "function" key
    let vs ← (f.inputs.zip params).mapM (fun (p,s) => lib.parseVal p.ty s lenient)
    if vs.length != f.inputs.length then throw "Invalid data"
    return hex ((lib.hashString (inputSig lib f)).take 4 ++ lib.encode vs)
  | .decFunction _ key s =>
    let f ← resolve lib (← lib.parseFile (← abi)) "function" key
    renderParams lib (f.outputs.map (·.ty)) s
  | .decLog _ key topics s =>
    let e ← resolve lib (← lib.parseFile (← abi)) "event" key
    renderLog lib e topics s
  | .emit _ _ _ => return ""

structure Output where
  status : UInt32
  out : String
  err : String

def run (lib : Library) (cmd : Cmd) (abi : R Bytes) : Output :=
  match cmd with
  | .emit status out err => ⟨status, out, err⟩
  | _ => match execute lib cmd abi with
    | .ok s => ⟨0, s ++ "\n", ""⟩
    | .error e =>
      if e.startsWith "PANIC:" then ⟨101, "", (e.drop 6).toString ++ "\n"⟩
      else ⟨1, "", "Error: " ++ e ++ "\n"⟩

end Eth.Driver

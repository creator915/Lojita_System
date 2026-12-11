import LuaVM.Types
import LuaVM.Number
import LuaVM.BaseCore
import LuaVM.Gc
namespace LuaVM.BasePrims

open LuaVM.Types LuaVM.BaseCore

def baseDigit (c : Char) : Nat :=
  if '0' <= c && c <= '9' then c.toNat - '0'.toNat
  else if 'a' <= c && c <= 'z' then c.toNat - 'a'.toNat + 10
  else if 'A' <= c && c <= 'Z' then c.toNat - 'A'.toNat + 10
  else 36

def asciiSpace (c : Char) : Bool := c == ' ' || (c.toNat >= 9 && c.toNat <= 13)

-- Base-specific conversion accumulates modulo one Lua integer, including for
-- very long inputs. Unlike the no-base form it accepts neither dots nor 0x.
def readBase (text : String) (base : Nat) : Option Int := do
  let chars := (((text.toList.dropWhile asciiSpace).reverse).dropWhile asciiSpace).reverse
  let (neg, ds) := match chars with
    | '-' :: ds => (true, ds)
    | '+' :: ds => (false, ds)
    | _ => (false, chars)
  if ds.isEmpty then none else
    let bits ← ds.foldlM (fun acc c =>
      let digit := baseDigit c
      if digit < base then some (acc * base.toUInt64 + digit.toUInt64) else none) (0 : UInt64)
    return wrapInt (if neg then -Int.ofNat bits.toNat else Int.ofNat bits.toNat)

def toNumber (args : List Val) : M (List Val) := do
  let v ← requireArg "tonumber" args 1
  if (atArg args 2).eqv .nil then
    return [(numeric? v).getD .nil]
  let .str text ← needKind "tonumber" args 1 "string" | return [.nil]
  let b ← needInt "tonumber" args 2
  if b < 2 || b > 36 then badArg "tonumber" 2 "base out of range"
  else return [((readBase text b.toNat).map Val.int).getD .nil]

def selectArgs (args : List Val) : M (List Val) := do
  let vs := args.drop 1
  if let .str s := atArg args 1 then
    if s.startsWith "#" then return [.int vs.length]
  let i ← needInt "select" args 1
  let idx := if i < 0 then (Int.ofNat vs.length + 1 + i) else i
  if idx < 1 then badArg "select" 1 "index out of range"
  else return vs.drop (idx.toNat - 1)

def printArgs (invoke : Invoke) (args : List Val) : M (List Val) := do
  let mut sep := ""
  for x in args do
    let t ← toText invoke "print" x
    modify fun s => {s with out := s.out ++ sep ++ t}
    sep := "\t"
  modify fun s => {s with out := s.out ++ "\n"}
  return []

def cText (text : String) : String := String.ofList (text.toList.takeWhile (· != Char.ofNat 0))

def warnArgs (args : List Val) : M (List Val) := do
  let first := cText (← needText "warn" args 1)
  let mut pieces := [first]
  for (v,i) in (args.drop 1).zipIdx do
    let some s := asText? v | argTypeErr "warn" args (i+2) "string"
    pieces := cText s :: pieces
  let on := (← get).warnings
  if !on then
    -- In the off state only a final (non-continuation) control message
    -- can switch the warning sink on.
    if pieces.headD "" == "@on" then modify fun s => {s with warnings := true}
  else if pieces.length == 1 && first.startsWith "@" then
    if first == "@off" then modify fun s => {s with warnings := false}
  else
    modify fun s => {s with err := s.err ++ "Lua warning: " ++ String.join pieces.reverse ++ "\n"}
  return []

def pCall (invoke : Invoke) (args : List Val) : M (List Val) := do
  let fn ← requireArg "pcall" args 1
  match ← captureLua (callFrom invoke "pcall" fn (args.drop 1)) with
  | .ok vs => return .bool true :: vs
  | .error (v,_) => return [.bool false,v]

def xpCall (invoke : Invoke) (args : List Val) : M (List Val) := do
  let handler ← needKind "xpcall" args 2 "function"
  match ← captureLua (callFrom invoke "xpcall" (atArg args 1) (args.drop 2)) with
  | .ok vs => return .bool true :: vs
  | .error (err,stack) =>
    let rec handle : Nat → Val → List String → M Val
      | 0, _, _ => pure (.str "error in error handling")
      | fuel+1, e, trace => do
        match ← captureLua (callOn invoke trace handler [e]) with
        | .ok vs => return vs.headD .nil
        | .error (next,frames) => handle fuel next frames
    return [.bool false, ← handle 32 err stack]

def getMeta (args : List Val) : M (List Val) := do
  let v ← requireArg "getmetatable" args 1
  let mt ← actualMeta v
  let lockVal ← rawGet mt (.str "__metatable")
  return [if lockVal.eqv .nil then mt else lockVal]

def setMeta (args : List Val) : M (List Val) := do
  let t ← needKind "setmetatable" args 1 "table"
  let mt := atArg args 2
  if args.length < 2 || !(mt.eqv .nil || mt.kind == "table") then
    argTypeErr "setmetatable" args 2 "nil or table"
  else if !(← metaField t "__metatable").eqv .nil then
    raiseVal "setmetatable" (.str "cannot change a protected metatable")
  else
    putMeta t mt
    return [t]

def rawSetter (args : List Val) : M (List Val) := do
  let t ← needKind "rawset" args 1 "table"
  let k ← requireArg "rawset" args 2
  let v ← requireArg "rawset" args 3
  if k.eqv .nil then raiseVal "rawset" (.str "table index is nil")
  else if k.nanBits?.isSome then raiseVal "rawset" (.str "table index is NaN")
  else if let .float f := k then
    if f.isNaN then raiseVal "rawset" (.str "table index is NaN")
    else
      rawSet t ((exactInt? f).map Val.int |>.getD k) v
      return [t]
  else
    rawSet t k v
    return [t]

def remainingKeys (k : Val) (entries : List (Val × Val)) : Option (List (Val × Val)) :=
  match entries.dropWhile (fun p => !(p.1.eqv k)) with
  | [] => none
  | _::xs => some xs

def entryOut (entry : Option (Val × Val)) : List Val :=
  match entry with
  | none => [.nil]
  | some (.float f,v) => [((exactInt? f).map Val.int).getD (.float f),v]
  | some (k,v) => [k,v]

def nextEntry (args : List Val) : M (List Val) := do
  let t ← needKind "next" args 1 "table"
  let .tab i := t | return [.nil]
  let k := atArg args 2
  let entries := (← getTab t).entries
  if k.eqv .nil then
    -- Remember key order so clearing an already visited entry during pairs
    -- doesn't invalidate the traversal. Values returned always come from t.
    let slot := "next:" ++ toString i
    let mut saved ← stateGet slot
    if saved.eqv .nil then
      saved ← allocTab
      stateSet slot saved
    setTab saved {metatab := nextHistoryMarker, entries := entries.map fun p => (p.1,.nil)}
    return entryOut entries.head?
  if let some rest := remainingKeys k entries then return entryOut rest.head?
  let saved ← stateGet ("next:" ++ toString i)
  if let some rest := remainingKeys k (← getTab saved).entries then
    for (key,_) in rest do
      let val ← rawGet t key
      if !val.eqv .nil then return entryOut (some (key,val))
    return [.nil]
  raiseVal "next" (.str "invalid key to 'next'")

def ipNext (invoke : Invoke) (args : List Val) : M (List Val) := do
  let i := Val.int (wrapInt ((← needInt "ipairsaux" args 2) + 1))
  let v ← iterIndex invoke "ipairsaux" (atArg args 1) i
  if v.eqv .nil then return [.nil] else return [i,v]

def luaPairs (invoke : Invoke) (args : List Val) : M (List Val) := do
  let v ← requireArg "pairs" args 1
  let f ← metaField v "__pairs"
  if f.eqv .nil then return [.native "next",v,.nil]
  return padResults 3 (← callFrom invoke "pairs" f [v] "metamethod 'pairs'")

-- Approximate live storage in the monotone heap. The VM doesn't reclaim or
-- move objects; stable references must survive collectgarbage calls.
def heapBytes (s : VM) : Nat :=
  256 + s.cells.size * 16 + s.funcs.size * 96 + s.handles.size * 64 +
    s.tables.foldl (fun n t => n + 48 + t.entries.length * 32) 0

def gcParam (args : List Val) : M (List Val) := do
  let key ← needText "collectgarbage" args 2
  let defaults : List (String × Int) :=
    [("pause",250),("stepmul",200),("stepsize",9600),("minormul",20),("majorminor",50),("minormajor",68)]
  let some (_,v) := defaults.find? (fun p => p.1 == key)
    | badArg "collectgarbage" 2 ("invalid option '" ++ key ++ "'")
  let old ← stateGet ("gc:" ++ key)
  let newVal ← optInt "collectgarbage" args 3 (-1)
  if newVal >= 0 then stateSet ("gc:" ++ key) (.int newVal)
  return [if old.eqv .nil then .int v else old]

def collect (invoke : Invoke) (args : List Val) : M (List Val) := do
  let opt ← if (atArg args 1).eqv .nil then pure "collect" else needText "collectgarbage" args 1
  match opt with
  | "stop" | "restart" =>
    stateSet "gc:stopped" (.bool (opt == "stop"))
    return [.int 0]
  | "collect" =>
    if ← LuaVM.Gc.active then return [.nil]
    stateSet "gc:work" (.int 0)
    LuaVM.Gc.collect invoke
    return [.int 0]
  | "count" => return [.float (intFloat (heapBytes (← get)) / 1024.0)]
  | "isrunning" => return [.bool (!(← stateGet "gc:stopped").truth)]
  | "step" =>
    let step ← optInt "collectgarbage" args 2 0
    if ← LuaVM.Gc.active then return [.nil]
    let old ← stateGet "gc:work"
    let work := ((intOf? old).getD 0).toNat + max 1 step.toNat * 1024
    let finished := work >= heapBytes (← get)
    stateSet "gc:work" (.int (if finished then 0 else Int.ofNat work))
    if finished then return [.bool (← LuaVM.Gc.tryCollect invoke)]
    return [.bool false]
  | "incremental" | "generational" =>
    let old ← stateGet "gc:mode"
    stateSet "gc:mode" (.str opt)
    return [if old.eqv .nil then .str "generational" else old]
  | "param" => gcParam args
  | _ => badArg "collectgarbage" 1 ("invalid option '" ++ opt ++ "'")

def run (invoke : Invoke) (name : String) (args : List Val) : M (List Val) := do
  match name with
  | "assert" =>
    let v ← requireArg name args 1
    if v.truth then return args
    raiseVal name (args[1]?.getD (.str "assertion failed!"))
  | "error" => raiseVal name (atArg args 1) (← optInt name args 2 1)
  | "pcall" => pCall invoke args
  | "xpcall" => xpCall invoke args
  | "type" => return [.str (← requireArg name args 1).kind]
  | "tonumber" => toNumber args
  | "tostring" => return [.str (← toText invoke name (← requireArg name args 1))]
  | "print" => printArgs invoke args
  | "warn" => warnArgs args
  | "select" => selectArgs args
  | "getmetatable" => getMeta args
  | "setmetatable" => setMeta args
  | "rawget" =>
    let t ← needKind name args 1 "table"
    return [← rawGet t (← requireArg name args 2)]
  | "rawset" => rawSetter args
  | "rawequal" =>
    let x ← requireArg name args 1
    return [.bool (x.eqv (← requireArg name args 2))]
  | "rawlen" =>
    match atArg args 1 with
    | .str text => return [.int text.length]
    | .tab i => return [.int (← rawLen (.tab i))]
    | _ => argTypeErr name args 1 "table or string"
  | "pairs" => luaPairs invoke args
  | "ipairs" => return [.native "(base.ipairs)", ← requireArg name args 1, .int 0]
  | "next" => nextEntry args
  | "(base.ipairs)" => ipNext invoke args
  | "(base.filetostring)" =>
    let .file i := atArg args 1 | argTypeErr name args 1 "FILE*"
    return [.str (← fileText i)]
  | "collectgarbage" => collect invoke args
  | _ => raiseVal name (.str ("unknown base function '" ++ name ++ "'"))

end LuaVM.BasePrims

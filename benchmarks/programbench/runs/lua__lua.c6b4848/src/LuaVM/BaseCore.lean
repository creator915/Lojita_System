import LuaVM.Types
import LuaVM.Number
namespace LuaVM.BaseCore

open LuaVM.Types

def atArg (args : List Val) (n : Nat) : Val := args[n-1]?.getD .nil

def isFn : Val → Bool
  | .fn _ | .native _ => true
  | _ => false

def asText? : Val → Option String
  | .str s => some s
  | .int n => some (toString n)
  | v@(.nan _) => some (LuaVM.Number.showVal v)
  | .float f => some (LuaVM.Number.showFloat f)
  | _ => none

def numeric? : Val → Option Val
  | .int n => some (.int n)
  | v@(.nan _) => some v
  | .float f => some (.float f)
  | .str s =>
    let space := fun (c : Char) => c == ' ' || (c.toNat >= 9 && c.toNat <= 13)
    let chars := s.toList
    if chars.any (fun c => c.toNat == 0) then none
    else LuaVM.Number.parse (String.ofList (((chars.dropWhile space).reverse.dropWhile space).reverse))
  | _ => none

def intOf? (v : Val) : Option Int :=
  match numeric? v with
  | some (.int n) => some n
  | some (.float f) => exactInt? f
  | _ => none

-- Private VM bookkeeping is a heap object, not a global/registry key visible
-- to Lua programs. No new field is needed in the shared VM representation.
private def marker : Val := .native "(LuaVM.BaseCore state)"

def privateTable? (s : VM) : Option Val :=
  (s.tables.findIdx? fun t => t.metatab.eqv marker).map Val.tab

def privateTable : M Val := do
  if let some t := privateTable? (← get) then return t
  let t ← allocTab
  setTab t {metatab := marker}
  return t

def stateGet (key : String) : M Val := do
  match privateTable? (← get) with
  | some t => rawGet t (.str key)
  | none => return .nil

def stateSet (key : String) (v : Val) : M Unit := do
  rawSet (← privateTable) (.str key) v

-- Keep the caller's saved cells (not copies of their possibly mutable values)
-- and live expression temporaries visible to an explicit collection in body.
def holdRoots {α : Type} (cells : List Nat) (vals : List Val) (body : M α) : M α := fun s =>
  let inner := {s with heldCells := cells ++ s.heldCells, heldVals := vals ++ s.heldVals}
  match body inner with
  | .ok v after => .ok v {after with heldCells := s.heldCells, heldVals := s.heldVals}
  | .error e after => .error e {after with heldCells := s.heldCells, heldVals := s.heldVals}

-- The private iterator remembers dead key identities, not strong references.
def nextHistoryMarker : Val := .native "(LuaVM.BaseCore key history)"

-- Registration records are newest first. Store numeric IDs, never .tab
-- values: the finalizer queue itself must not keep its subjects alive.
def registerFinalizer (t : Val) : M Unit := do
  let .tab i := t | return ()
  let mt := (← getTab t).metatab
  if (← rawGet mt (.str "__gc")).eqv .nil then return ()
  if (← get).finalized.contains i || (← stateGet "gc:closing").truth then return ()
  let mut reg ← stateGet "gc:registrations"
  if reg.eqv .nil then
    reg ← allocTab
    stateSet "gc:registrations" reg
  let entries ← getTab reg
  let key := Val.int i
  if !entries.entries.any (fun p => key.eqv p.1) then
    setTab reg {entries with entries := (key, .bool true) :: entries.entries}

def normalizeFrame (line : String) : String :=
  if line.startsWith "[C]:0: " then "[C]: " ++ (line.drop 7).toString else line

def contextStack (s : VM) : List String :=
  (whereAt s :: s.frames).map normalizeFrame

def cWhat (s : VM) (name : String) : String :=
  if s.callHint != "" then "in " ++ s.callHint
  else if name == "" then "in ?" else "in function '" ++ name ++ "'"

def nativeStack (s : VM) (name : String) : List String :=
  ("[C]: " ++ cWhat s name) :: contextStack s

def lineLoc (line : String) : Option String := do
  if line.startsWith "[C]:" || line.startsWith "(...tail" then none
  else
    let parts := line.splitOn ": "
    if parts.length <= 1 then none else some (": ".intercalate parts.dropLast)

def located (v : Val) (level : Int) (frames : List String) : Val :=
  match v with
  | .str msg =>
    if level <= 0 then v else
    match frames[level.toNat-1]?.bind lineLoc with
    | some pos => .str (pos ++ ": " ++ msg)
    | none => v
  | _ => v

def raiseVal {α : Type} (name : String) (v : Val) (level : Int := 1) : M α := do
  let s ← get
  throw (.lua (located v level (contextStack s)) (nativeStack s name))

def badArg {α : Type} (fn : String) (i : Nat) (reason : String) : M α := do
  let s ← get
  let display := ((s.callHint.splitOn "'")[1]?).getD fn
  let meth := s.callHint.startsWith "method '"
  let desc := if meth && i == 1 then "calling '" ++ display ++ "' on bad self"
    else "bad argument #" ++ toString (if meth then i-1 else i) ++ " to '" ++ display ++ "'"
  raiseVal fn (.str (desc ++ " (" ++ reason ++ ")"))

def fileMeta : M Val := do
  let mt ← stateGet "mt:userdata"
  if !mt.eqv .nil then return if mt.eqv (.bool false) then .nil else mt
  let methods ← allocTab ((["close","flush","lines","read","seek","setvbuf","write"] : List String).map
    fun k => (Val.str k, Val.native ("file." ++ k)))
  let t ← allocTab [(.str "__name", .str "FILE*"), (.str "__index", methods),
    (.str "__tostring", .native "(base.filetostring)"),
    (.str "__close", .native "file.close"), (.str "__gc", .native "file.close")]
  stateSet "mt:userdata" t
  return t

-- Keep identities for captured cells disjoint from POSIX handle indices.
def cellHandleBase : Nat := 18446744073709551616

def actualMeta : Val → M Val
  | .tab i => do return (← getTab (.tab i)).metatab
  | .str _ => do return (← get).stringMeta
  | .file i => do
    if i >= cellHandleBase then return ← stateGet "mt:lightuserdata"
    let mt ← stateGet ("filemt:" ++ toString i)
    if mt.eqv .nil then fileMeta else return if mt.eqv (.bool false) then .nil else mt
  | v => stateGet ("mt:" ++ v.kind)

def putMeta (obj mt : Val) : M Unit := do
  match obj with
  | .tab _ =>
    setTab obj { (← getTab obj) with metatab := mt }
    registerFinalizer obj
  | .str _ => modify fun s => {s with stringMeta := mt}
  | .file i => if i >= cellHandleBase then stateSet "mt:lightuserdata" mt else stateSet ("filemt:" ++ toString i) (if mt.eqv .nil then .bool false else mt)
  | _ => stateSet ("mt:" ++ obj.kind) mt

def metaField (v : Val) (field : String) : M Val := do
  rawGet (← actualMeta v) (.str field)

def typeName (v : Val) : M String := do
  let .str n ← metaField v "__name" | return v.kind
  return n

def argTypeErr {α : Type} (fn : String) (args : List Val) (i : Nat) (expected : String) : M α := do
  let got ← match args[i-1]? with
    | none => pure "no value"
    | some v => typeName v
  badArg fn i (expected ++ " expected, got " ++ got)

def requireArg (fn : String) (args : List Val) (i : Nat) : M Val :=
  match args[i-1]? with
  | some v => pure v
  | none => badArg fn i "value expected"

def needKind (fn : String) (args : List Val) (i : Nat) (kind : String) : M Val := do
  if let some v := args[i-1]? then
    if v.kind == kind then return v
  argTypeErr fn args i kind

def needInt (fn : String) (args : List Val) (i : Nat) : M Int := do
  let v := atArg args i
  if let some n := intOf? v then return n
  if (numeric? v).isSome then badArg fn i "number has no integer representation"
  else argTypeErr fn args i "number"

def optInt (fn : String) (args : List Val) (i : Nat) (defaultVal : Int) : M Int :=
  if (atArg args i).eqv .nil then pure defaultVal else needInt fn args i

def needText (fn : String) (args : List Val) (i : Nat) : M String :=
  match asText? (atArg args i) with
  | some s => pure s
  | none => argTypeErr fn args i "string"

def restoreCtx (caller after : VM) : VM :=
  {after with
    locals := caller.locals, varargs := caller.varargs, source := caller.source,
    line := caller.line, frame := caller.frame, frames := caller.frames, callHint := caller.callHint}

def cleanFault : Fault → Fault
  | .lua (.str s) tr =>
    .lua (.str (if s.startsWith "[C]:0: " then (s.drop 7).toString else s)) (tr.map normalizeFrame)
  | .lua v tr => .lua v (tr.map normalizeFrame)
  | other => other

-- Reconstruct the caller view for native-to-Lua calls. On *both* exits,
-- restore the dynamic call context but retain heap mutations and output.
def withStack (s : VM) (stack : List String) (hint : String) : VM :=
  let frame := normalizeFrame (stack.headD "[C]: in ?")
  let parts := frame.splitOn ": "
  let pos := (": ".intercalate parts.dropLast).splitOn ":"
  let c := frame.startsWith "[C]:" || parts.length < 2
  {s with
    source := if c then "[C]" else ":".intercalate pos.dropLast,
    line := if c then 0 else ((pos.getLast?.getD "").toNat?).getD 0,
    frame := parts.getLast?.getD "in ?", frames := stack.drop 1, callHint := hint}

def callOn (invoke : Invoke) (stack : List String) (fn : Val) (args : List Val)
    (hint : String := "") : M (List Val) := fun caller =>
  let run := holdRoots (caller.locals.map Prod.snd) (fn :: args ++ caller.varargs) (invoke fn args)
  match run (withStack caller stack hint) with
  | .ok result after => .ok result (restoreCtx caller after)
  | .error fault after => .error (cleanFault fault) (restoreCtx caller after)

def callFrom (invoke : Invoke) (name : String) (fn : Val) (args : List Val)
    (hint : String := "") : M (List Val) := do
  callOn invoke (nativeStack (← get) name) fn args hint

def captureLua {α : Type} (m : M α) : M (Except (Val × List String) α) := fun s =>
  match m s with
  | .ok v after => .ok (.ok v) after
  | .error (.lua v tr) after => .ok (.error (v,tr)) after
  | .error other after => .error other after

def padResults (n : Nat) (xs : List Val) : List Val :=
  xs.take n ++ List.replicate (n-xs.length) .nil

def fileText (i : Nat) : M String := do
  if let some h := (← get).handles[i]? then
    if h.closed then return "file (closed)"
  let display := LuaVM.Number.showVal (.file i)
  if display.startsWith "file (" then return display
  return "file (" ++ ((display.splitOn ": ").getLast?.getD display) ++ ")"

def toText (invoke : Invoke) (name : String) (v : Val) : M String := do
  let handler ← metaField v "__tostring"
  if !handler.eqv .nil then
    let result ← callFrom invoke name handler [v] "metamethod 'tostring'"
    if let some t := asText? (result.headD .nil) then return t
    raiseVal name (.str "'__tostring' must return a string")
  else
    match v with
    | .str s => return s
    | .int n => return toString n
    | .nan _ => return LuaVM.Number.showVal v
    | .float f => return LuaVM.Number.showFloat f
    | .nil => return "nil"
    | .bool b => return if b then "true" else "false"
    | _ =>
      let repr := match v with
        | .file i => if i >= cellHandleBase then "userdata: 0x" ++ String.ofList (Nat.toDigits 16 i)
          else LuaVM.Number.showVal v
        | _ => LuaVM.Number.showVal v
      if let .str n ← metaField v "__name" then
        if let some tail := (repr.splitOn ": ")[1]? then return n ++ ": " ++ tail
      return repr

def iterIndex (invoke : Invoke) (name : String) (obj key : Val) : M Val :=
  let rec loop : Nat → Val → M Val
    | 0, _ => raiseVal name (.str "'__index' chain too long; possible loop")
    | fuel+1, v => do
      if v.kind == "table" then
        let raw ← rawGet v key
        if !raw.eqv .nil then return raw
      let mm ← metaField v "__index"
      if mm.eqv .nil then
        if v.kind == "table" then return .nil
        raiseVal name (.str ("attempt to index a " ++ (← typeName v) ++ " value"))
      else if isFn mm then
        return (← callFrom invoke name mm [v,key] "metamethod 'index'").headD .nil
      else loop fuel mm
  loop 2000 obj

end LuaVM.BaseCore

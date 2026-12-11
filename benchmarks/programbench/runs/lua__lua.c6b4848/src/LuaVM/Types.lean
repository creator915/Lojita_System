import LojitaCtx.Posix.Types
namespace LuaVM.Types

inductive Node where
  | nilLit
  | boolLit (b : Bool)
  | num (text : String)
  | str (text : String)
  | var (name : String)
  | dots
  | one (x : Node)
  | unary (op : String) (x : Node)
  | binary (op : String) (x y : Node)
  | index (x key : Node)
  | call (fn : Node) (args : List Node)
  | method (obj : Node) (key : String) (args : List Node)
  | table (fields : List (Option Node × Node))
  | func (params : List String) (variadic : Bool) (body : Node)
  | atLine (line : Nat) (x : Node)
  | block (body : List Node)
  | assign (lhs rhs : List Node)
  | localBind (names : List String) (rhs : List Node)
  | localFun (name : String) (f : Node)
  | ret (xs : List Node)
  | ite (branches : List (Node × Node)) (otherwise : Node)
  | whileDo (test body : Node)
  | repeatDo (body test : Node)
  | forNum (name : String) (lo hi step body : Node)
  | forIn (names : List String) (xs : List Node) (body : Node)
  | breakDo
  | label (name : String)
  | jump (name : String)
  deriving Inhabited

inductive Val where
  | nil
  | bool (b : Bool)
  | int (n : Int)
  | float (x : Float)
  | nan (bits : UInt64)
  | str (s : String)
  | tab (id : Nat)
  | fn (id : Nat)
  | native (name : String)
  | file (id : Nat)
  | thread (id : Nat)
  deriving Inhabited

def Val.truth : Val → Bool
  | .nil | .bool false => false
  | _ => true

def Val.kind : Val → String
  | .nil => "nil"
  | .bool _ => "boolean"
  | .int _ | .float _ | .nan _ => "number"
  | .str _ => "string"
  | .tab _ => "table"
  | .fn _ | .native _ => "function"
  | .file _ => "userdata"
  | .thread _ => "thread"

-- Lean canonicalizes NaN bit patterns. Lua also exposes their sign and
-- payload via formatting, unary negation and string.pack/unpack.
def Val.fromBits (u : UInt64) : Val :=
  if (u &&& 0x7ff0000000000000) == 0x7ff0000000000000 && (u &&& 0xfffffffffffff) != 0
  then .nan u else .float (Float.ofBits u)

def Val.nanBits? : Val → Option UInt64
  | .nan u => some u
  | .float f => if f.isNaN then some f.toBits else none
  | _ => none

def Val.fresult (f : Float) (a b : Val := .nil) (negative : Bool := true) : Val :=
  if !f.isNaN then .float f else
    let u := (a.nanBits?.orElse fun _ => b.nanBits?).getD
      (if negative then 0xfff8000000000000 else 0x7ff8000000000000)
    .nan (u ||| 0x8000000000000)

def wrapInt (n : Int) : Int := (n + 9223372036854775808) % 18446744073709551616 - 9223372036854775808

def intFloat (i : Int) : Float :=
  if i < 0 then -i.natAbs.toUInt64.toFloat else i.toNat.toUInt64.toFloat

def exactInt? (f : Float) : Option Int :=
  if f.isFinite && f.floor == f && f >= -9223372036854775808.0 && f < 9223372036854775808.0 then
    some (if f < 0 then -Int.ofNat ((-f).toUInt64.toNat) else Int.ofNat f.toUInt64.toNat)
  else none

def Val.eqv : Val → Val → Bool
  | .nil, .nil => true
  | .bool a, .bool b => a == b
  | .int a, .int b => a == b
  | .float a, .float b => a == b
  | .int a, .float b | .float b, .int a => exactInt? b == some a
  | .str a, .str b | .native a, .native b => a == b
  | .tab a, .tab b | .fn a, .fn b | .file a, .file b | .thread a, .thread b => a == b
  | _, _ => false

structure Table where
  entries : List (Val × Val) := []
  metatab : Val := .nil
  arrayLimit : Nat := 0
  border : Option Nat := none
  deriving Inhabited

abbrev Env := List (String × Nat)

structure Closure where
  params : List String
  variadic : Bool
  body : Node
  env : Env
  source : String
  line : Nat
  chunk : Bool := false
  deriving Inhabited

structure Handle where
  path : String
  pos : Nat := 0
  mode : String := "r"
  closed : Bool := false
  deriving Inhabited

structure ProcReq where
  cmd : String
  input : Option String := none
  deriving Inhabited

structure ProcResult where
  out : String := ""
  err : String := ""
  code : Nat := 0
  signal : Bool := false
  deriving Inhabited

inductive Fault where
  | lua (value : Val) (trace : List String)
  | needFile (path : String)
  | needInput
  | needProc (req : ProcReq)
  | needWritable (path : String)
  | quit (code : UInt32)
  deriving Inhabited

structure VM where
  tables : Array Table := #[{}]
  cells : Array Val := #[]
  funcs : Array Closure := #[]
  locals : Env := []
  varargs : List Val := []
  source : String := "(command line)"
  line : Nat := 1
  frame : String := "in main chunk"
  frames : List String := ["[C]: in ?"]
  callHint : String := ""
  out : String := ""
  err : String := ""
  warnings : Bool := false
  environ : List (String × String) := []
  files : List (String × Option String) := []
  writes : List (String × String) := []
  stdin : Option String := none
  inPos : Nat := 0
  handles : Array Handle := #[]
  input : Val := .file 0
  output : Val := .file 1
  rng : Nat := 42
  stringMeta : Val := .nil
  packageTable : Val := .nil
  loadedTable : Val := .nil
  preloadTable : Val := .nil
  tbc : List (String × Nat) := []
  heldVals : List Val := []
  heldCells : List Nat := []
  finalized : List Nat := []
  tracing : Bool := false
  hookBusy : Bool := false
  hookLast : Option (String × Nat) := none
  hookCount : Nat := 0
  hookTicks : Nat := 0
  localeName : String := "C"
  epoch : Nat := 0
  edits : List (String × Option String) := []
  procIdx : Nat := 0
  procResults : Array ProcResult := #[]
  diskReads : List ((Nat × String) × Option String) := []
  writeChecks : List ((Nat × String) × Option (String × Nat)) := []
  fileErrors : List (String × String) := []
  deriving Inhabited

abbrev M := EStateM Fault VM
abbrev Invoke := Val → List Val → M (List Val)
abbrev Native := Invoke → String → List Val → M (List Val)
abbrev Compile := String → String → Except String Node

def loc (s : VM) := s.source ++ ":" ++ toString s.line
def whereAt (s : VM) := (if s.source == "" || s.source == "[C]" then "[C]" else loc s) ++ ": " ++ s.frame

def failLua {α : Type} (msg : String) (inC : String := "") : M α := do
  let s ← get
  let extra := if inC == "" then [] else ["[C]: " ++ (if s.callHint == "" then inC else "in " ++ s.callHint)]
  throw (.lua (.str (loc s ++ ": " ++ msg)) (extra ++ whereAt s :: s.frames))

def badLuaArg {α : Type} (fn : String) (ix : Nat) (msg : String) (methodOffset : Bool := true) : M α := do
  let hint := (← get).callHint
  let name := ((hint.splitOn "'")[1]?).getD fn
  let meth := hint.startsWith "method " && methodOffset
  let desc := if meth && ix == 1 then "calling '" ++ name ++ "' on bad self"
    else "bad argument #" ++ toString (if meth then ix-1 else ix) ++ " to '" ++ name ++ "'"
  failLua (desc ++ " (" ++ msg ++ ")") ("in function '" ++ fn ++ "'")

def getTab (t : Val) : M Table := do
  let .tab i := t | return {}
  return (← get).tables[i]?.getD {}

def setTab (t : Val) (tbl : Table) : M Unit := do
  let .tab i := t | return ()
  modify fun s => {s with tables := s.tables.setIfInBounds i tbl}

def allocTab (entries : List (Val × Val) := []) (arrayLimit : Nat := 0) : M Val := do
  let s ← get
  set {s with tables := s.tables.push { entries, arrayLimit }}
  return .tab s.tables.size

def rawGet (t k : Val) : M Val := do
  return (((← getTab t).entries.find? (fun p => p.1.eqv k)).map Prod.snd).getD .nil

def rawSet (t k v : Val) : M Unit := do
  let tbl ← getTab t
  let es := if v.eqv .nil then tbl.entries.filter fun p => !(p.1.eqv k)
    else if tbl.entries.any (fun p => p.1.eqv k) then tbl.entries.map fun p => if p.1.eqv k then (k,v) else p
    else tbl.entries ++ [(k,v)]
  setTab t {tbl with entries := es}

def rawLen (t : Val) : M Nat := do
  let tab ← getTab t
  let present (i : Nat) := i == 0 || tab.entries.any fun p => p.1.eqv (.int (Int.ofNat i)) && !p.2.eqv .nil
  let rec search : Nat → Nat → Nat → Nat
    | 0, lo, _ => lo
    | f+1, lo, hi => Id.run do
      if hi <= lo+1 then return if present hi then hi else lo
      let mid := (lo+hi)/2
      if present mid then
        if !present (mid+1) then return mid
        return search f mid hi
      if present (mid-1) then return mid-1
      return search f lo mid
  let rec expand : Nat → Nat → Nat → Nat
    | 0, lo, _ => lo
    | f+1, lo, step =>
      if present (lo+step) then expand f (lo+step) (step*2)
      else search (step.log2+2) lo (lo+step)
  let m := tab.border.getD (tab.arrayLimit/2)
  let result := if present m then
      if !present (m+1) then m
      else if m+1 < tab.arrayLimit then search (tab.arrayLimit.log2+2) m tab.arrayLimit
      else if !present (m+2) then m+1
      else expand 65 m 1
    else if present (m-1) then m-1 else search (m.log2+2) 0 m
  let result := if present (result+1) then expand 65 result 1 else result
  setTab t {tab with border := some result}
  return result

def getGlobal (name : String) := rawGet (.tab 0) (.str name)
def setGlobal (name : String) (v : Val) := rawSet (.tab 0) (.str name) v

def bindLocal (name : String) (v : Val) : M Unit := do
  modify fun s => {s with locals := (name,s.cells.size)::s.locals, cells := s.cells.push v}

def makeFn (c : Closure) : M Val := do
  let s ← get
  set {s with funcs := s.funcs.push c}
  return .fn s.funcs.size

def pathKey (p : String) : String :=
  if p.isEmpty then "" else (if p.startsWith "/" then "/" else "./") ++
    String.intercalate "/" ((p.splitOn "/").filter (fun s => s != "." && s != ""))

def samePath (p q : String) := p == q || pathKey p == pathKey q

def readVirtual (p : String) : M (Option String) := do
  let s ← get
  if let some (_,v) := s.writes.find? (fun x => samePath x.1 p) then return some v
  if let some (_,v) := s.files.find? (fun x => samePath x.1 p) then return v
  if let some (_,v) := s.diskReads.find? (fun x => x.1.1 == s.procIdx && samePath x.1.2 p) then return v
  throw (.needFile p)

def writeError (p : String) : M (Option (String × Nat)) := do
  let s ← get
  if let some (_,v) := s.writeChecks.find? (fun x => x.1.1 == s.procIdx && samePath x.1.2 p) then return v
  throw (.needWritable p)

def writeVirtual (p data : String) : M Unit :=
  modify fun s => {s with writes := (p,data)::s.writes.filter (fun x => !samePath x.1 p)}

def byteText (bs : List UInt8) : String := String.ofList (bs.map (fun b => Char.ofNat b.toNat))
def textBytes (v : String) : List UInt8 := v.toList.map (fun c => c.toNat.toUInt8)

end LuaVM.Types

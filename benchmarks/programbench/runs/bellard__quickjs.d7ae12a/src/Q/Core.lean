import Std
namespace Q.Core

structure Options where
  expr : Option String := none
  args : List String := []
  includes : List String := []
  mode : String := ""
  std : Bool := false
  strict : Bool := false
  strip : Bool := false
  stripSource : Bool := false
  noReject : Bool := false
  quit : Bool := false
  dump : Bool := false
  trace : Bool := false
  interactive : Bool := false
  stack : Nat := 1048576
  memory : Option Nat := none
  deriving Inhabited

structure Output where
  out : String := ""
  err : String := ""
  code : Nat := 0
  deriving Inhabited

structure Loc where
  line : Nat := 1
  col : Nat := 1
  pos : Nat := 0
  deriving Inhabited, Repr

inductive Node where
  | mk (tag text : String) (args : List Node) (loc : Loc)
  deriving Inhabited

def Node.tag : Node → String | .mk t _ _ _ => t
def Node.text : Node → String | .mk _ s _ _ => s
def Node.args : Node → List Node | .mk _ _ a _ => a
def Node.loc : Node → Loc | .mk _ _ _ l => l
def Node.atN (n : Node) (i : Nat) := n.args[i]?.getD default

inductive Val where
  | undef | null | bool (b : Bool) | num (n : Float) | big (n : Int)
  | str (s : String) | sym (s : String) | ref (id : Nat) | native (name : String)
  deriving Inhabited, Repr

def intV (i : Int) := Val.num (Float.ofInt i)
def natV (i : Nat) := Val.num (Float.ofNat i)
def arg (vs : List Val) (i : Nat := 0) : Val := vs[i]?.getD .undef
def Val.isU : Val → Bool | .undef => true | _ => false
def Val.nil : Val → Bool | .undef | .null => true | _ => false
def Val.id : Val → Nat | .ref i => i | _ => 0
def Val.isRef : Val → Bool | .ref _ => true | _ => false

structure Frame where
  file : String := "<cmdline>"
  name : String := "<eval>"
  loc : Loc := {}
  deriving Inhabited
structure Obj where
  kind : String := "Object"
  props : List (String × Val) := []
  hidden : List String := []
  consts : List String := []
  proto : Val := .undef
  elems : Array Val := #[]
  data : Val := .undef
  extra : List Val := []
  code : Node := default
  scope : List Nat := []
  file : String := ""
  strict : Bool := false
  deriving Inhabited

structure Job where
  fn : Val
  recv : Val := .undef
  args : List Val := []
  target : Val := .undef
  delay : Nat := 0
  deriving Inhabited

inductive Action where
  | read (path : String)
  | write (path : String) (bytes : List UInt8)
  | remove (path : String) (dir : Bool)
  | mkdir (path : String) (mode : Nat)
  | rename (src dst : String)
  | listDir (path : String)
  | stat (path : String) (follow : Bool)
  | input
  | prompt (out : String)
  | link (target path : String)
  | readlink (path : String)
  | times (path : String) (atime mtime : Nat)
  | tty (fd : Nat)
  deriving Inhabited
structure Reply where
  errno : Nat := 0
  bytes : List UInt8 := []
  names : List String := []
  stat : List (String × Val) := []
  deriving Inhabited

structure VM where
  opts : Options := {}
  output : Output := {}
  heap : Array Obj := #[{}, {kind := "global"}, {kind := "lexical"}]
  scope : List Nat := [2,1]
  env : List (String × String) := []
  cwd : String := "/work"
  now : Nat := 0
  responses : List Reply := []
  files : List (String × String) := []
  modules : List (String × Val) := []
  frame : Frame := {}
  stack : List Frame := []
  strict : Bool := false
  thisVal : Val := .ref 1
  newTarget : Val := .undef
  exports : Val := .undef
  jobs : List Job := []
  rejected : List Val := []
  yields : List Val := []
  stdin : Option String := none
  deriving Inhabited

inductive Signal where
  | ret (v : Val) | brk | cont | exc (v : Val) (trace : List Frame)
  | stop (code : Nat) | request (a : Action)
  deriving Inhabited

abbrev M := EStateM Signal VM
abbrev Call := Val → Val → List Val → Bool → M Val
abbrev Eval := Node → M Val

def perform (a : Action) : M Reply := do
  match (← get).responses with
  | [] => throw (.request a)
  | r :: rs => modify fun s => {s with responses := rs}; return r

def emit (str : String) (err := false) : M Unit := modify fun s =>
  let o := s.output
  { s with output := if err then {o with err := o.err ++ str} else {o with out := o.out ++ str} }

def alloc (o : Obj) : M Val := do
  let i := (← get).heap.size
  if (← get).opts.trace then emit ("A " ++ toString (72 + 16 * (o.elems.size + o.props.length)) ++ " -> JS" ++ toString i ++ "\n")
  modify fun s => {s with heap := s.heap.push o}
  return .ref i

def obj (v : Val) : M Obj := do return (← get).heap[v.id]?.getD {}
def changeObj (v : Val) (f : Obj → Obj) : M Unit := modify fun s =>
  {s with heap := s.heap.modify v.id f}
def arrayV (vs : List Val) := alloc {kind := "Array", elems := vs.toArray}
def objectV (ps : List (String × Val)) := alloc {props := ps}
def property (o : Obj) (key : String) : Val := (o.props.lookup key).getD .undef
def putPair {α : Type} (ps : List (String × α)) (k : String) (v : α) : List (String × α) :=
  if ps.any (·.1 == k) then ps.map fun p => if p.1 == k then (k,v) else p
  else ps ++ [(k,v)]
def put (v : Val) (k : String) (x : Val) : M Unit :=
  changeObj v fun o => {o with props := putPair o.props k x}

def failJS {α : Type} (name msg : String) : M α := do
  let st ← get
  let v ← alloc {kind := "Error", props := [("name",.str name),("message",.str msg)], hidden := ["name","message"]}
  throw (.exc v (st.frame :: st.stack))
def typeErr {α : Type} (msg : String) : M α := failJS "TypeError" msg
def rangeErr {α : Type} (msg : String) : M α := failJS "RangeError" msg

end Q.Core

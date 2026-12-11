import Hush.Types
import Hush.Number
import Hush.Runtime
import Hush.Ops
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
namespace Hush.Engine
open Hush.Types Hush.Runtime LojitaCtx.Posix

structure Services where
  builtin : String → List Val → Pos → R Val
  iterNext : String → Nat → Pos → R Val
  joinJob : Nat → Pos → R Val
  command : Node → R Val
  loadModule : String → Pos → R (String × Node)

def stdNames := ["randint","trim","float","push","glob","range","int","print","randseed","import","read","env","cwd","catch","split","try_typecheck","rand","substr","replace","println","contains","bind","len","assert","sort","bytes","is_empty","iter","to_string","cd","sleep","pop","error","type","args","typecheck","panic","has_error","exit","export","regex"]

def installStd : R Unit := do
  let mut fields := stdNames.map fun k => (k, Val.native ("std." ++ k))
  for name in ["json","hex","base64"] do
    let d ← newDict (["encode","decode"].map fun k => (k, Val.native ("std." ++ name ++ "." ++ k)))
    fields := (name,d)::fields
  let std ← newDict fields
  let _ ← declare "std" std
  pure ()

inductive Act where
  | initStd
  | visit (n : Node)
  | drop
  | atom (v : Val)
  | storeAt (uid : Nat)
  | setProp (lhs : Node)
  | gather (n : Node)
  | unary (n : Node)
  | lazyBin (n : Node)
  | binary (n : Node)
  | access (n : Node) (asMethod : Bool)
  | prepare (call : Node)
  | applyArgs (call : Node) (callee : Val)
  | invoke (p : Pos) (f receiver : Val) (args : List Val)
  | choose (n : Node)
  | restore (env : Env)
  | bodyEnd (env : Env) (file : String) (vs : List Val)
  | caught (env : Env) (file : String) (vs : List Val)
  | doReturn | doTry
  | testWhile (n : Node)
  | loopBack (n : Node) (it : Option Val) (env : Env) (vs : List Val)
  | forStart (n : Node) | forValue (n : Node) (it : Val)
  | moduleEnd (key file : String) (env : Env) (vs : List Val)
  deriving Inhabited

abbrev K := List Act
abbrev Stack := List Val
abbrev Frame := K × Stack

def mkBlock : List Node → K → K
  | [], k => .atom .nil :: k
  | [n], k => .visit n :: k
  | n::ns, k => .visit n :: .drop :: mkBlock ns k

def assignSlot (i : Nat) (v : Val) : R Unit := modify fun s => {s with cells := s.cells.setIfInBounds i v}

def keyPos (n : Node) : Pos := (n.atN 1).pos

def visit (svc : Services) (n : Node) (k : K) (vs : Stack) : R Frame := do
  let push := fun (v : Val) => (k,v::vs)
  let one := n.atN 0
  let two := n.atN 1
  match n.tag with
  | "block" => return (mkBlock n.kids k,vs)
  | "id" => return push (lookup (← get) n.val)
  | "lit" =>
    let s ← get
    let v := match n.val with
      | "true" => Val.bool true | "false" => .bool false
      | "self" => lookup s "self"
      | _ => .nil
    return push v
  | "str" => return push (.str n.val)
  | "byte" => return push (.byte (UInt8.ofNat ((n.val.toList.headD '\x00').toNat)))
  | "int" => return push (.int (n.val.toInt?.getD 0))
  | "float" => return push (.float (Hush.Number.parse n.val))
  | "function" =>
    let s ← get
    return push (.closure (.mk n.tag s.file n.pos n.kids) s.env)
  | "array" => return (n.kids.map Act.visit ++ .gather n :: k,vs)
  | "dict" => return (n.kids.map (fun pair => Act.visit (pair.atN 0)) ++ .gather n :: k,vs)
  | "let" =>
    let uid ← declare n.val .nil
    return (.visit one :: .storeAt uid :: k, vs)
  | "assign" =>
    if one.tag == "id" then
      return (.visit two :: .storeAt (((← get).env.lookup one.val).getD 0) :: k,vs)
    else
      let ik := if one.tag == "dot" then Act.atom (.str one.val) else .visit (one.atN 1)
      return (.visit two :: .visit (one.atN 0) :: ik :: .setProp one :: k,vs)
  | "un" => return (.visit one :: .unary n :: k,vs)
  | "try" => return (.visit one :: .doTry :: k,vs)
  | "bin" =>
    if n.val == "and" || n.val == "or" then return (.visit one :: .lazyBin n :: k,vs)
    else return (.visit one :: .visit two :: .binary n :: k,vs)
  | "dot" | "index" =>
    let ik := if n.tag == "dot" then Act.atom (.str n.val) else .visit two
    return (.visit one :: ik :: .access n false :: k,vs)
  | "call" =>
    let rest := Act.prepare n :: k
    if one.tag == "dot" || one.tag == "index" then
      let ik := if one.tag == "dot" then Act.atom (.str one.val) else .visit (one.atN 1)
      return (.visit (one.atN 0) :: ik :: .access one true :: rest,vs)
    return (.visit one :: rest,vs)
  | "if" => return (.visit one :: .choose n :: k,vs)
  | "while" => return (.visit one :: .testWhile n :: k,vs)
  | "for" => return (.visit one :: .forStart n :: k,vs)
  | "break" => throw .brk
  | "return" =>
    if n.kids.isEmpty then throw (.ret .nil)
    return (.visit one :: .doReturn :: k,vs)
  | "cmd" => return push (← svc.command n)
  | _ => return push .nil

def invoke (svc : Services) (p : Pos) (callee receiver : Val) (args : List Val) (k : K) (vs : Stack) : R Frame := do
  match callee with
  | .closure n captured =>
    let s ← get
    let params := (n.atN 0).kids
    unless params.length == args.length do arityErr p args.length params.length
    set {s with env := captured, file := n.val}
    let _ ← declare "self" receiver
    for (param,v) in params.zip args do
      let _ ← declare param.val v
    return (.visit (n.atN 1) :: .bodyEnd s.env s.file vs :: k,[])
  | .bound f self => return (.invoke p f self args :: k,vs)
  | .iter name i =>
    if name == "cmd.join" then return (k,(← svc.joinJob i p)::vs)
    unless args.isEmpty do arityErr p args.length 0
    return (k, (← svc.iterNext name i p) :: vs)
  | .native "std.catch" =>
    unless args.length == 1 do arityErr p args.length 1
    let f := args.headD .nil
    unless typeName f == "function" do typeErr p f "function"
    let s ← get
    return (.invoke p f .nil [] :: .caught s.env s.file vs :: k,vs)
  | .native "std.import" =>
    unless args.length == 1 do arityErr p args.length 1
    let arg := args.headD .nil
    let .str path := arg | typeErr p arg "string"
    let (key,tree) ← svc.loadModule path p
    let s ← get
    if let some v := s.modules.lookup key then return (k,v::vs)
    set {s with file := key, env := [("std",0)], modules := (key,.nil)::s.modules}
    return (.visit tree :: .moduleEnd key s.file s.env vs :: k,[])
  | .native name => return (k,(← svc.builtin name args p)::vs)
  | _ => failAt p ("attempt to call (" ++ render (← get) callee true ++ "), which is not a function")

def stepAct (svc : Services) (a : Act) (k : K) (vs : Stack) : R Frame := do
  let v := vs.headD .nil
  let tail := vs.drop 1
  let w := tail.headD .nil
  let more := tail.drop 1
  match a with
  | .initStd => installStd; return (k,vs)
  | .visit n => visit svc n k vs
  | .drop => return (k,tail)
  | .atom t => return (k,t::vs)
  | .storeAt i => assignSlot i v; return (k,.nil::tail)
  | .setProp lhs =>
    Ops.setIndex (lhs.atN 0).pos (keyPos lhs) w v (more.headD .nil)
    return (k,.nil :: more.drop 1)
  | .gather n =>
    let count := n.kids.length
    let items := (vs.take count).reverse
    let result ← if n.tag == "array" then newArray items else newDict ((n.kids.map Node.val).zip items)
    return (k,result :: vs.drop count)
  | .unary n => return (k,(← Ops.unary n.val n.pos (n.atN 0).pos v)::tail)
  | .lazyBin n =>
    let .bool x := v | typeErr (n.atN 0).pos v "bool"
    if (x && n.val == "or") || (!x && n.val == "and") then return (k,vs)
    return (.visit (n.atN 1) :: .binary n :: k,vs)
  | .binary n => return (k,(← Ops.binary n.val n.pos (n.atN 0).pos (n.atN 1).pos w v)::more)
  | .access n method =>
    let got ← Ops.getIndex (n.atN 0).pos (keyPos n) w v
    let value := if method && typeName got == "function" then Val.bound got w else got
    return (k,value::more)
  | .prepare call =>
    unless typeName v == "function" do
      failAt (call.atN 0).pos ("attempt to call (" ++ render (← get) v true ++ "), which is not a function")
    let args := call.kids.drop 1
    return (args.map Act.visit ++ .applyArgs call v :: k,tail)
  | .applyArgs call f =>
    let count := call.kids.length - 1
    let args := (vs.take count).reverse
    return (.invoke call.pos f .nil args :: k,vs.drop count)
  | .invoke p f r args => invoke svc p f r args k vs
  | .choose n =>
    let ok ← Ops.cond (n.atN 0).pos v
    let branch := n.kids[if ok then 1 else 2]?
    match branch with
    | none => return (k,.nil::tail)
    | some body => return (.visit body :: .restore (← get).env :: k,tail)
  | .restore e => modify fun s => {s with env := e}; return (k,vs)
  | .caught .. => return (k,vs)
  | .bodyEnd e file saved =>
    modify fun s => {s with env := e, file := file}
    return (k,v::saved)
  | .moduleEnd key file e saved =>
    modify fun s => {s with env := e, file := file, modules := (key,v)::s.modules}
    return (k,v::saved)
  | .doReturn => throw (.ret v)
  | .doTry => match v with | .error .. => throw (.ret v) | _ => return (k,vs)
  | .testWhile n =>
    if ← Ops.cond (n.atN 0).pos v then return (.visit (n.atN 1) :: .loopBack n none (← get).env tail :: k,tail)
    return (k,.nil::tail)
  | .loopBack n it env saved =>
    modify fun s => {s with env}
    match it with
    | none => return (.visit (n.atN 0) :: .testWhile n :: k,saved)
    | some f => return (.invoke (n.atN 0).pos f .nil [] :: .forValue n f :: k,saved)
  | .forStart n =>
    unless typeName v == "function" do typeErr (n.atN 0).pos v "function"
    return (.invoke (n.atN 0).pos v .nil [] :: .forValue n v :: k,tail)
  | .forValue n f =>
    let p := (n.atN 0).pos
    let .dict _ := v | typeErr p v "dict"
    let doneV ← Ops.getIndex p p v (.str "finished")
    let .bool finish := doneV | typeErr p doneV "bool"
    if finish then return (k,.nil::tail)
    let current ← Ops.getIndex p p v (.str "value")
    let env := (← get).env
    let _ ← declare n.val current
    return (.visit (n.atN 1) :: .loopBack n (some f) env tail :: k,tail)

def unwind (stop : Stop) : K → St → Option (Frame × St)
  | [],_ => none
  | a::k,s => match a, stop with
    | .bodyEnd e file saved, .ret v => some ((k,v::saved),{s with env := e,file})
    | .loopBack _ _ env saved, .brk => some ((k,.nil::saved),{s with env})
    | .caught e file saved, .panic msg => some ((k,.error ("caught panic: " ++ msg) (.str "panic") :: saved),{s with env := e,file})
    | _,_ => unwind stop k s

abbrev MachineState := Frame × St
abbrev Outcome := Except Stop Val × St
def program (svc : Services) (tree : Node) (file : String) (args : List String) :
    PosixMachine CoreCaps MachineState Outcome :=
  ⟨(([.initStd,.visit tree],[]),{file,argv := args}),fun ((actions,vs),s) => do
    match actions with
    | [] => return .inr (.ok (vs.headD .nil),s)
    | a::k =>
      let (res,s') ← ((stepAct svc a k vs).run).run s
      match res with
      | .ok frame => return .inl (frame,s')
      | .error ex =>
        match unwind ex k s' with
        | none => return .inr (.error ex,s')
        | some state => return .inl state⟩

end Hush.Engine

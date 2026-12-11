import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Errno
import LJ.Types
import LJ.Options
import LJ.Numeric
import LJ.Parse
import LJ.Foreign
import LJ.Strings
import LJ.Core
import LJ.Dump
namespace LJ.Inspect
open LJ.Types LJ.Core LojitaCtx.Posix

def names : List String :=
  ["debug.debug", "debug.getfenv", "debug.gethook", 
   "debug.getinfo", "debug.getlocal", "debug.getmetatable", 
   "debug.getregistry", "debug.getupvalue", "debug.setfenv", 
   "debug.sethook", "debug.setlocal", "debug.setmetatable", 
   "debug.setupvalue", "debug.traceback", "debug.upvalueid", 
   "debug.upvaluejoin", "getfenv", "setfenv", 
   "jit.profile.dumpstack", "jit.profile.start", "jit.profile.stop", 
   "jit.util.funcbc", "jit.util.funcinfo", "jit.util.funck", 
   "jit.util.funcuvname", "jit.util.ircalladdr", "jit.util.traceexitstub", 
   "jit.util.traceinfo", "jit.util.traceir", "jit.util.tracek", 
   "jit.util.tracemc", "jit.util.tracesnap"]

def stringVal (v : V) (d := "") : String := match v with
  | .str x => x
  | _ => d

def record (fields : List (String × V)) : M Vs := do
  let d := fields.filterMap fun (k,v) => if v == .nil then none else some (V.str k,v)
  return [← newTable {dict := d.reverse}]

-- Bound depth independently of the number of siblings.
def walk : Nat → Node → Block
  | 0, _ => []
  | k+1, n =>
    let children : Block := match n with
      | .single _ x | .un _ _ x | .localfn _ _ x => [x]
      | .index _ x y | .bin _ _ x y => [x,y]
      | .call _ f xs | .method _ f _ xs => f::xs
      | .decl _ _ xs | .ret _ xs | .scope _ xs => xs
      | .assign _ xs ys | .forin _ _ xs ys => xs ++ ys
      | .cond _ x ys zs => x::(ys ++ zs)
      | .loop _ x ys | .rep _ ys x => x::ys
      | .fornum _ _ a b c xs => a::b::c::xs
      | .table _ fs => fs.flatMap fun (x,y) => x.toList ++ [y]
      | _ => []
    n :: children.flatMap (walk k)

def closure (s : VM) : V → Option Closure
  | .func i => s.funcs[i]?
  | .builtin p => do
    guard (p.startsWith "proto:")
    s.funcs[← (p.drop 6).toString.toNat?]?
  | _ => none

def captures (c : Closure) : Locals := Id.run do
  let mut out : Locals := []
  for n in c.body.flatMap (walk 128) do
    if let .var _ x := n then
      if !c.params.contains x && (out.lookup x).isNone then
        if let some i := c.captured.lookup x then out := (x,i)::out
  return out.reverse

def nups (s : VM) (v : V) : Nat :=
  match closure s v with
  | some c => (captures c).length
  | none => if v == .builtin "print" then 1 else 0

def frames (s : VM) := (s.frame::s.stack).filter (·.fn != .nil)

def info (s : VM) (a opts : V) : M Vs := do
  let byLevel := a matches .num _
  let level := natOf a
  let f := if byLevel then
      if level == 0 then some ({fn := .builtin "debug.getinfo", name := "getinfo", main := false} : Frame)
      else (frames s)[level-1]?
    else none
  if byLevel && f.isNone then return [.nil]
  let v := (f.map (·.fn)).getD a
  let c := closure s v
  let main := (f.map (·.main)).getD ((c.map (·.start)) == some 0)
  let native := !main && c.isNone
  if native && !(v matches .builtin _) then
    err "bad argument #1 to 'getinfo' (function or level expected)"
  let src := if native then "=[C]" else (f.map (·.source)).getD (c.getD default).source
  let lo := if native then V.int (-1) else V.nat (if main then 0 else (c.getD default).start)
  let hi := if native then V.int (-1) else V.nat ((c.map (·.last)).getD 0)
  let line := if native || !byLevel then V.int (-1) else V.nat (f.getD default).line
  let nm := (f.map (·.name)).getD ""
  let flags := (stringVal opts "flnSu").toList
  if flags.any (fun ch => !("flnSuL".toList.contains ch)) then
    err "bad argument #2 to 'getinfo' (invalid option)"
  let mut fields : List (String × V) := []
  if flags.contains 'S' then
    fields := [("source",.str src),("short_src",.str (shortName src)),
      ("what",.str (if native then "C" else if main then "main" else "Lua")),
      ("linedefined",lo),("lastlinedefined",hi)]
  if flags.contains 'u' then
    fields := [("nups",.nat (nups s v)),("nparams",.nat (c.getD default).params.length),
      ("isvararg",.bool (native || main || (c.getD default).vararg))] ++ fields
  if flags.contains 'l' then fields := ("currentline",line)::fields
  if flags.contains 'n' then
    fields := ("namewhat",.str (if nm == "" then "" else "global"))::fields
    if nm != "" then fields := ("name",.str nm)::fields
  if flags.contains 'f' then fields := ("func",v)::fields
  if flags.contains 'L' && !native then
    let lines := (c.getD default).body.map Node.line
    fields := ("activelines", ← newTable {dict := lines.map fun l => (V.nat l,V.bool true)})::fields
  record fields

def environment (s : VM) (name : String) (a b : V) : M Vs := do
  let setting := name.endsWith "setfenv"
  let dbg := name.startsWith "debug."
  let byLevel := !dbg && (a == .nil || (a matches .num _))
  let l := natOf a 1
  let fr := if byLevel && l > 0 then (frames s)[l-1]? else none
  if byLevel && l > 0 && fr.isNone then err "invalid level"
  let v := (fr.map (·.fn)).getD a
  let env := ((closure s v).map (·.env)).getD ((fr.map (·.env)).getD (.tbl 0))
  if !setting then
    if dbg && !(a matches .thread _ | .func _ | .builtin _) then return [.nil]
    return [env]
  unless b matches .tbl _ do err "bad argument #2 to 'setfenv' (table expected)"
  if let .func i := v then
    modify fun t => {t with funcs := t.funcs.modify i fun c => {c with env := b}}
  else if !(byLevel || (v matches .thread _)) then
    err "'setfenv' cannot change environment of given object"
  let update := fun (f : Frame) =>
    if f.fn == v || (f.main && l == 0) then {f with env := b} else f
  modify fun t => {t with frame := update t.frame, stack := t.stack.map update}
  return if byLevel && l == 0 then [] else [v]

def variables (s : VM) (name : String) (a b c d : V) : M Vs := do
  let n := natOf b
  if name.endsWith "local" then
    if let some cl := closure s a then
      return [if n == 0 then .nil else ((cl.params[n-1]?).map V.str).getD .nil]
    let some f := (frames s)[natOf a - 1]? | err "level out of range"
    if intOf b < 0 then
      let some x := f.dots[(intOf b).natAbs-1]? | return [.nil]
      return [.str "(*vararg)",x]
    let locals := f.vars.reverse
    if n == 0 then return [.nil]
    let some (key,i) := locals[n-1]? | return [.nil]
    if name == "debug.setlocal" then
      setCell i c
      return [.str key]
    return [.str key,s.cells[i]?.getD .nil]
  let some cl := closure s a | return []
  let uv := captures cl
  let some (key,i) := uv[n-1]? | return []
  if n == 0 then return []
  match name with
  | "debug.setupvalue" => setCell i c; return [.str key]
  | "debug.upvalueid" => return [.builtin ("cell:" ++ toString i)]
  | "debug.upvaluejoin" =>
    let some other := closure s c | err "Lua function expected"
    let some (_,j) := (captures other)[natOf d - 1]? | err "invalid upvalue index"
    if let .func id := a then
      let caps := cl.captured.map fun (x,k) => (x,if x == key then j else k)
      modify fun t => {t with funcs := t.funcs.modify id fun g => {g with captured := caps}}
    return []
  | _ => return [.str key,s.cells[i]?.getD .nil]

-- Bytecode instruction modes combine operand classes and metamethod index.
def operandMode (op : Nat) :=
  if op >= 22 && op <= 31 then 21657 + (op-22)%5*2048
  else if op >= 32 && op <= 37 then 20889 + (op-32)*2048
  else match op with
    | 18 | 19 => 45441 | 20 => 33153 | 21 => 10625 | 38 => 16929
    | 39 => 46337 | 41 => 45953 | 42 => 46209 | 43 => 46081
    | 54 => 1281 | 56 => 1305 | 57 => 1305 | 58 => 1305
    | 66 | 68 => 19202 | 71 => 45874 | 73 => 45826 | _ => 45828

def packed (code : List Nat) : Nat :=
  code.foldr (fun b n => 256*n+b) 0

-- Introspection uses the bytecode encoder for the supported instruction subset.
-- When a closure requires the AST interpreter, infer sizes from the tree.
def util (s : VM) (name : String) (a b : V) : M Vs := do
  if name == "jit.util.traceinfo" then
    if natOf a == 0 || natOf a > s.traceCount then return []
    return ← record [("link",a),("linktype",.str "loop"),("nins",.nat 1),
      ("nk",.nat 0),("nexit",.nat 1)]
  unless name.startsWith "jit.util.func" do return []
  let some cl := closure s a |
    if name == "jit.util.funcinfo" then
      record [("ffid",.nat (match a with | .builtin n => max 1 (builtinId n) | _ => 1)),
        ("addr",.nat 0),("upvalues",.nat (nups s a))]
    else pure []
  let nodes := cl.body.flatMap (walk 128)
  let uv := captures cl
  let p := cl.params.length
  let k := natOf b
  let ops := nodes.filter fun x => match x with
    | .var .. | .lit .. | .scope .. | .single .. => false
    | _ => true
  let compiled := ((LJ.Dump.compile cl).run {}).map Prod.snd
  let slots := (compiled.map (·.slots)).getD <| max 1 (p + (ops.filter fun x => x matches .bin .. | .un .. | .decl ..).length)
  let ns := (compiled.map fun c => c.kn.toList.map fun n => V.num (Float.ofBits n)).getD <| nodes.filterMap fun | .lit _ (.num x) => some (V.num x) | _ => none
  let gs := (compiled.map fun c => c.kg.toList.map V.str).getD <| nodes.filterMap fun | .lit _ (.str x) => some (V.str x) | _ => none
  match name with
  | "jit.util.funcuvname" => return (uv[k]?).toList.map fun x => V.str x.1
  | "jit.util.funck" =>
    return if intOf b < 0 then gs[(intOf b).natAbs-1]?.toList else ns[k]?.toList
  | "jit.util.funcbc" =>
    if k == 0 then return [.nat (slots*256 + (if cl.vararg then 92 else 89)),.nat 45060]
    if let some code := compiled then
      let some inst := code.code[k-1]? | return []
      return [.nat (packed inst),.nat (operandMode (inst.headD 0))]
    if k > ops.length then return []
    if k == ops.length then return [.nat (76 + p*256 + 131072),.nat 45828]
    return [.nat (32 + p*256 + 65536),.nat 20889]
  | _ =>
    let proto := match a with | .func i => V.builtin ("proto:" ++ toString i) | _ => a
    let line := ((ops.reverse[k-1]?).map Node.line).getD cl.start
    record [("params",.nat p),("stackslots",.nat slots),("bytecodes",.nat ((compiled.map (·.code.size)).getD ops.length+1)),
      ("gcconsts",.nat gs.length),("nconsts",.nat ns.length),("upvalues",.nat uv.length),
      ("linedefined",.nat cl.start),("lastlinedefined",.nat cl.last),("currentline",.nat line),
      ("isvararg",.bool cl.vararg),("children",.bool (nodes.any fun x => x matches .fn ..)),
      ("source",.str cl.source),("loc",.str (shortName cl.source ++ ":" ++ toString line)),("proto",proto)]

def lib (name : String) (args : Vs) : M Vs := do
  let s ← get
  let xs := if (arg args 0 matches .thread _) &&
      ["debug.getinfo","debug.traceback","debug.getlocal","debug.setlocal",
       "debug.gethook","debug.sethook","jit.profile.dumpstack"].contains name then args.drop 1 else args
  let a := arg xs 0
  let b := arg xs 1
  if name.startsWith "jit.util." then return ← util s name a b
  match name with
  | "debug.getinfo" => info s a b
  | "debug.getfenv" | "debug.setfenv" | "getfenv" | "setfenv" => environment s name a b
  | "debug.getmetatable" => return [← metaTable a]
  | "debug.setmetatable" =>
    unless b == .nil || (b matches .tbl _) do err "nil or table expected"
    if a matches .str _ then modify fun t => {t with strMeta := b}
    else changeTab a fun t => {t with mt := b}
    return [a]
  | "debug.traceback" =>
    if a != .nil && !(a matches .str _) then return [a]
    let fs := (frames s).drop (natOf b 1 - 1)
    let msg := if a == .nil then "" else stringVal a ++ "\n"
    return [.str (msg ++ trace {s with frame := fs.headD s.frame, stack := fs.drop 1})]
  | "jit.profile.dumpstack" =>
    return [.str (String.intercalate "\n" (((frames s).take (natOf b 100)).map Frame.loc))]
  | "debug.getregistry" | "debug.sethook" | "debug.gethook" =>
    let key := V.builtin "inspect-state"
    let i := s.tabs.toList.findIdx (·.mt == key)
    if i == s.tabs.size then
      let r ← newTable {dict := [(.str "_LOADED",s.loaded),(.str "_PRELOAD",s.preload)]}
      let _ ← newTable {mt := key, data := #[r,.nil,.str "",.nat 0]}
    let t := ((← get).tabs[i]?.getD {})
    if name == "debug.getregistry" then return [arg t.data.toList 0]
    if name == "debug.gethook" then return t.data.toList.drop 1
    changeTab (.tbl i) fun u =>
      {u with data := #[arg t.data.toList 0,a,.str (stringVal b),.nat (natOf (arg xs 2))]}
    return []
  | "debug.debug" | "jit.profile.start" | "jit.profile.stop" => return []
  | _ => variables s name a b (arg xs 2) (arg xs 3)

end LJ.Inspect

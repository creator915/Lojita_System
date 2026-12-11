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
namespace LJ.Core
open LojitaCtx.Posix LJ.Types

abbrev Fields := List (V × V)

structure Tab where
  data : Array V := #[]
  dict : Fields := []
  mt : V := .nil
  proxy : Bool := false
  fixed : Bool := false
  deriving Inhabited

def arrayKey : V → Option Nat
  | .num n => if n >= 1 && n < 100000000 && n == n.floor then some (n.toUInt64.toNat-1) else none
  | _ => none

def Tab.fetch (t : Tab) (k : V) : V := Id.run do
  if let some i := arrayKey k then
    if let some v := t.data[i]? then return v
  return (t.dict.lookup k).getD .nil

def Tab.put (t : Tab) (k v : V) : Tab := Id.run do
  if let some i := arrayKey k then
    if i < t.data.size then return { t with data := t.data.set! i v }
    if (i == t.data.size || (i == 1 && t.data.size == 0)) && v != .nil then
      let mut data := if i == t.data.size then t.data.push v else #[V.nil,v]
      let mut d := t.dict.filter (·.1 != k)
      for _ in [:d.length] do
        let next := V.nat (data.size+1)
        let some val := d.lookup next | break
        data := data.push val
        d := d.filter (·.1 != next)
      return { t with data, dict := d }
  let d := t.dict.filter (·.1 != k)
  return { t with dict := if v == .nil then d else (k,v)::d }

def Tab.len (t : Tab) : Nat := Id.run do
  let n := t.data.size
  if n == 0 then return 0
  let mut hi := if t.fixed then n else 2^((n-1).log2+1)
  if t.data[hi-1]?.getD .nil != .nil then return hi
  let mut lo := 0
  for _ in [:hi.log2+1] do
    if hi-lo <= 1 then break
    let mid := (lo+hi)/2
    if t.data[mid-1]?.getD .nil == .nil then hi := mid else lo := mid
  return lo

def Tab.fields (t : Tab) : Fields :=
  (t.data.toList.zipIdx.filterMap (fun (v,i) => if v == .nil then none else some (V.nat (i+1),v))) ++ t.dict.reverse

abbrev Locals := List (String × Nat)
structure Closure where
  source : String
  start : Nat
  last : Nat
  params : List String
  vararg : Bool
  body : Block
  captured : Locals
  env : V
  text : String := ""
  deriving Inhabited

structure Frame where
  source : String := "=(command line)"
  name : String := ""
  fn : V := .nil
  line : Nat := 1
  vars : Locals := []
  dots : Vs := []
  env : V := .tbl 0
  main : Bool := true
  deriving Inhabited

structure Context where
  frame : Frame := {}
  stack : List Frame := []
  thread : Nat := 0
  deriving Inhabited

structure Handle where
  fd : Nat
  unread : List UInt8 := []
  closed : Bool := false
  deriving Inhabited

structure VM extends Context where
  cells : Array V := #[]
  tabs : Array Tab := #[{}]
  funcs : Array Closure := #[]
  strs : V := .nil
  strMeta : V := .nil
  loaded : V := .nil
  preload : V := .nil
  files : Array Handle := #[⟨0,[],false⟩,⟨1,[],false⟩,⟨2,[],false⟩]
  input : Nat := 0
  output : Nat := 1
  iters : Array (List Vs) := #[]
  threads : Array (V × String) := #[(.nil,"running")]
  jit : LJ.Options.Jit := {}
  heap : LJ.Foreign.Heap := {}
  environ : List (String × String) := []
  seed : Nat := 1
  gc : Bool := true
  gcPause : Nat := 200
  gcStep : Nat := 200
  dumps : List (String × V) := []
  traceCount : Nat := 0
  cmeta : List (String × V) := []
  excluded : Vs := []
  hooks : List (String × V) := []

inductive Fault where
  | error (v : V) (trace : String)
  | exit (code : UInt32)
  | ret (vs : Vs)
  | tail (fn : V) (args : Vs)
  | brk
  | jump (name : String)

inductive Switch where
  | resume (id : Nat) (args : Vs)
  | give (values : Vs)
  | tick

-- Continuations stay outside the Lua heap. Both yields and POSIX calls suspend
-- the same computation; the driver only needs a stack of resumers.
inductive Step (α : Type) where
  | done (a : α) (s : VM)
  | fail (f : Fault) (s : VM)
  | sys (op : SysOp) (h : op.cap ∈ CoreCaps) (k : Ret op.Result → Step α)
  | swap (act : Switch) (s : VM) (k : Vs → VM → Step α)

def M (α : Type) := VM → Step α

def Step.thenM {α β} (x : Step α) (f : α → M β) : Step β :=
  match x with
  | .done a s => f a s
  | .fail e s => .fail e s
  | .sys o h k => .sys o h fun r => (k r).thenM f
  | .swap a s k => .swap a s fun v t => (k v t).thenM f

def Step.catchM {α} (x : Step α) (f : Fault → M α) : Step α :=
  match x with
  | .done a s => .done a s
  | .fail e s => f e s
  | .sys o h k => .sys o h fun r => (k r).catchM f
  | .swap a s k => .swap a s fun v t => (k v t).catchM f

@[instance] def instM0 : Monad M where
  pure a s := .done a s
  bind x f s := (x s).thenM f

@[instance] def instM1 : MonadStateOf VM M where
  get s := .done s s
  set s _ := .done () s
  modifyGet f s := let (a,t) := f s; .done a t

@[instance] def instM2 : MonadExceptOf Fault M where
  throw e s := .fail e s
  tryCatch x f s := (x s).catchM f

def syscall (op : SysOp) (h : op.cap ∈ CoreCaps) : M (Ret op.Result) :=
  fun s => .sys op h fun r => .done r s

def switchTo (act : Switch) : M Vs := fun s => .swap act s fun v t => .done v t

def shortName (src : String) : String :=
  if src.startsWith "=" then (src.drop 1).toString
  else if src.startsWith "@" then
    if src.length > 60 then "..." ++ (src.takeEnd 56).toString else (src.drop 1).toString
  else
    let head := (src.splitOn "\n").headD ""
    "[string \"" ++ (head.take 48).toString ++ (if head.length > 48 || head != src then "..." else "") ++ "\"]"

def Frame.loc (f : Frame) : String := shortName f.source ++ ":" ++ toString f.line

def Frame.trace (f : Frame) : String :=
  "\n\t" ++ f.loc ++ ": in " ++ (if f.main then "main chunk" else "function '" ++ f.name ++ "'")

def trace (s : VM) (name := "") : String :=
  "stack traceback:" ++ (if name == "" then "" else if s.frame.fn == .nil then "\n\t[C]: at 0x000000000010" else "\n\t[C]: in function '" ++ name ++ "'") ++
    String.join (((s.frame::s.stack).filter (·.fn != .nil)).map Frame.trace) ++ "\n\t[C]: at 0x000000000000"

def err {α : Type} (msg : String) (name := "") (level : Nat := 1) : M α := do
  let s ← get
  let frames := ((s.frame::s.stack).filter (·.fn != .nil))
  let crossesCatch := (frames.take (level-1)).any (·.name == "?")
  let atLine := if crossesCatch then none else (frames[level-1]?).map (·.loc ++ ": ")
  throw (Fault.error (.str ((if level == 0 then "" else atLine.getD "") ++ msg)) (trace s name))

def setLine (line : Nat) : M Unit :=
  modify fun s => {s with frame := {s.frame with line}}

def tableOf (s : VM) (v : V) : Tab :=
  match v with
  | .tbl id => s.tabs[id]?.getD {}
  | _ => {}

def raw (t k : V) : M V := fun s => .done ((tableOf s t).fetch k) s
def field (t : V) (k : String) := raw t (.str k)
def glob (name : String) := field (.tbl 0) name
def changeTab (t : V) (f : Tab → Tab) : M Unit := do
  if let .tbl i := t then modify fun s => {s with tabs := s.tabs.modify i f}

def put (t k v : V) : M Unit := do
  if k == .nil then err "table index is nil"
  if let .num n := k then
    if n.isNaN then err "table index is NaN"
  changeTab t (·.put k v)

def storeField (t : V) (name : String) (v : V) := put t (.str name) v
def global (name : String) (v : V) := storeField (.tbl 0) name v
def newTable (t : Tab := {}) : M V := modifyGet fun s => (.tbl s.tabs.size, {s with tabs := s.tabs.push t})
def arrayTable (a : Vs) : M V := newTable {data := a.toArray}
def metaTable (v : V) : M V := fun s =>
  let mt := match v with
    | .str _ => s.strMeta
    | .cdata i => match s.heap.objs[i]? with
      | some o => (s.cmeta.lookup o.ty.name).getD .nil
      | none => .nil
    | _ => (tableOf s v).mt
  .done mt s
def metaField (v : V) (key : String) : M V := do
  let m ← metaTable v
  if m == .nil then return .nil
  field m key

def localVar (name : String) (v : V) : M Unit := modify fun s =>
  {s with frame := {s.frame with vars := (name,s.cells.size)::s.frame.vars}, cells := s.cells.push v}
def setCell (idx : Nat) (v : V) : M Unit := modify fun s => {s with cells := s.cells.set! idx v}
def allocFn (cl : Closure) : M V := modifyGet fun s => (.func s.funcs.size,{s with funcs := s.funcs.push cl})
def getAt (a : Array Handle) (i : Nat) : Handle := a[i]?.getD ⟨0,[],true⟩
def fileVal (i : Nat) := V.builtin ("FILE:" ++ toString i)
def fileIdx : V → Option Nat
  | .builtin name => if name.startsWith "FILE:" then (name.drop 5).toString.toNat? else none
  | _ => none

def builtins : List (Nat × List String) :=
  [(2,["assert","type","next","pairs","ipairs_aux","ipairs","getmetatable","setmetatable","getfenv",
       "setfenv","rawget","rawset","rawequal","unpack","select","tonumber","tostring","error",
       "pcall","xpcall","loadfile","load","loadstring","dofile","gcinfo","collectgarbage","newproxy","print"]),
   (30,["coroutine.status","coroutine.running","coroutine.isyieldable","coroutine.create",
        "coroutine.yield","coroutine.resume","wrap","coroutine.wrap"]),
   (38,["math.abs","math.floor","math.ceil","math.sqrt","math.log10","math.exp","math.sin",
        "math.cos","math.tan","math.asin","math.acos","math.atan","math.sinh","math.cosh",
        "math.tanh","math.frexp","math.modf","math.log","math.atan2","math.pow","math.fmod",
        "math.ldexp","math.min","math.max","math.random","math.randomseed"]),
   (64,["bit.tobit","bit.bnot","bit.bswap","bit.lshift","bit.rshift","bit.arshift","bit.rol",
        "bit.ror","bit.band","bit.bor","bit.bxor","bit.tohex"]),
   (76,["string.byte","string.char","string.sub","string.rep","string.reverse","string.lower","string.upper",
        "string.dump","string.find","string.match","string.iterator","string.gmatch","string.gsub","string.format",
        "table.maxn","table.insert","table.concat","table.sort","table.new","table.clear"]),
   (105,["io.open","io.popen","io.tmpfile","io.close","io.read","io.write","io.flush",
         "io.input","io.output","io.lines","io.type"]),
   (116,["os.execute","os.remove","os.rename","os.tmpname","os.getenv","os.exit","os.clock",
         "os.date","os.time","os.difftime","os.setlocale"]),
   (127,["debug.getregistry","debug.getmetatable","debug.setmetatable","debug.getfenv","debug.setfenv",
         "debug.getinfo","debug.getlocal","debug.setlocal","debug.getupvalue","debug.setupvalue",
         "debug.upvalueid","debug.upvaluejoin","debug.sethook","debug.gethook","debug.debug","debug.traceback"]),
   (143,["jit.on","jit.off","jit.flush","jit.status","jit.security","jit.attach",
         "jit.util.funcinfo","jit.util.funcbc","jit.util.funck","jit.util.funcuvname","jit.util.traceinfo",
         "jit.util.traceir","jit.util.tracek","jit.util.tracesnap","jit.util.tracemc","jit.util.traceexitstub",
         "jit.util.ircalladdr","jit.opt.start"]),
   (187,["ffi.cdef","ffi.new","ffi.cast","ffi.typeof","ffi.typeinfo","ffi.istype","ffi.sizeof","ffi.alignof",
         "ffi.offsetof","ffi.errno","ffi.string","ffi.copy","ffi.fill","ffi.abi","ffi.metatype","ffi.gc","ffi.load"])]

def builtinId (name : String) : Nat := Id.run do
  for (start,names) in builtins do
    if names.contains name then return start + names.idxOf name
  return 0

def disp (s : VM) : V → String
  | .nil => "nil" | .bool b => toString b
  | .num n => LJ.Numeric.showNum n | .str x => x
  | .complex r i => LJ.Numeric.showNum r ++ (if i < 0 then "" else "+") ++ LJ.Numeric.showNum i ++ "i"
  | .cdata i => LJ.Foreign.display LJ.Numeric.showNum (.cdata i) s.heap
  | .int64 n u => toString n ++ if u then "ULL" else "LL"
  | .builtin x => if x.startsWith "FILE:" then "file" else if builtinId x > 0 then "function: builtin#" ++ toString (builtinId x) else "function: 0x000000000000"
  | v =>
    let n := (LJ.Strings.objectId v).getD 0
    let kind := if (tableOf s v).proxy then "userdata" else v.ty
    kind ++ ": 0x" ++ LJ.Numeric.zpad (String.ofList (Nat.toDigits 16 n)) 12

def showV (v : V) : M String := fun s => .done (disp s v) s
def number : V → Option Float
  | .num n => some n | .int64 n _ => some (Float.ofInt n)
  | .str x => match LJ.Numeric.parseNum x.trimAscii.toString with | some (.num n) => some n | _ => none
  | _ => none
def intOf (v : V) (dflt : Int := 0) : Int :=
  match number v with
  | none => dflt
  | some n => if n < 0 then -Int.ofNat (-n).toUInt64.toNat else Int.ofNat n.toUInt64.toNat
def natOf (v : V) (dflt := 0) : Nat := (intOf v dflt).toNat

def foreignOp (name : String) (args : Vs) : M Vs := do
  let s ← get
  match LJ.Foreign.lib LJ.Numeric.showNum (fun v => (tableOf s v).fields) name args s.heap with
  | .error e => err e name
  | .ok (r,h) => modify (fun t => {t with heap := h}); return r

abbrev Call := V → Vs → String → M Vs
abbrev Index := V → V → M V

end LJ.Core

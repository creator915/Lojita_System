import LuaVM.Types
import LuaVM.Number
import LuaVM.Chunk
namespace LuaVM.DumpBase
open LuaVM.Types LuaVM.Chunk

structure Local where
  name : String
  reg : Nat
  dbg : Nat
  captured : Bool := false
  toClose : Bool := false
  deriving Inhabited

structure Loop where
  base : Nat
  exits : List (Nat × List Nat) := []

structure Mark where
  name : String
  pos : Nat
  live : List Nat

structure LabelScope where
  base : Nat := 0
  marks : List Mark := []
  pending : List Mark := []

structure Transfer where
  pos : Nat
  dest : Nat
  level : Nat
  crossed : List Nat

structure Builder where
  p : Proto
  outer : List String
  locals : List Local := []
  used : Nat := 0
  line : Nat
  lastLine : Nat
  lines : Array Nat := #[]
  closeRet : Bool := false
  loops : List Loop := []
  labels : List LabelScope := [{}]
  transfers : List Transfer := []
  mayClose : List Nat := []
  depth : Nat := 0

abbrev C := StateT Builder (Except String)

def pc : C Nat := return (← get).p.code.size
def active : C Nat := return (← get).used
def atSource (l : Nat) : C Unit :=
  modify fun s => {s with line := l, lastLine := max l s.lastLine}

def touch (limit : Nat) : C Unit := do
  if limit > 255 then throw "function needs more than 255 registers"
  modify fun s => {s with p.maxStack := max s.p.maxStack limit}

def emit (w : Nat) : C Unit := do
  if w >= 4294967296 then throw "instruction operand out of range"
  modify fun s => {s with p.code := s.p.code.push w, lines := s.lines.push s.line}

def ins (o a b c : Nat) (k : Nat := 0) : C Unit := do
  if o >= 128 || a >= 256 || b >= 256 || c >= 256 || k >= 2 then
    throw "instruction operand out of range"
  emit (abc o a b c k)

def move (dst src : Nat) : C Unit := do
  touch (dst+1)
  if dst != src then ins 0 dst src 0

def patch (atPC w : Nat) : C Unit := do
  if atPC >= (← pc) then throw "invalid patch location"
  modify fun s => {s with p.code := s.p.code.setIfInBounds atPC w}

def jumpSlot : C Nat := do
  let pos ← pc
  emit 56
  return pos

def fixJump (pos dest : Nat) : C Unit := do
  let biased := Int.ofNat dest - Int.ofNat (pos+1) + 16777215
  if biased < 0 || biased >= 33554432 then throw "jump offset out of range"
  patch pos (56 + 128*biased.toNat)

def goToPC (pos : Nat) : C Unit := do fixJump (← jumpSlot) pos

def enterLocal (name : String) (start : Nat) (toClose := false) : C Unit := do
  let s ← get
  touch (s.used+1)
  modify fun t => {t with
    locals := ⟨name,s.used,s.p.locInfo.size,false,toClose⟩ :: s.locals
    used := s.used+1
    mayClose := if toClose then s.p.locInfo.size :: s.mayClose else s.mayClose
    closeRet := s.closeRet || toClose
    p.locInfo := s.p.locInfo.push (name,start,0)}

def closeFrom (n : Nat) : C Unit := do
  if (← get).locals.any (fun l => l.reg >= n && (l.captured || l.toClose)) then ins 54 n 0 0

def leave (n : Nat) (genClose := true) : C Unit := do
  let s ← get
  if genClose then closeFrom n
  let stop ← pc
  let mut locs := s.p.locInfo
  for l in s.locals do
    if l.reg >= n then
      let (nm,first,_) := locs[l.dbg]?.getD ("",0,0)
      locs := locs.setIfInBounds l.dbg (nm,first,stop)
  modify fun t => {t with used := n, locals := s.locals.filter (·.reg < n), p.locInfo := locs}

def startLabels : C Unit :=
  modify fun s => {s with labels := {base := s.used} :: s.labels}

def addMark (name : String) (isJump : Bool) : C Unit := do
  let s ← get
  let f :: fs := s.labels | throw "no label scope"
  let p ← if isJump then jumpSlot else pc
  let m : Mark := ⟨name,p,s.locals.map Local.dbg⟩
  if !isJump && f.marks.any (·.name == name) then throw ("duplicate label '" ++ name ++ "'")
  let f := if isJump then {f with pending := m :: f.pending} else {f with marks := m :: f.marks}
  modify fun t => {t with labels := f :: fs}

-- A goto searches the entire nearest block first, then its enclosing blocks.
-- Debug-local IDs (not names or recycled register numbers) identify lifetimes.
def finishLabels (trailing := true) : C Unit := do
  let s ← get
  let f :: fs := s.labels | throw "unbalanced label scope"
  let stop ← pc
  let mut unresolved := []
  for j in f.pending do
    if let some lab := f.marks.find? (·.name == j.name) then
      let live := if trailing && lab.pos==stop then lab.live.drop (lab.live.length-f.base) else lab.live
      let out := j.live.length-live.length
      if j.live.drop out != live then throw ("goto '" ++ j.name ++ "' enters the scope of a local")
      if out==0 then fixJump j.pos lab.pos
      else modify fun t => {t with transfers := ⟨j.pos,lab.pos,live.length,j.live.take out⟩ :: t.transfers}
    else unresolved := j :: unresolved
  match fs with
  | p::ps => modify fun t => {t with labels := {p with pending := unresolved ++ p.pending} :: ps}
  | [] =>
    if let j::_ := unresolved then throw ("no visible label '" ++ j.name ++ "'")
    modify fun t => {t with labels := []}

def inScope (act : C Unit) : C Unit := do
  let n ← active
  startLabels
  act
  finishLabels
  leave n

def lookupReg (x : String) : C (Option Nat) :=
  return ((← get).locals.find? (·.name == x)).map Local.reg

def capture (r : Nat) : C Unit := do
  let s ← get
  let some loc := s.locals.find? (·.reg == r) | throw "missing captured local"
  modify fun t => {t with
    closeRet := true
    mayClose := loc.dbg :: t.mayClose
    locals := t.locals.map fun l => if l.reg == r then {l with captured := true} else l}

-- The list of upvalue names records demand, including demands from descendants.
-- Immediate-parent descriptors are resolved once that ordered list is complete.
def upIndex (name : String) : C Nat := do
  let s ← get
  if let some i := s.p.upNames.findIdx? (· == name) then return i
  if !s.outer.contains name then throw ("unbound upvalue " ++ name)
  if s.p.upNames.size >= 255 then throw "too many upvalues"
  modify fun t => {t with p.upNames := t.p.upNames.push name}
  return s.p.upNames.size

inductive Ref where
  | reg (r : Nat)
  | up (u : Nat)
  | global (name : String)
  deriving Inhabited

def resolve (name : String) : C Ref := do
  if let some r ← lookupReg name then return .reg r
  if (← get).outer.contains name then return .up (← upIndex name)
  if name == "!pack" || name == "!setlist" then
    throw ("VM-internal operation has no ordinary global binding: " ++ name)
  return .global name

def sameK : Val → Val → Bool
  | .nan a, .nan b => a == b
  | .float x, .float y => x.toBits == y.toBits
  | .int x, .int y => x == y
  | .str x, .str y => x == y
  | .nil, .nil => true
  | .bool x, .bool y => x == y
  | _, _ => false

def kIndex (v : Val) : C Nat := do
  let s ← get
  if let some i := s.p.consts.findIdx? (sameK v) then return i
  if s.p.consts.size >= 131072 then throw "too many constants"
  modify fun t => {t with p.consts := t.p.consts.push v}
  return s.p.consts.size

def loadValue (r : Nat) (v : Val) : C Unit := do
  touch (r+1)
  match v with
  | .nil => ins 8 r 0 0
  | .bool b => ins (if b then 7 else 5) r 0 0
  | .int n =>
    if -65535 <= n && n <= 65536 then emit (abx 1 r (n+65535).toNat)
    else emit (abx 3 r (← kIndex v))
  | .float f =>
    if let some n := exactInt? f then
      if -65535 <= n && n <= 65536 && f.toBits != 9223372036854775808 then
        emit (abx 2 r (n+65535).toNat)
        return
    emit (abx 3 r (← kIndex v))
  | .nan _ | .str _ => emit (abx 3 r (← kIndex v))
  | _ => throw "nonliteral constant"

def number? (text : String) : Option Val :=
  if text.startsWith "!bits:" then (text.drop 6).toString.toNat?.map fun u => Val.fromBits u.toUInt64
  else (LuaVM.Number.parse text).orElse fun _ => text.toInt?.map Val.int

def imm? (n : Int) : Option Nat :=
  if -127 <= n && n <= 128 then some (n+127).toNat else none

def shortKey (name : String) : C (Option Nat) := do
  if name.length > 40 then return none
  let i ← kIndex (.str name)
  return if i < 256 then some i else none

def readEnv (r : Nat) : C Unit := do
  if let some u ← lookupReg "_ENV" then move r u
  else
    touch (r+1)
    ins 9 r (← upIndex "_ENV") 0

def getGlobalVar (name : String) (dst tmp : Nat) : C Unit := do
  touch (dst+1)
  if let some k ← shortKey name then
    if let some r ← lookupReg "_ENV" then ins 14 dst r k
    else ins 11 dst (← upIndex "_ENV") k
  else
    readEnv tmp
    loadValue (tmp+1) (.str name)
    ins 12 dst tmp (tmp+1)

def readRef (v : Ref) (dst tmp : Nat) : C Unit := do
  touch (dst+1)
  match v with
  | .reg r => move dst r
  | .up u => ins 9 dst u 0
  | .global nm => getGlobalVar nm dst tmp

structure Gen where
  expr : Node → Nat → Nat → C Unit
  stmt : Node → C Unit
  many : Node → Nat → Option Nat → Bool → C Unit

def direct? : Node → C (Option Nat)
  | .var name => lookupReg name
  | .one x => direct? x
  | _ => pure none

def operand (g : Gen) (x : Node) (base : Nat) : C (Nat × Nat) := do
  if let some r ← direct? x then return (r,base)
  g.expr x base base
  return (base,base+1)

def bodyWith (g : Gen) : Node → C Unit
  | .atLine l n => do atSource l; bodyWith g n
  | .block xs => xs.forM g.stmt
  | n => g.stmt n

def pushLoop (base : Nat) : C Unit :=
  modify fun s => {s with loops := ⟨base,[]⟩ :: s.loops}

def popLoop : C Unit := do
  let l::ls := (← get).loops | throw "unbalanced loop"
  let dest ← pc
  for (pos,ids) in l.exits do
    if ids.isEmpty then fixJump pos dest
    else modify fun s => {s with transfers := ⟨pos,dest,l.base,ids⟩ :: s.transfers}
  modify fun s => {s with loops := ls}

def breakLoop : C Unit := do
  let l::ls := (← get).loops | throw "break outside loop"
  let ids := ((← get).locals.filter (·.reg >= l.base)).map Local.dbg
  let j ← jumpSlot
  modify fun s => {s with loops := {l with exits := (j,ids) :: l.exits} :: ls}

def startFn (params : List String) (variadic : Bool) : C Unit := do
  for x in params do enterLocal x 0
  if variadic then ins 83 params.length 0 0
  modify fun s => {s with labels := [{base := s.used}]}

def mkBuilder (params : List String) (variadic : Bool) (source : String)
    (start depth : Nat) (outer : List String) : Builder :=
  {p := {params := params.length, flags := if variadic then 1 else 0,
         startLine := start, source}, outer, line := start, lastLine := start, depth}

def lineTable (start : Nat) (lines : Array Nat) : Array Nat × Array (Nat × Nat) := Id.run do
  let mut prev := start
  let mut info := #[]
  let mut abs := #[]
  let mut since := 0
  for l in lines do
    let d := Int.ofNat l - Int.ofNat prev
    if d < -127 || d > 127 || since >= 128 then
      abs := abs.push (info.size,l)
      info := info.push 128
      since := 0
    else
      info := info.push (d % 256).toNat
      since := since+1
    prev := l
  return (info,abs)

-- Direct jumps stay one instruction. Transfers leaving a captured or closing
-- local route through CLOSE before resuming at their lexical target.
def resolveTransfers : C Unit := do
  finishLabels
  let s ← get
  let (slow,fast) := s.transfers.partition fun tr => tr.crossed.any s.mayClose.contains
  for tr in fast do fixJump tr.pos tr.dest
  if !slow.isEmpty then
    let normal ← jumpSlot
    for tr in slow do
      fixJump tr.pos (← pc)
      ins 54 tr.level 0 0
      goToPC tr.dest
    fixJump normal (← pc)

def finalize (main : Bool := false) : C Proto := do
  resolveTransfers
  let s ← get
  atSource s.lastLine
  ins 71 s.used 1 0
  leave 0 false
  let p := (← get).p
  let c := if p.flags != 0 then p.params+1 else 0
  let k := if s.closeRet then 1 else 0
  let code := if c==0 && k==0 then p.code else p.code.map fun w =>
    let o := w%128
    if o >= 69 && o <= 72 then
      abc (if o==69 then 69 else 70) ((w/128)%256) ((w/65536)%256) c k
    else w
  let (info,abs) := lineTable p.startLine (← get).lines
  return {p with code, endLine := if main then 0 else s.lastLine, lineInfo := info, absInfo := abs}

def addChild (g : Gen) (args : List String) (variadic : Bool) (body : Node) (dst : Nat) : C Unit := do
  let s ← get
  if s.depth >= 199 then throw "too many nested functions"
  if s.p.subs.size >= 131072 then throw "too many nested prototypes"
  let outer := (s.locals.map Local.name) ++ s.outer
  let child := mkBuilder args variadic s.p.source s.line (s.depth+1) outer
  let act := do startFn args variadic; bodyWith g body; finalize
  let p ← match act.run child with
    | .error msg => throw msg
    | .ok (p,_) => pure p
  let mut ups := #[]
  for name in p.upNames do
    if let some r ← lookupReg name then
      capture r
      ups := ups.push {parentLocal := 1, index := r : UpDesc}
    else
      let u ← upIndex name
      ups := ups.push {index := u}
  modify fun t => {t with p.subs := t.p.subs.push {p with ups}, lastLine := max t.lastLine p.endLine}
  touch (dst+1)
  emit (abx 79 dst s.p.subs.size)

end LuaVM.DumpBase

import Tiny.Types
import Tiny.Options
import Tiny.Lex
import Tiny.Macros
namespace Tiny.Source
open Tiny.Types Tiny.Options Tiny.Lex Tiny.Macros

def backtrace (o : Opt) := o.has "-b" || o.flags.any (·.startsWith "-bt") ||
  (o.mode == "-run" && o.flags.any (·.startsWith "-g"))

-- The target ABI and command line are fed through the same directive engine as headers.
def preamble (o : Opt) (file : String) (asm : Bool) : List Line := Id.run do
  let mut extra : List String := []
  if asm then extra := extra ++ ["#define __ASSEMBLER__ 1"]
  if o.pp then extra := extra ++ ["#define __TCC_PP__ 1"]
  if o.mode == "-run" then extra := extra ++ ["#define __TCC_RUN__ 1"]
  if backtrace o then extra := extra ++ ["#define __TCC_BACKTRACE__ 1"]
  if o.has "-b" then extra := extra ++ ["#define __TCC_BCHECK__ 1"]
  if (o.flags.filter (fun f => f.endsWith "signed-char")).getLast?.any (fun f => f == "-funsigned-char" || f == "-fno-signed-char") then
    extra := extra ++ ["#define __CHAR_UNSIGNED__ 1"]
  if let some opt := (o.flags.filter (·.startsWith "-O")).getLast? then
    if opt != "-O0" then extra := extra ++ ["#define __OPTIMIZE__ 1"]
  if o.has "-pthread" then extra := extra ++ ["#define _REENTRANT 1"]
  let mut head := ["#define __TINYC__ 928","#define __x86_64__ 1","#define __x86_64 1","#define __amd64__ 1","#define __linux__ 1","#define __linux 1","#define __unix__ 1","#define __unix 1"] ++ extra ++ ["#define __SIZEOF_POINTER__ 8","#define __SIZEOF_LONG__ 8"]
  let mut base := head.length + 1
  if !asm then
    let c11 := o.has "-std=c11" || o.has "-std=gnu11"
    let hosted := if o.has "-nostdlib" then "0" else "1"
    let std := if c11 then "201112L" else "199901L"
    head := head ++ ["#define __STDC__ 1", "#define __STDC_HOSTED__ " ++ hosted, "#define __STDC_VERSION__ " ++ std] ++
      ["#define __SIZE_TYPE__ unsigned long","#define __PTRDIFF_TYPE__ long","#define __LP64__ 1","#define __INT64_TYPE__ long","#define __SIZEOF_INT__ 4","#define __INT_MAX__ 0x7fffffff","#define __LONG_MAX__ 0x7fffffffffffffffL","#define __SIZEOF_LONG_LONG__ 8","#define __LONG_LONG_MAX__ 0x7fffffffffffffffLL","#define __CHAR_BIT__ 8","#define __ORDER_LITTLE_ENDIAN__ 1234","#define __ORDER_BIG_ENDIAN__ 4321","#define __BYTE_ORDER__ __ORDER_LITTLE_ENDIAN__","#define __WCHAR_TYPE__ int","#define __WINT_TYPE__ unsigned int"]
    head := head ++ (if c11 then ["","#define __STDC_NO_ATOMICS__ 1","#define __STDC_NO_COMPLEX__ 1",
      "#define __STDC_NO_THREADS__ 1","#define __STDC_UTF_16__ 1","#define __STDC_UTF_32__ 1",""] else List.replicate 7 "") ++
      ["#define __UINTPTR_TYPE__ unsigned __PTRDIFF_TYPE__","#define __INTPTR_TYPE__ __PTRDIFF_TYPE__","#define __INT32_TYPE__ int","#define __REDIRECT(name,proto,alias) name proto __asm__(#alias)","#define __REDIRECT_NTH(name,proto,alias) name proto __asm__(#alias)__THROW","#define __REDIRECT_NTHNL(name,proto,alias) name proto __asm__(#alias)__THROWNL","#define __PRETTY_FUNCTION__ __FUNCTION__","#define __has_builtin(x) 0","#define __has_feature(x) 0","#define __has_attribute(x) 0","#define _Nonnull","#define _Nullable","#define _Nullable_result","#define _Null_unspecified"]
    base := 162 + extra.length
  let last := ["#define __BASE_FILE__ " ++ quote file] ++ o.defines ++ o.force.map (fun s => "#include " ++ quote s)
  let part := fun (n : Nat) (ss : List String) => ss.zipIdx.filterMap fun (s,i) =>
    if s == "" then none else some (Line.mk (n+i) s "")
  return part 1 head ++ part base last

structure Branch where
  live : Bool
  taken : Bool
  isElse : Bool := false
  deriving Inhabited

structure Frame where
  path : String
  name : String
  todo : List Line
  context : String := ""
  offset : Int := 0
  eof : Nat := 0
  retLine : Nat := 1
  cond : List Branch := []
  search : Nat := 0
  deriving Inhabited

def Frame.active (f : Frame) := f.cond.all (·.live)
def Frame.position (f : Frame) (n : Nat) := (Int.ofNat n + f.offset).toNat
def Frame.loc (f : Frame) (n : Nat) : Loc := ⟨f.name, f.position n, "", f.context⟩

def frame (file src : String) : Frame :=
  {path := file, name := file, todo := lines src, eof := (src.splitOn "\n").length - 1}

structure State where
  opts : Opt
  top : Frame
  outer : List Frame := []
  asm : Bool
  dt : String × String
  env : Env := []
  count : Nat := 0
  seen : List (String × String) := []
  cache : List (String × Option String) := []
  deps : List String := []
  testIter : Nat := 0
  testSeen : Nat := 0
  testName : String := ""
  source : List Loc := []
  pp : List String := []
  next : Nat := 1
  result : Result := {}
  deriving Inhabited

def State.onlyDefs (s : State) := s.opts.has "-dM"
def State.printDefs (s : State) := s.onlyDefs || s.opts.has "-dD"
def State.hideLoc (s : State) := s.onlyDefs || (s.opts.flags.filter (·.startsWith "-P")).getLast? == some "-P"

def State.emit (s : State) (line : String) : State :=
  if s.opts.pp then {s with pp := line :: s.pp} else s

def State.traceFile (s : State) (msg : String) : State :=
  if s.opts.pp && (s.opts.output == "" || s.opts.output == "-") then s.emit msg
  else {s with result := s.result.join {out := msg}}

def State.marker (s : State) (file : String) (line : Nat) (which := "") : State :=
  if !s.opts.pp || s.hideLoc then s else
  let alt := s.opts.has "-P1"
  let msg := (if alt then "#line " else "# ") ++ toString line ++ " " ++ quote file ++
    (if alt then "" else which) ++ "\n"
  {(s.emit msg) with next := line}

def State.align (s : State) (line : Nat) : State :=
  if !s.opts.pp || s.hideLoc || s.next >= line then s
  else if line - s.next > 7 then s.marker s.top.name line
  else {s.emit (String.ofList (List.replicate (line-s.next) '\n')) with next := line}

def State.output (s : State) (line : Nat) (msg : String) : State :=
  if !s.opts.pp || msg.isEmpty then s else
  {(s.align line).emit (msg ++ "\n") with next := line+1}

def State.diagnose (s : State) (l : Loc) (msg : String) (warn := false) : State :=
  if warn && s.opts.has "-w" then s else
  let fatal := !warn || s.opts.has "-Werror"
  let diag := l.msg ((if fatal then "error: " else "warning: ") ++ msg)
  let r := s.result.join {err := diag, rc := if fatal then 1 else 0}
  let s := if s.opts.output.isEmpty || s.opts.output == "-" then s.emit "\n" else s
  {s with result := r}

def start (o : Opt) (file src : String) (asm : Bool) : State :=
  let f := frame file src
  let cmd := "<command line>"
  let g : Frame := {path := cmd, name := cmd, todo := preamble o file asm, context := "In file included from " ++ file ++ ":0:\n"}
  let s : State := {opts := o, top := g, outer := [f], asm, dt := dateTime o.epoch, deps := [file]}
  (s.marker file 1).marker cmd 1 " 1"

def guardName (ls : List Line) : Option String := do
  let a::b::_ := ls | none
  let last ← ls.getLast?
  if !(trim last.src).startsWith "#endif" then none else
  let ["#","ifndef",name] := nonspace (lex a.src) | none
  if (nonspace (lex b.src)).take 3 == ["#","define",name] then some name else none

def dirName (file : String) := String.intercalate "/" (file.splitOn "/").dropLast

structure Found where
  name : String
  contents : String
  sys : Bool
  search : Nat

def fileName (ts : Tokens) : Option (String × Bool) := do
  let x :: xs := nonspace ts | none
  if x == "<" && xs.contains ">" then some (String.join (xs.takeWhile (· != ">")),true)
  else if x.startsWith "\"" && x.endsWith "\"" then some (((x.drop 1).dropEnd 1).toString,false)
  else none

-- An unobserved path requests a single read. Misses are cached too.
def candidates (s : State) (name : String) (angles after : Bool) : List (String × Nat) := Id.run do
  let mut paths := []
  let localDir := dirName s.top.path
  let sys := s.opts.sysInc
  let search := localDir :: (s.opts.inc ++ sys)
  for (dir,i) in search.zipIdx do
    if name.startsWith "/" then
      if i > 0 then break
    else if (angles && i == 0) || (after && i < s.top.search) then continue
    let dir := dir.replace "{B}" s.opts.home
    let full := if name.startsWith "/" || dir.isEmpty then name else dir ++ "/" ++ name
    paths := (full,i)::paths
  return paths.reverse

def State.indent (s : State) : String := String.ofList (List.replicate s.outer.length ' ')

def lookup (s : State) (name : String) (angles after : Bool) : Except String (Option Found) := do
  for (full,i) in candidates s name angles after do
    let some cached := s.cache.lookup full | throw full
    if let some src := cached then return some ⟨full,src,i > s.opts.inc.length,i+1⟩
  return none

def push (s : State) (l : Loc) (f : Found) : State := Id.run do
  if s.outer.length >= 32 then return s.diagnose l "#include recursion too deep"
  if let some g := s.seen.lookup f.name then
    if g == "" || defined s.env g then
      return if s.opts.v >= 2 then s.traceFile ("=> " ++ s.indent ++ f.name ++ "\n") else s
  let child := frame f.name f.contents
  let context := l.context ++ "In file included from " ++ l.file ++ ":" ++ toString l.line ++ ":\n"
  let child := {child with context, search := f.search}
  let seen := match guardName child.todo with
    | none => s.seen
    | some g => (f.name,g) :: s.seen
  let deps := if (f.sys && s.opts.deps.startsWith "-MM") || s.deps.contains f.name then s.deps else s.deps ++ [f.name]
  let s := if s.opts.v >= 2 then s.traceFile ("-> " ++ s.indent ++ f.name ++ "\n") else s
  let s := (s.align (l.line+1)).marker f.name 1 " 1"
  return {s with top := child, outer := {s.top with retLine := l.line+1} :: s.outer, seen, deps}

end Tiny.Source

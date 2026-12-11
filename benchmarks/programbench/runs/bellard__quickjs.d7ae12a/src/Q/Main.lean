import Q.Core
import Q.Value
import Q.Scope
import Q.Access
import Q.Async
import Q.Engine
import Q.Repl
import Q.Host
import Q.Cli
import Q.Lex
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
namespace Q.Main
open Q.Core Q.Value Q.Scope Q.Engine

def detect (file src : String) (mode : String) : Bool :=
  if mode != "" then mode == "module" else
  let ts := Q.Lex.lex src
  file.endsWith ".mjs" || (List.range ts.size).any fun i =>
    let t := ts[i]?.getD {}
    t.op == "export" || (t.op == "import" && (ts[i+1]?.getD {}).op != "(")

def runFile (file : String) : M Unit := do
  let src ← readSource file
  discard (runSource engine.ev file src (detect file src (← get).opts.mode))

def execute (o : Options) : M Unit := do
  let budget := o.memory.getD 1000000
  if budget > 0 && budget < 86000 then
    emit "qjs: cannot allocate JS context\n" true
    throw (.stop 2)
  if o.quit then return
  if budget > 0 && budget < 96000 then
    emit "null\n" true
    throw (.stop 1)
  Q.Access.initGlobals
  for path in o.includes do discard (runSource engine.ev path (← readSource path))
  if let some src := o.expr then
    if o.stack > 0 && o.stack < 1500 then syntaxFail "SyntaxError" "stack overflow" "    at <cmdline>:1:1\n"
    discard (runSource engine.ev "<cmdline>" src (o.mode == "module"))
  else if let file :: _ := o.args then runFile file
  Q.Async.drain engine.call
  if o.interactive || (o.expr.isNone && o.args.isEmpty) then Q.Repl.run
  if !o.noReject then
    for p in (← get).rejected do
      emit ("Possibly unhandled promise rejection: " ++ (← inspect (← obj p).data true) ++ "\n") true
    if !(← get).rejected.isEmpty then throw (.stop 1)

def dumpUsage : M Unit := do
  let s ← get
  let limit := (s.opts.memory.map toString).getD "-1"
  let live := s.heap.toList.drop 1
  let arrays := live.filter (·.kind == "Array")
  let slots := live.foldl (fun n o => n + o.elems.size) 0
  let props := live.foldl (fun n o => n + o.props.length) 0
  let strings := live.flatMap (fun o => o.props.map Prod.fst)
  let atoms := strings.eraseDups
  let bytes := atoms.foldl (fun n a => n + a.utf8ByteSize + 1) 0
  let source := s.files.foldl (fun n f => n + f.2.utf8ByteSize) 0
  let used := live.length*72 + atoms.length*16 + bytes + (props+slots)*16 + source
  let pad := fun (n : Nat) => String.ofList (List.replicate n ' ')
  let row := fun (label : String) (n size : Nat) =>
    let count := toString n
    let sz := toString size
    label ++ pad (29-label.length-count.length) ++ count ++ pad (9-sz.length) ++ sz ++ "\n"
  emit ("QuickJS memory usage -- 2025-09-13 version, 64-bit, malloc limit: " ++ limit ++ "\n\n")
  emit "JSObject classes\n"
  for k in (live.map Obj.kind).eraseDups do
    let n := toString (live.filter (·.kind == k)).length
    emit (pad (7-n.length) ++ n ++ "   " ++ k ++ "\n")
  emit "\nNAME                    COUNT     SIZE\n"
  emit (row "memory used" (live.length + props + atoms.length) used)
  emit (row "atoms" atoms.length (bytes + atoms.length*16))
  emit (row "objects" live.length (live.length*72))
  emit (row "  properties" props (props*16))
  emit (row "source files" s.files.length source)
  emit (row "arrays" arrays.length (arrays.length*72))
  emit (row "  elements" slots (slots*16))

def top (opts : Options) : M Unit := do
  try
    execute opts
    if opts.dump then dumpUsage
  catch
    | .exc x st =>
      setStack x st
      emit ((← inspect x true) ++ "\n") true
      throw (.stop 1)
    | e => throw e

def run (argv : List String) (vm : VM) : Action ⊕ Output :=
  match Q.Cli.parse argv with
  | .error o => .inr o
  | .ok opts =>
    match (top opts).run {vm with opts} with
    | .ok _ s => .inr s.output
    | .error (.request op) _ => .inl op
    | .error (.stop n) s => .inr {s.output with code := n}
    | .error _ s => .inr {s.output with code := 1}

def app := Q.Host.entry run

end Q.Main

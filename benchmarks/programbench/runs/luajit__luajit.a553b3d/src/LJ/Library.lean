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
import LJ.Ops
import LJ.Eval
import LJ.SystemIO
import LJ.Tables
import LJ.Runner
import LJ.Inspect
import LJ.Env
import LJ.Setup
import LJ.Buffer
import LJ.Dump
import LJ.Load
namespace LJ.Library
open LojitaCtx.Posix LJ.Types LJ.Core LJ.Ops LJ.Eval LJ.SystemIO LJ.Setup LJ.Load

def printValues (call : Call) (args : Vs) : M Unit := do
  let tostring ← glob "tostring"
  let mut line := ""
  for (v,i) in args.zipIdx do
    if i > 0 then line := line.push '\t'
    if tostring == .builtin "tostring" then
      line := line ++ (← asString call v)
    else
      let w := arg (← call tostring [v] "tostring")
      if w.ty != "string" && w.ty != "number" then err "'tostring' must return a string to 'print'" "print"
      line := line ++ (← showV w)
  writeStr 1 (line.push '\n')

def fromResult (name : String) (r : Result) : M Vs := do
  match r with
  | .ok vs => return vs
  | .error e => err e ((name.splitOn ".").getLast?.getD name)

def stringLib (call : Call) (name : String) (args : Vs) : M Vs := do
  if name.startsWith "iter:" then
    let i := (name.drop 5).toString.toNat?.getD 0
    let some (vs::rest) := (← get).iters[i]? | return []
    modify fun s => {s with iters := s.iters.set! i rest}
    return vs
  let repl := arg args 2
  if name == "string.gmatch" || (name == "string.gsub" && (repl.ty == "function" || repl.ty == "table")) then
    let s ← showV (arg args)
    let pat ← showV (arg args 1)
    if name == "string.gmatch" then
      match LJ.Strings.gmatches s pat with
      | .error e => err e "gmatch"
      | .ok hits =>
        let i := (← get).iters.size
        modify fun t => {t with iters := t.iters.push (hits.map (·.2.2))}
        return [.builtin ("iter:" ++ toString i)]
    match LJ.Strings.matches s pat with
    | .error e => err e "gsub"
    | .ok all =>
      let hits := all.take (natOf (arg args 3) (s.length+1))
      let chars := s.toList.toArray
      let mut last := 0
      let mut out := ""
      for (i,j,caps) in hits do
        out := out ++ String.ofList (chars.extract last i).toList
        let r ← if repl.ty == "table" then access call repl (arg caps)
                 else do pure (arg (← call repl caps "?"))
        if !r.truth then out := out ++ String.ofList (chars.extract i j).toList
        else if r.ty == "string" || r.ty == "number" then out := out ++ (← showV r)
        else err ("invalid replacement value (a " ++ ty r ++ ")") "gsub"
        last := j
      return [.str (out ++ String.ofList (chars.extract last chars.size).toList),.nat hits.length]
  fromResult name (LJ.Strings.lib LJ.Numeric.showNum LJ.Numeric.formatNum name args)

def protect (call : Call) (xp : Bool) (args : Vs) : M Vs := do
  let fn := arg args
  try
    let supplied := args.drop (if xp then 2 else 1)
    if (fn == .builtin "jit.on" || fn == .builtin "jit.off") && arg supplied == .bool true then
      err "bad argument #1 to '?' (function expected, got boolean)" "?"
    let vs ← call fn supplied "?"
    return .bool true :: vs
  catch e =>
    match e with
    | .error v bt =>
      let mut value := v
      if let .builtin n := fn then
        if let .str msg := v then
          let loc := (← get).frame.loc ++ ": "
          let short := (n.splitOn ".").getLast?.getD n
          let m := if msg.startsWith loc then (msg.drop loc.length).toString else msg
          value := .str (if m.startsWith "bad argument" then m.replace (" to '" ++ short ++ "'") " to '?'" else m)
      if xp then
        if arg args 1 == .builtin "debug.traceback" then
          if let .str msg := value then
            let caller := (← get).frame.trace
            let mut stack := bt.replace caller ("\n\t[C]: in function 'xpcall'" ++ caller)
            if let .func i := fn then
              let cl := (← get).funcs[i]!
              let loc := shortName cl.source ++ ":" ++ toString cl.start
              stack := stack.replace "in function '?'" ("in function <" ++ loc ++ ">")
            return [.bool false,.str (msg ++ "\n" ++ stack)]
        try
          let out ← call (arg args 1) [value] "?"
          return [.bool false,arg out]
        catch _ => return [.bool false,.str "error in error handling"]
      return [.bool false,value]
    | _ => throw e

def builtinBase (call : Call) (name : String) (args : Vs) : M Vs := do
  let a := arg args
  let b := arg args 1
  if args.isEmpty && ["assert","type","tostring","tonumber","pcall"].contains name then
    err ("bad argument #1 to '" ++ name ++ "' (value expected)") name
  match name with
  | "print" => printValues call args; return []
  | "assert" =>
    if a.truth then return args
    if b == .nil then err "assertion failed!" "assert"
    else if b.ty == "string" || b.ty == "number" then err (← showV b) "assert"
    else throw (Fault.error b (trace (← get) "assert"))
  | "error" =>
    if let .str msg := a then err msg "error" (natOf b 1)
    else throw (Fault.error a (trace (← get) "error"))
  | "pcall" | "xpcall" => protect call (name == "xpcall") args
  | "type" =>
    if (tableOf (← get) a).proxy then return [.str "userdata"]
    if a.ty == "table" && (← metaField a "__buffer").truth then return [.str "userdata"]
    if a.ty == "cdata" && (← showV a).startsWith "userdata:" then return [.str "userdata"]
    if let .builtin n := a then
      if n.startsWith "ffi.C." then return [.str "cdata"]
      if n.startsWith "proto:" then return [.str "proto"]
    return [.str (ty a)]
  | "tostring" => return [.str (← asString call a)]
  | "tonumber" => return [← tonumber a (natOf b 10)]
  | "collectgarbage" =>
    match asStr a "collect" with
    | "isrunning" => return [.bool (← get).gc]
    | "stop" | "restart" =>
      modify fun s => {s with gc := a == .str "restart"}
      return [.nat 0]
    | "count" => return [.num (40 + (Float.ofNat (← get).cells.size)/64)]
    | "step" => return [.bool true]
    | "setpause" =>
      let old := (← get).gcPause
      modify fun s => {s with gcPause := natOf b}
      return [.nat old]
    | "setstepmul" =>
      let old := (← get).gcStep
      modify fun s => {s with gcStep := natOf b}
      return [.nat old]
    | "collect" => return [.nat 0]
    | other => err ("bad argument #1 to 'collectgarbage' (invalid option '" ++ other ++ "')") name
  | "gcinfo" => return [.nat 40]
  | "newproxy" =>
    if a.truth && a != .bool true && !(tableOf (← get) a).proxy then
      err "bad argument #1 to 'newproxy' (boolean or proxy expected)" "newproxy"
    let mt ← if a == .bool true then newTable else metaTable a
    return [← newTable {mt,proxy := true}]
  | _ => LJ.Tables.lib call name args

def builtin (call : Call) (name : String) (args : Vs) : M Vs := do
  if name.startsWith "io." || name.startsWith "file." then return ← LJ.SystemIO.lib name args
  if name.startsWith "os." || name.startsWith "math.random" then return ← LJ.Env.lib name args
  if name.startsWith "bit." || name.startsWith "math." then
    let h := (← get).heap
    let vs := args.map fun v =>
      match LJ.Foreign.lookup v h with
      | some o =>
        if o.ctor || LJ.Foreign.aggregate o.ty then v
        else if name.startsWith "bit." then i64 (LJ.Foreign.integer h v) false
        else LJ.Foreign.scalar v h
      | none => v
    return ← fromResult name (LJ.Numeric.lib name vs)
  if name.startsWith "coroutine." || name.startsWith "wrap:" then return ← LJ.Runner.coro name args
  if name == "ffi.metatype" then
    let vs ← foreignOp name args
    if let some o := LJ.Foreign.lookup (arg vs) (← get).heap then
      modify fun s => {s with cmeta := (o.ty.name,arg args 1)::s.cmeta}
    return vs
  if name == "ffi.C.puts" || name == "ffi.C.printf" || name == "ffi.C.putchar" then
    let mut msg := ""
    if name == "ffi.C.printf" then
      msg := asStr (arg (← stringLib call "string.format" args))
    else if name == "ffi.C.puts" then
      msg := strBytes (LJ.Foreign.readBytes (← get).heap (arg args)) ++ "\n"
    else msg := String.singleton (Char.ofNat (natOf (arg args) % 256))
    writeStr 1 msg
    return [if name == "ffi.C.putchar" then arg args else .nat msg.length]
  if name.startsWith "ffi." then return ← foreignOp name args
  if name.startsWith "debug." || name.startsWith "jit.util." || name.startsWith "jit.profile." ||
      name == "getfenv" || name == "setfenv" then return ← LJ.Inspect.lib name args
  if name.startsWith "jit." then return ← jitLib call name args
  if ["load","loadfile","dofile","loadstring","string.dump"].contains name then return ← loadLib call name args
  if name.startsWith "string.buffer." || name.startsWith "buffer." then return ← LJ.Buffer.lib name args
  if name.startsWith "string." || name.startsWith "iter:" then return ← stringLib call name args
  if name.startsWith "open:" || name.startsWith "package." || name == "require" || name == "module" then
    return ← packageLib call name args
  builtinBase call name args

def applyFn : Call := callFn builtin

end LJ.Library

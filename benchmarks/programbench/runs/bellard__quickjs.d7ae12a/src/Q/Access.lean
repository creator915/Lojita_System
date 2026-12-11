import Q.Core
import Q.Value
import Q.Scope
import Q.Arrays
import Q.Modern
import Q.Typed
import Q.Lib
import Q.Strings
import Q.DateMath
namespace Q.Access
open Q.Core Q.Value Q.Scope

def errors := ["Error","TypeError","RangeError","ReferenceError","SyntaxError","URIError","EvalError","AggregateError","InternalError"]
def colls := ["Set","Map","WeakSet","WeakMap"]
def bufs := ["ArrayBuffer","SharedArrayBuffer","DataView"]
def typed (k : String) := Q.Typed.types.contains k || bufs.contains k
def globals := [
  "Error","EvalError","RangeError","ReferenceError","SyntaxError","TypeError","URIError","InternalError","AggregateError",
  "Array","Object","Function","Iterator","parseInt","parseFloat","isNaN","isFinite","decodeURI","decodeURIComponent",
  "encodeURI","encodeURIComponent","escape","unescape","Infinity","NaN","undefined","eval","Number","Boolean","String",
  "Math","Reflect","Symbol","globalThis","BigInt","Date","RegExp","JSON","Proxy","Map","Set","WeakMap","WeakSet",
  "ArrayBuffer","SharedArrayBuffer","Uint8ClampedArray","Int8Array","Uint8Array","Int16Array","Uint16Array","Int32Array",
  "Uint32Array","BigInt64Array","BigUint64Array","Float16Array","Float32Array","Float64Array","DataView","Atomics",
  "Promise","WeakRef","FinalizationRegistry"]

def container (name : String) (keys : List String) : M Val :=
  alloc {kind := name,props := keys.map fun k => (k,.native (name ++ "." ++ k)),hidden := keys}

def initGlobals : M Unit := do
  let opts := (← get).opts
  let console ← objectV [("log",.native "console.log")]
  let perf ← objectV [("now",.native "performance.now")]
  let argv ← arrayV (opts.args.map Val.str)
  let mathKeys := "min max abs floor ceil round sqrt acos asin atan atan2 cos exp log pow sin tan trunc sign cosh sinh tanh acosh asinh atanh expm1 log1p log2 log10 cbrt hypot random f16round fround imul clz32 sumPrecise E LN10 LN2 LOG2E LOG10E PI SQRT1_2 SQRT2".splitOn " "
  let math ← alloc {kind := "Math",props := mathKeys.map (fun k => (k,(Q.DateMath.mathProps.lookup k).getD (.native ("Math." ++ k)))),hidden := mathKeys}
  let reflect ← container "Reflect" ["apply","construct","defineProperty","deleteProperty","get","getOwnPropertyDescriptor","getPrototypeOf","has","isExtensible","ownKeys","preventExtensions","set","setPrototypeOf"]
  let atomics ← container "Atomics" Q.Modern.atomicMethods
  let json ← alloc {props := [("parse",.native "JSON.parse"),("stringify",.native "JSON.stringify")],hidden := ["parse","stringify"]}
  let special := [("globalThis",Val.ref 1),("Infinity",.num inf),("NaN",.num nan),("undefined",.undef),
    ("Math",math),("JSON",json),("Reflect",reflect),("Atomics",atomics)]
  let js := globals.map fun k => (k,(special.lookup k).getD (.native k))
  let ps := js ++ [("console",console),("performance",perf),("scriptArgs",argv),("print",.native "print"),("__loadScript",.native "__loadScript")]
  changeObj (.ref 1) fun o => {o with props := ps,hidden := js.map Prod.fst}
  if opts.std then
    for name in ["std","os"] do
      let x ← Q.Lib.initLib name
      put (.ref 1) name x
      modify fun s => {s with modules := (name,x)::s.modules}

def methods (k : String) : List String :=
  if k == "Function" then ["call","apply","bind","toString"]
  else if k == "Array" then Q.Arrays.methods
  else if k == "String" then Q.Strings.methods
  else if k == "File" then Q.Lib.fileMethods
  else if k == "Date" then Q.DateMath.dateMethods
  else if k == "RegExp" then ["exec","test","toString"]
  else if k == "Number" then ["toString","toFixed","toExponential","toPrecision","toLocaleString","valueOf"]
  else if ["Boolean","BigInt","Symbol"].contains k then ["toString","valueOf","toLocaleString"]
  else if k == "Promise" then ["then","catch","finally"]
  else if k == "Iterator" then ["next","return","toArray","map","filter","take","drop","reduce","forEach"]
  else if k == "Error" then ["toString"]
  else if colls.contains k then Q.Arrays.collMethods k ++ (if k == "Set" then Q.Modern.setMethods else if k.endsWith "Map" then Q.Modern.mapMethods else [])
  else []

def objectMethods := ["toString","toLocaleString","valueOf","hasOwnProperty","isPrototypeOf","propertyIsEnumerable","__defineGetter__","__defineSetter__"]
def statics (k : String) : List String :=
  if k == "Array" || Q.Typed.types.contains k then ["from","of"] ++ if k == "Array" then ["isArray"] else []
  else if k == "ArrayBuffer" then ["isView"]
  else if k == "String" then ["fromCodePoint","fromCharCode","raw"]
  else if k == "Symbol" then ["for","keyFor"]
  else if k == "BigInt" then ["asIntN","asUintN"]
  else if k == "RegExp" then ["escape"]
  else if k == "Map" then ["groupBy"]
  else if k == "Date" then ["now","parse","UTC"]
  else if k == "Number" then ["isFinite","isInteger","isNaN","isSafeInteger","parseFloat","parseInt"]
  else if k == "Promise" then ["resolve","reject","all","allSettled","race","any","withResolvers","try"]
  else if k == "Object" then ["keys","values","entries","assign","is","fromEntries","freeze","seal","create","defineProperty",
    "defineProperties","getOwnPropertyDescriptor","getOwnPropertyDescriptors","getOwnPropertyNames","getOwnPropertySymbols",
    "getPrototypeOf","setPrototypeOf","hasOwn","isExtensible","isFrozen","isSealed","preventExtensions","groupBy"]
  else if k == "Reflect" then ["get","set","has","apply","construct","defineProperty","deleteProperty","getOwnPropertyDescriptor",
    "getPrototypeOf","isExtensible","ownKeys","preventExtensions","setPrototypeOf"]
  else if k == "Iterator" then ["from"] else []

def protoMember (kind key : String) : Val :=
  if (methods kind).contains key then .native (kind ++ "." ++ key)
  else if key == "constructor" then .native (if ["Object","global","Module"].contains kind then "Object" else kind)
  else if objectMethods.contains key then .native ("Object." ++ key)
  else if key == "__proto__" then .native (kind ++ ".prototype")
  else .undef

def staticMember (name k : String) : M Val := do
  if name.endsWith ".prototype" then return protoMember (name.dropEnd 10).toString k
  if k == "prototype" then return .native (name ++ ".prototype")
  if k == "name" then return .str (← fname (.native name))
  if k == "length" then return natV (if ["print","console.log","Date.now"].contains name then 0 else 1)
  if (statics name).contains k then return .native (name ++ "." ++ k)
  if name == "Symbol" && ["iterator","asyncIterator","match","replace","split","search","toStringTag","species",
      "toPrimitive","hasInstance","isConcatSpreadable","matchAll","unscopables"].contains k then return .sym ("Symbol." ++ k)
  if name == "Number" then
    let nums := [("EPSILON",Float.ofBits 0x3cb0000000000000),("NaN",nan),("POSITIVE_INFINITY",inf),
      ("NEGATIVE_INFINITY",-inf),("MAX_SAFE_INTEGER",Float.ofNat 9007199254740991),("MIN_SAFE_INTEGER",-Float.ofNat 9007199254740991),
      ("MAX_VALUE",Float.ofBits 0x7fefffffffffffff),("MIN_VALUE",Float.ofBits 1)]
    if let some n := nums.lookup k then return .num n
  if k == "BYTES_PER_ELEMENT" && Q.Typed.types.contains name then
    return natV (if name.contains "64" then 8 else if name.contains "32" then 4 else if name.contains "16" then 2 else 1)
  if name == "import" && k == "meta" then
    let s ← get
    if s.frame.file == "<cmdline>" then return ← objectV []
    let url := if s.frame.file.startsWith "/" then s.frame.file else s.cwd ++ "/" ++ s.frame.file
    return ← objectV [("url",.str ("file://" ++ url)),("main",.bool (s.opts.args.head? == some s.frame.file))]
  return protoMember "Function" k

def iterable (v : Val) : M (List Val) := do
  if Q.Typed.types.contains (← kindOf v) then Q.Typed.vals v else items v

def getProp (call : Call) (v : Val) (k : String) : M Val := do
  if v.nil then typeErr ("cannot read property '" ++ k ++ "' of " ++ (← str v))
  if let .native name := v then return ← staticMember name k
  if let .sym s := v then
    if k == "description" then return .str (symDesc s)
  let kind ← kindOf v
  if kind == "Proxy" then
    let o ← obj v
    let handler := arg o.extra
    let f ← field handler "get"
    if !f.isU then return ← call f handler [o.data,.str k,v] false
    return ← field o.data k
  if typed kind then
    let x ← Q.Typed.getProp v k
    if !x.isU then return x
  if v.isRef then
    let g ← field v ("@get:" ++ k)
    if !g.isU then return ← call g v [] false
  let x ← field v k
  if !x.isU then return x
  if v.isRef then
    let o ← obj v
    if equal o.proto .null || (o.props.lookup k).isSome then return .undef
  if k == "@sym:Symbol.iterator" then
    if kind == "String" then return .native "String.iterator"
    if kind == "Map" then return .native "Map.entries"
    if kind == "Set" then return .native "Set.values"
    if kind == "Array" || kind == "Iterator" || typed kind then return .native "Array.values"
  return protoMember kind k

def writeProp (call : Call) (v : Val) (k : String) (x : Val) : M Unit := do
  if v.nil then typeErr ("cannot set property '" ++ k ++ "' of " ++ (← str v))
  if !v.isRef then return
  let o ← obj v
  if o.kind == "Proxy" then
    let handler := arg o.extra
    let f ← field handler "set"
    if !f.isU then discard (call f handler [o.data,.str k,x,v] false); return
    return ← setField o.data k x
  if typed o.kind && (idx k).isSome then return ← Q.Typed.setProp v k x
  let setter ← field v ("@set:" ++ k)
  if !setter.isU then discard (call setter v [x] false); return
  if truth (property o "@frozen") || o.consts.contains k then
    if (← get).strict then typeErr ("'" ++ k ++ "' is read-only")
    return
  inferName x k
  setField v k x

def removeProp (v : Val) (k : String) : M Val := do
  if v.isRef then
    if let some i := idx k then changeObj v fun o => {o with elems := o.elems.setIfInBounds i (.native "#hole")}
    changeObj v fun o => {o with props := o.props.filter (·.1 != k)}
  return .bool true

def instanceOf (v f : Val) : M Bool := do
  let o ← obj v
  if let .native name := f then
    if name == "Object" then return v.isRef || (← callable v)
    if name == "Function" then return ← callable v
    if !v.isRef then return false
    if o.kind == "Error" && name.endsWith "Error" then return name == "Error" || rawStr (property o "name") == name
    return o.kind == name
  if !(← callable f) then typeErr "invalid 'instanceof' right operand"
  let proto ← field f "prototype"
  let mut p := o.proto
  for _ in [:80] do
    if p.nil then break
    if equal p proto then return true
    p := (← obj p).proto
  return false

end Q.Access

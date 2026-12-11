import Q.Core
namespace Q.Cli
open Q.Core

private def usage : String := String.intercalate "\n" [
  "QuickJS version 2025-09-13",
  "usage: qjs [options] [file [args]]",
  "-h  --help         list options",
  "-e  --eval EXPR    evaluate EXPR",
  "-i  --interactive  go to interactive mode",
  "-m  --module       load as ES6 module (default=autodetect)",
  "    --script       load as ES6 script (default=autodetect)",
  "    --strict       force strict mode",
  "-I  --include file include an additional file",
  "    --std          make 'std' and 'os' available to the loaded script",
  "-T  --trace        trace memory allocation",
  "-d  --dump         dump the memory usage stats",
  "    --memory-limit n  limit the memory usage to 'n' bytes (SI suffixes allowed)",
  "    --stack-size n    limit the stack size to 'n' bytes (SI suffixes allowed)",
  "    --no-unhandled-rejection  ignore unhandled promise rejections",
  "-s                    strip all the debug info",
  "    --strip-source    strip the source code",
  "-q  --quit         just instantiate the interpreter and quit",
  ""]

private def failure (msg : String) (code := 1) : Output :=
  { err := if msg.startsWith "expecting " then msg else msg ++ "\n", code }

private def multiplier (suffix : String) : Except Output Nat :=
  match suffix with
  | "" | "B" => .ok 1
  | "k" | "K" | "kB" | "KB" => .ok 1000
  | "M" | "MB" => .ok 1000000
  | "G" | "GB" => .ok 1000000000
  | "T" | "TB" => .ok 1000000000000
  | "Ki" | "KiB" => .ok 1024
  | "Mi" | "MiB" => .ok 1048576
  | "Gi" | "GiB" => .ok 1073741824
  | "Ti" | "TiB" => .ok 1099511627776
  | _ => .error (failure ("qjs: invalid suffix: " ++ suffix))

private def sign : List Char → Bool × List Char
  | '-' :: cs => (true, cs)
  | '+' :: cs => (false, cs)
  | cs => (false, cs)

private def digits (cs : List Char) : List Char × List Char :=
  cs.span Char.isDigit

private def decimal (ds : List Char) : Nat :=
  ds.foldl (fun n c => n * 10 + (c.toNat - 48)) 0

-- Consume an exponent only if it has at least one digit.
private def exponent (cs : List Char) : Int × List Char :=
  match cs with
  | 'e' :: rest | 'E' :: rest =>
    let (neg, body) := sign rest
    let (ds, tail) := digits body
    if ds.isEmpty then (0, cs)
    else
      let n : Int := decimal ((ds.dropWhile (· == '0')).take 9)
      (if neg then -n else n, tail)
  | _ => (0, cs)

-- Scale before truncation so that e.g. 1.5MB is 1500000 bytes.
private def bytes (s : String) : Except Output Nat := do
  let (neg, body) := sign (s.toList.dropWhile Char.isWhitespace)
  let (whole, rest) := digits body
  let (frac, tail) := match rest with
    | '.' :: cs => digits cs
    | _ => ([], rest)
  if whole.isEmpty && frac.isEmpty then
    let _ ← multiplier s
    return 0
  let (exp, suffix) := exponent tail
  let scale ← multiplier (String.ofList suffix)
  let n := decimal (whole ++ frac) * scale
  let shift := exp - Int.ofNat frac.length
  let modulus := 2 ^ 64
  let value :=
    if shift >= 64 || (-shift).toNat > whole.length + frac.length + 13 then 0
    else (n * 10 ^ shift.toNat / 10 ^ (-shift).toNat) % modulus
  return if neg && value != 0 then modulus - value else value

-- Long names and short letters retain their leading dashes. Only -e can
-- take the remainder of its own word instead of consuming the next word.
private def shortOpts : List Char → List (String × Option String)
  | [] => []
  | 'e' :: cs => [("-e", if cs.isEmpty then none else some (String.ofList cs))]
  | c :: cs => ("-".push c, none) :: shortOpts cs

private def applyOpt (o : Options) (args : List String)
    (key : String) (inlineExpr : Option String) :
    Except Output (Options × List String) := do
  match key with
  | "-h" | "-?" | "--help" => throw { out := usage, code := 1 }
  | "-e" | "--eval" =>
    if let some e := inlineExpr then return ({o with expr := some e}, args)
    let e :: tail := args | throw (failure "qjs: missing expression for -e" 2)
    return ({o with expr := some e}, tail)
  | "-I" | "--include" =>
    let path :: tail := args | throw (failure "expecting filename")
    if o.includes.length >= 32 then throw (failure "too many included files")
    return ({o with includes := o.includes ++ [path]}, tail)
  | "--memory-limit" =>
    let s :: tail := args | throw (failure "expecting memory limit")
    return ({o with memory := some (← bytes s)}, tail)
  | "--stack-size" =>
    let s :: tail := args | throw (failure "expecting stack size")
    return ({o with stack := ← bytes s}, tail)
  | "-i" | "--interactive" => return ({o with interactive := true}, args)
  | "-m" | "--module" => return ({o with mode := "module"}, args)
  | "--script" => return ({o with mode := "script"}, args)
  | "--strict" => return ({o with strict := true}, args)
  | "--std" => return ({o with std := true}, args)
  | "-T" | "--trace" => return ({o with trace := true}, args)
  | "-d" | "--dump" => return ({o with dump := true}, args)
  | "--no-unhandled-rejection" => return ({o with noReject := true}, args)
  | "-s" => return ({o with strip := true}, args)
  | "--strip-source" => return ({o with stripSource := true}, args)
  | "-q" | "--quit" => return ({o with quit := true}, args)
  | _ =>
    let msg := "qjs: unknown option '" ++ key ++ "'"
    throw { failure msg with out := usage }

def parse (args : List String) : Except Output Options := do
  let mut opts : Options := {}
  let mut rest := args
  -- Each iteration consumes one option word plus any separate operands.
  for _ in args do
    let word :: tail := rest | break
    if word == "-" || !word.startsWith "-" then break
    rest := tail
    if word == "--" then break
    let keys := if word.startsWith "--" then [(word, none)] else shortOpts word.toList.tail
    for (key, expr) in keys do
      let (next, remaining) ← applyOpt opts rest key expr
      opts := next
      rest := remaining
  return {opts with args := rest}

end Q.Cli

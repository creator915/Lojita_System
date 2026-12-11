import Ty.Types
import Ty.Lex
import Ty.Serialize
import Ty.Collections
import Ty.Builtins
import Ty.Numeric
import Ty.Markup
import Ty.Strings
namespace Ty.Eval
open Ty.Types
open Ty.Lex
open Ty.Serialize
open Ty.Collections
open Ty.Builtins

abbrev Eval := Fields → Tokens → Result

def params (s : String) : Except String Tokens := do
  if !isGrp s then return [s]
  let ps ← lex (inner s) false
  return (parts ps).map (String.intercalate " " ·)

def bindName (env : Fields) (k : String) (x : Val) : Except String Fields := do
  if isGrp k then
    let names ← params k
    return names.zip x.list ++ env
  return (k,x) :: env

def arguments (ev : Tokens → Result) (ts : Tokens) : Except String (List Val × Fields) := do
  let mut args := []
  let mut named := []
  for arg in parts ts do
    match arg with
    | ".." :: rest =>
      let v ← ev rest
      if v.kind == "array" then args := v.list.reverse ++ args
      else if v.kind == "dictionary" then named := merge named v.fields
      else if v.kind != "none" then throw ("cannot spread " ++ kindName v)
    | k :: ":" :: rest =>
      let key ← if k.startsWith "\"" then unquote k else pure k
      if (named.lookup key).isSome then throw ("duplicate key: " ++ key)
      named := insert named key (← ev rest)
    | _ => args := (← ev arg) :: args
  return (args.reverse,named)

def applyUser (ev : Eval) (f : Val) (args : List Val) (named : Fields) : Result := do
  let .fn ps body saved := f | throw ("expected function, found " ++ kindName f)
  let mut env := saved
  if let some (.str k) := saved.lookup ":self" then env := (k,f) :: env
  let mut vals := args
  for p in ps do
    let t ← lex p false
    match t with
    | k :: ":" :: rest =>
      let v ← match named.lookup k with
        | some v => pure v
        | none => ev saved rest
      env := (k,v) :: env
    | ".." :: k :: _ =>
      env := (k,.obj "arguments" "arguments(..)" [("pos",.arr vals),("named",.dict named)]) :: env
      vals := []
    | _ =>
      let v::vs := vals | throw ("missing argument: " ++ p)
      vals := vs
      env ← bindName env p v
  if !vals.isEmpty then throw "unexpected argument"
  ev env body

def invoke (ctx : Context) (ev : Eval) : Nat → Val → List Val → Fields → Result
  | 0, _, _, _ => .error "maximum function call depth exceeded"
  | n+1, f, args, named => do
    if f.kind == "function" || f.kind == "type" then
      if let .fn .. := f then return ← applyUser ev f args named
      let name := fnName f
      if name == "eval" then
        let s := (atArg args).string
        let fs := (opt named "scope").fields
        if (opt named "mode").string == "markup" then
          return Ty.Markup.parse s (fun text => do ev fs (← lex text))
        return ← ev fs (← lex s)
      builtin ctx name ((f.get "args").list ++ args) (merge (f.get "named").fields named)
        (fun g xs => invoke ctx ev n g xs [])
    else throw ("expected function, found " ++ kindName f)

def atom (ctx : Context) (ev : Eval) (env : Fields) (s : String) : Result := do
  if s.isEmpty then throw "expected expression"
  if s.startsWith "\"" then return .str (← unquote s)
  if isGrp s then
    let ts ← lex (inner s) false
    if ts.isEmpty then return .arr []
    if ts == [":"] then return .dict []
    if !ts.contains "," && !ts.contains ":" && ts.head? != some ".." then return ← ev env ts
    let (xs,fs) ← arguments (ev env) ts
    if fs.isEmpty then return .arr xs
    if !xs.isEmpty then throw "expected named or keyed pair"
    return .dict fs
  if s.startsWith "{" then return ← ev env (← lex (inner s))
  if isBody s then return Ty.Markup.parse (inner s) fun text => do ev env (← lex text)
  if s.startsWith "<" && s.endsWith ">" then return .obj "label" s []
  if s.startsWith "$" then return content "equation" [("block",.bool (s.startsWith "$ ")),("body",txt (inner s).trimAscii.toString)]
  if s.startsWith "\x60" then return content "raw" [("text",.str (inner s)),("block",.bool false)]
  if let some v := env.lookup s then return v
  if (s.toList.headD ' ').isDigit || s.startsWith "." then
    if let some v := Ty.Numeric.literal s then return v
    throw ("invalid number suffix: " ++ String.ofList (s.toList.dropWhile fun c => c.isDigit || c == '.'))
  if priority s < 6 || s == "=" || s == "," then throw "expected expression"
  variableVal ctx s

def chain (ctx : Context) (ev : Eval) (env : Fields) (first : String) (ts : Tokens) : Result := do
  let mut v ← atom ctx ev env first
  let mut rest := ts
  let call := fun f args => invoke ctx ev 12 f args []
  for _ in [:ts.length] do
    if rest.isEmpty then break
    let mut methodName := ""
    if rest.head? == some "." then
      let _ :: k :: more := rest | throw "expected identifier"
      rest := more
      if isStatic v k || !(isGrp (rest.headD "") || isBody (rest.headD "")) then
        v ← fieldVal ctx v k
        continue
      methodName := k
    let group := rest.headD ""
    let mut args := []
    let mut named := []
    if isGrp group then
      let (xs,fs) ← arguments (ev env) (← lex (inner group) false)
      args := xs
      named := fs
      rest := rest.tail
    else if !isBody group then
      if group == ".." then throw "unexpected dots"
      if group == "," then throw "unexpected comma"
      throw "expected semicolon or line break"
    for block in rest.takeWhile isBody do
      args := args ++ [← atom ctx ev env block]
      rest := rest.tail
    if methodName.isEmpty then v ← invoke ctx ev 12 v args named
    else if v.kind == "arguments" then v := v.get methodName
    else v ← method ctx v methodName args named call
  return v

def bindLet (ev : Eval) (env : Fields) (ts : Tokens) : Except String Fields := do
  let k :: more := ts | throw "expected pattern"
  if k == "=" then throw "expected pattern"
  if more.isEmpty then return (k,.nil) :: env
  match more with
  | "=" :: rhs =>
    if rhs.isEmpty then throw "expected expression"
    let x ← ev env rhs
    bindName env k x
  | p :: "=" :: rhs =>
    let ps ← params p
    return (k,.fn ps rhs ((":self",.str k)::env)) :: env
  | _ => throw "expected equals sign"

def update (ev : Eval) (env : Fields) (k op : String) (rhs : Tokens) : Except String Fields := do
  let v ← ev env rhs
  let some old := env.lookup k | throw (unknown k)
  let x ← if op == "=" then pure v else operation (op.take 1).toString old v
  return insert env k x

def loopBody (ev : Eval) (env : Fields) (body : List Tokens) : Except String (Fields × Val) := do
  let mut frame := env
  let mut out := Val.nil
  for line in body do
    match line with
    | [] => continue
    | "let" :: decl => frame ← bindLet ev frame decl
    | k :: op :: rhs =>
      if ["=","+=","-=","*=","/="].contains op then frame ← update ev frame k op rhs
      else out ← operation "join" out (← ev frame line)
    | _ => out ← operation "join" out (← ev frame line)
  return (frame,out)

def sequenceVals (seq : Val) : List Val := match seq with
  | .str s => (Ty.Strings.clusters s).map Val.str
  | .dict fs => entries fs
  | _ => seq.list

def statements (ev : Eval) (base : Fields) (ts : Tokens) : Result := do
  let mut env := base
  let mut result := Val.nil
  for stmt in split ts ";" do
    match stmt with
    | [] => continue
    | "let" :: decl => env ← bindLet ev env decl
    | "return" :: value => return ← ev env value
    | "for" :: name :: "in" :: more =>
      let seq ← ev env more.dropLast
      let block := more.getLast?.getD ""
      let stmts := split (← lex (inner block)) ";"
      for item in sequenceVals seq do
        let frame ← bindName env name item
        let (next,v) ← if block.startsWith "{" then loopBody ev frame stmts else do pure (frame,← ev frame [block])
        env := env.map fun (k,x) => (k, if k == name then x else (next.lookup k).getD x)
        result ← operation "join" result v
    | "while" :: more =>
      let stmts := split (← lex (inner (more.getLast?.getD ""))) ";"
      for i in [:100000] do
        if !truth (← ev env more.dropLast) then break
        if i == 99999 then throw "loop seems to be infinite"
        let (next,v) ← loopBody ev env stmts
        env := next
        result ← operation "join" result v
    | k :: op :: rhs =>
      if ["=","+=","-=","*=","/="].contains op then
        env ← update ev env k op rhs
      else if op == "." && ["push","insert","remove","pop"].contains (rhs.headD "") && rhs.length == 2 then
        let some old := env.lookup k | throw (unknown k)
        let (xs,_) ← arguments (ev env) (← lex (inner (rhs[1]?.getD "")) false)
        let a := atArg xs
        let b := atArg xs 1
        let i := (pos old.list.length (asInt a)).toNat
        let x := match rhs.headD "" with
          | "push" => Val.arr (old.list ++ [a])
          | "insert" => if old.kind == "dictionary" then .dict (insert old.fields a.string b)
                        else .arr (old.list.take i ++ [b] ++ old.list.drop i)
          | "pop" => .arr old.list.dropLast
          | _ => if old.kind == "dictionary" then .dict (old.fields.filter (·.1 != a.string)) else .arr (old.list.eraseIdx i)
        env := (k,x) :: env
      else result ← operation "join" result (← ev env stmt)
    | _ => result ← operation "join" result (← ev env stmt)
  return result

def step (ctx : Context) (ev : Eval) (env : Fields) (ts : Tokens) : Result := do
  let first :: rest := ts | return .nil
  if ts.contains ";" || ["let","return","while"].contains first then return ← statements ev env ts
  if first == "context" then return content "context"
  if first == "if" then
    let cond := rest.takeWhile (fun t => !t.startsWith "{" && !isBody t)
    let block :: more := rest.drop cond.length | throw "expected block"
    let c ← ev env cond
    let .bool b := c | throw ("expected boolean, found " ++ kindName c)
    if b then return ← ev env [block]
    if more.head? == some "else" then return ← ev env more.tail
    return .nil
  if first == "for" then
    let name :: "in" :: more := rest | throw "expected \x60in\x60"
    let seq ← ev env more.dropLast
    let xs := sequenceVals seq
    let mut out := Val.nil
    for v in xs do
      let frame ← bindName env name v
      out ← operation "join" out (← ev frame [more.getLast?.getD ""])
    return out
  if rest.head? == some "=>" then return .fn (← params first) rest.tail env
  if let some (lhs,op,rhs) := operator ts then
    if lhs.isEmpty || rhs.isEmpty then throw "expected expression"
    let a ← ev env lhs
    if (op == "and" && !truth a || op == "or" && truth a) && a.kind == "bool" then return a
    return ← operation op a (← ev env rhs)
  if ["not","-","+"].contains first then
    if rest.isEmpty then throw "expected expression"
    let a ← ev env rest
    if first == "not" then return .bool (!truth a)
    if first == "+" then return a
    return ← operation "*" (.int (-1)) a
  chain ctx ev env first rest

def evaluate (ctx : Context) : Nat → Eval
  | 0 => fun _ _ => .error "maximum function call depth exceeded"
  | n+1 => step ctx (evaluate ctx n)

def run (ctx : Context) (env : Fields) (s : String) : Result := do
  evaluate ctx 360 env (← lex s)

end Ty.Eval

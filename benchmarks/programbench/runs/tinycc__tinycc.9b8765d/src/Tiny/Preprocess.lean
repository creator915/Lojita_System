import Tiny.Types
import Tiny.Options
import Tiny.Lex
import Tiny.Macros
import Tiny.Source
namespace Tiny.Preprocess
open Tiny.Types Tiny.Options Tiny.Lex Tiny.Macros Tiny.Source

def hasFiles (s : State) (ts : Tokens) : Except String Tokens := do
  let mut acc := []
  let mut rest := ts
  for _ in [:ts.length] do
    let t :: xs := rest | break
    rest := xs
    if t == "__has_include" || t == "__has_include_next" then
      let a := xs.drop 1
      let args := a.takeWhile (· != ")")
      rest := a.drop (args.length+1)
      let some (name,angles) := fileName args | acc := "0" :: acc; continue
      let f ← lookup s name angles (t == "__has_include_next")
      acc := (if f.isSome then "1" else "0") :: acc
    else acc := t :: acc
  return acc.reverse

def testCond (s : State) (loc : Loc) (k : String) (args : Tokens) : Except String (State × Bool) := do
  if k == "ifdef" || k == "ifndef" || k == "elifdef" || k == "elifndef" then
    let m := args.headD ""
    if !isId (first m) then return (s.diagnose loc ("invalid argument for '#" ++ k ++ "'"),false)
    return (s,defined s.env m != k.endsWith "ndef")
  if args.isEmpty then return (s.diagnose loc ("#" ++ k ++ " with no expression"), false)
  let names := nonspace args
  let mut s := s
  for (t,i) in names.zipIdx do
    if t != "defined" then continue
    let paren := names[i+1]? == some "("
    let name := names[i+(if paren then 2 else 1)]?.getD ""
    if !isId (first name) then return (s.diagnose loc "identifier after 'defined' expected",false)
    if paren && names[i+3]? != some ")" then return (s.diagnose loc "')' expected",false)
    if s.opts.has "-dt" && (s.opts.pp || s.opts.mode == "-run") && name.startsWith "test_" then
      if s.testIter == s.testSeen then
        let msg := (if s.testIter > 0 then "\n" else "") ++ "[" ++ name ++ "]\n"
        s := {s.traceFile msg with env := (name,{}) :: s.env, testName := name}
      s := {s with testSeen := s.testSeen+1}
  let input := resolveDefined s.env names
  match expand 100 ⟨loc,s.env,s.dt⟩ input s.count with
  | .error msg => return (s.diagnose loc msg,false)
  | .ok result =>
    let toks ← hasFiles s (resolveDefined s.env (nonspace result.out))
    let toks := toks.map fun t => if isId (first t) && !t.startsWith "L'" then "0" else t
    s := {s with count := result.count}
    match expr toks with
    | some v => return (s, v != 0)
    | none => return (s.diagnose loc ("bad preprocessor expression: #" ++ k ++ " " ++ String.intercalate " " toks),false)

def setCond (s : State) (bs : List Branch) : State := {s with top := {s.top with cond := bs}}

def branch (s : State) (l : Loc) (k : String) (args : Tokens) : Except String State := do
  let s := if (k == "endif" || k == "else" || k.endsWith "def") &&
        (nonspace args).length > (if k.endsWith "def" then 1 else 0) then
      s.diagnose l "extra tokens after directive" true else s
  let cs := s.top.cond
  if k.startsWith "if" then
    let (s,v) ← if s.top.active then testCond s l k args else pure (s,false)
    return setCond s ({live := v,taken := v} :: cs)
  let b::bs := cs | return s.diagnose l ("#" ++ k ++ " without matching #if")
  if k == "endif" then return setCond s bs
  if b.isElse then return s.diagnose l ("#" ++ k ++ " after #else")
  if k == "else" then return setCond s (⟨!b.taken,true,true⟩ :: bs)
  let (s,v) ← if b.taken || bs.any (!·.live) then pure (s,false) else testCond s l k args
  return setCond s ({live := v, taken := b.taken || v} :: bs)

def defineMacro (s : State) (loc : Loc) (args : Tokens) : State := Id.run do
  match parseDef args with
  | .error msg => return s.diagnose loc msg
  | .ok (name,d) =>
    let disp := d.display name
    let mut s := s
    if let some prev := s.env.lookup name then
      if prev.display name != disp then s := s.diagnose loc (name ++ " redefined") true
    if s.printDefs && s.result.rc == 0 then s := s.output loc.line disp
    return {s with env := (name,d) :: s.env}

def doInclude (s : State) (loc : Loc) (k : String) (args : Tokens) : Except String State := do
  let mut ts := args
  if !["<","\""].contains (String.singleton (first (args.headD ""))) then
    match expand 100 ⟨loc,s.env,s.dt⟩ ts s.count with
    | .error msg => return s.diagnose loc msg
    | .ok val => ts := val.out
  if ts.head? == some "<" && !ts.contains ">" then return s.diagnose loc "missing terminating > character"
  let some (name,angles) := fileName ts
    | return s.diagnose loc "'#include' expects \"FILENAME\" or <FILENAME>"
  let result ← lookup s name angles (k == "include_next")
  let mut s := s
  if s.opts.v >= 3 then
    for (path,_) in candidates s name angles (k == "include_next") do
      if result.any (·.name == path) then break
      s := s.traceFile ("nf " ++ s.indent ++ path ++ "\n")
  match result with
  | some f => return push s loc f
  | none => return s.diagnose loc ("include file '" ++ name ++ "' not found")

def directive (s : State) (row : Line) (ts : Tokens) : Except String State := do
  let k :: rest := ts.dropWhile space | return s
  let loc := s.top.loc row.num
  let adjusted := if row.num > s.top.eof && s.top.path != "<command line>" then {loc with line := loc.line-1} else loc
  let args := rest.dropWhile space
  if ["if","ifdef","ifndef","elif","elifdef","elifndef","else","endif"].contains k then
    return ← branch s (if k == "else" || k == "endif" then adjusted else loc) k args
  if !s.top.active then return s
  if k == "!" then return s
  if k == "define" then return defineMacro s loc args
  if k == "undef" then
    let name := args.headD ""
    let s := if s.printDefs then s.output loc.line ("#undef " ++ name) else s
    return {s with env := s.env.filter (·.1 != name)}
  if k == "include" || k == "include_next" then return ← doInclude s adjusted k args
  if k == "error" || k == "warning" then
    return s.diagnose loc ("#" ++ k ++ " " ++ String.join args) (k == "warning")
  if k == "line" || (first k).isDigit then
    let nums := if k == "line" then args else k :: rest
    match expand 100 ⟨loc,s.env,s.dt⟩ nums s.count with
    | .error msg => return s.diagnose loc msg
    | .ok e =>
      let vs := nonspace e.out
      let some n := (vs.headD "").toNat? | return s.diagnose loc "invalid line directive"
      let file := match fileName (vs.drop 1) with | some (file,_) => file | _ => s.top.name
      let offset := Int.ofNat n - Int.ofNat (row.num + 1)
      return {s with top := {s.top with offset, name := file}, count := e.count}
  if k == "pragma" then
    let name := args.headD ""
    if name == "once" then return {s with seen := (s.top.path,"") :: s.seen}
    if s.opts.pp && !s.onlyDefs then return s.output loc.line ("#pragma " ++ String.join (norm args))
    if s.opts.has "-Wunsupported" && !["pack","push_macro","pop_macro","comment"].contains name then
      return s.diagnose loc ("ignoring #pragma " ++ name) true
    return s
  if s.asm then return s
  return s.diagnose loc ("ignoring unknown preprocessing directive #" ++ k) true

def processText (s : State) (row : Line) (ts : Tokens) : State := Id.run do
  let mut r := s
  let mut l := s.top.loc row.num
  let mut input := ts
  for _ in [:1024] do
    match expand 100 ⟨l,r.env,r.dt⟩ input r.count with
    | .error msg =>
      if msg.startsWith "EOF in invocation" then
        let line :: more := r.top.todo | return r.diagnose {l with line := r.top.position (r.top.eof+1)} msg
        input := input ++ " " :: lex line.src
        r := {r with top := {r.top with todo := more}}
        l := r.top.loc line.num
      else return r.diagnose l msg
    | .ok e =>
      r := {r with count := e.count}
      if !e.warning.isEmpty then r := r.diagnose l e.warning true
      let code := joinTokens e.out
      if code.isEmpty then return r
      if !r.onlyDefs then r := r.output l.line code
      if !r.opts.pp then r := {r with source := {l with code} :: r.source}
      return r
  return r.diagnose l "macro expansion too deep"

def step (s : State) : Except String State := do
  let f := s.top
  match f.todo with
  | [] =>
    if !f.cond.isEmpty then
      return s.diagnose (f.loc f.eof) (if f.active then "missing #endif" else "#endif expected")
    let g :: rest := s.outer | return s
    let r := s.marker g.name g.retLine " 2"
    return {r with top := g, outer := rest}
  | row :: more =>
    let s := {s with top := {f with todo := more}}
    if !row.problem.isEmpty && f.active then return s.diagnose (f.loc row.num) row.problem
    let ts := lex row.src
    if let "#" :: other := ts.dropWhile space then
      return ← directive s row other
    if f.active then return processText s row (if s.asm then ts.takeWhile (· != "#") else ts)
    return s

def finished (s : State) : Bool :=
  s.result.rc != 0 || (s.top.todo.isEmpty && s.top.cond.isEmpty && s.outer.isEmpty)

def advance (s : State) : State × Option String := Id.run do
  let mut cur := s
  for _ in [:4096] do
    if finished cur then break
    match step cur with
    | .ok r => cur := r
    | .error path => return (cur, some path)
  return (cur,none)

def feed (s : State) (name : String) (contents : Option String) : State :=
  {s with cache := (name,contents) :: s.cache}

end Tiny.Preprocess

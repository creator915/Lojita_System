import Ck.Base
namespace Ck.Lint
open Ck.Base

def diagnostic (path : String) (t : Tok) (id msg : String) (severity := "style")
    (cwe := 0) (symbol := "") : Diag :=
  { id, msg, file := if t.file.isEmpty then path else t.file, line := t.line, col := t.col,
    severity, cwe, symbol, file0 := path }

abbrev Tokens := Array Tok

def word (a : Tokens) (i : Nat) : String := (a[i]?.getD default).s
def prev (a : Tokens) (i : Nat) := if i == 0 then "" else word a (i-1)

def ident (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => (c.isAlpha || c == '_') && cs.all (fun d => d.isAlphanum || d == '_')

def opening (s : String) : String :=
  if s == ")" then "(" else if s == "}" then "{" else if s == "]" then "[" else ""

def isOpen (s : String) := ["(", "{", "["].contains s

structure Index where
  mate : Array Nat
  err : Option Diag := none
  deriving Inhabited

def unmatched (path : String) (t : Tok) : Diag :=
  diagnostic path t "syntaxError" ("Unmatched '" ++ t.s ++ "'. Configuration: ''.") "error"

-- Record both directions so later scans can skip a complete nested expression.
def indexTokens (path : String) (a : Tokens) : Index := Id.run do
  let mut m := Array.replicate a.size a.size
  let mut stack : List Nat := []
  for i in [:a.size] do
    let s := word a i
    if isOpen s then stack := i :: stack
    else if opening s != "" then
      let j := stack.headD a.size
      if word a j != opening s then
        return ⟨m, some (unmatched path (a[i]?.getD default))⟩
      stack := stack.tail
      m := (m.set! i j).set! j i
  return ⟨m, stack.head?.map (fun i => unmatched path (a[i]?.getD default))⟩

def mate (x : Index) (i : Nat) : Nat := x.mate[i]?.getD x.mate.size

def primitive (s : String) := ["int","void","bool","char","short","long","unsigned",
  "signed","double","float","auto","wchar_t","char8_t","char16_t","char32_t",
  "_Bool","_Complex","__int64","size_t","ptrdiff_t"].contains s || s.endsWith "_t"

def control (s : String) := ["if","for","while","switch","catch","sizeof","alignof",
  "return","decltype","throw","noexcept","static_assert","assert","do","else",
  "try","case","break","continue","goto","new","delete","using","typedef"].contains s

def syntaxIssue (path : String) (a : Tokens) : Option Diag := Id.run do
  if a.size >= 2 && a.toList.all (fun t => ident t.s) then
    if primitive (word a 0) then
      return some (diagnostic path (a.back?.getD default) "syntaxError" "syntax error" "error")
    if a.size > 3 then
      return some (diagnostic path (a[0]?.getD default) "syntaxError" "syntax error" "error")
  for i in [:a.size] do
    let s := word a i
    let p := prev a i
    let n := word a (i+1)
    let t := a[i]?.getD default
    if (s == "=" && [";", ")", ",", "}",""].contains n && p != "operator") ||
       (["if","while","switch","for"].contains s && n == "(" && word a (i+2) == ")") ||
       (s == ";" && ["+","-","/","==","&&","||","?","."].contains p) ||
       (s == "return" && n == "}") then
      return some (diagnostic path t "syntaxError" "syntax error" "error")
  return none

structure Func where
  name : Nat
  body : Nat
  stop : Nat
  deriving Inhabited

def functions (a : Tokens) (x : Index) : List Func := Id.run do
  let mut fs := []
  for i in [:a.size] do
    if word a i != "{" then continue
    let mut j := i
    for _ in [:i] do
      if !["const","override","final","noexcept","volatile","&","&&"].contains (prev a j) then break
      j := j - 1
    if prev a j != ")" then continue
    let k := mate x (j-1)
    let s := prev a k
    if k > 0 && ident s && !control s && !primitive s && prev a (k-1) != ":" then
      fs := (⟨k-1, i, mate x i⟩ : Func) :: fs
  return fs.reverse

def prototype (a : Tokens) (x : Index) (i : Nat) : Bool :=
  let p := prev a i
  word a (i+1) == "(" && word a (mate x (i+1) + 1) == ";" &&
    ((ident p && !control p) || (["*","&"].contains p && i >= 2 && primitive (word a (i-2))))

def entryPoint (s : String) :=
  ["main","wmain","WinMain","wWinMain","DllMain","_tmain","_tWinMain"].contains s

-- A reference in a different unit may be a call, an address or a callback.
-- Do not count the definition itself, a prototype or direct recursion.
def unused (o : Opts) (units : List (String × List Tok)) : List Diag := Id.run do
  if !o.isOn "unusedFunction" then return []
  let mut defs : Std.HashMap String Tok := {}
  let mut refs : Std.HashSet String := {}
  for (path, ts) in units do
    let a := ts.toArray
    let x := indexTokens path a
    if x.err.isSome then continue
    if (syntaxIssue path a).isSome then continue
    let mut pending := functions a x
    let mut current := ""
    let mut stop := 0
    for i in [:a.size] do
      let s := word a i
      if i >= stop then current := ""
      if let f :: more := pending then
        if i == f.name then
          pending := more
          current := s
          stop := f.stop
          let t := a[i]?.getD default
          if !entryPoint s && (t.file.isEmpty || t.file == path) &&
              !["~","::"].contains (prev a i) && !defs.contains s then
            defs := defs.insert s { t with file := path }
          continue
      if s != current && ident s && !primitive s && !control s && !prototype a x i then
        refs := refs.insert s
  let names := defs.keys.mergeSort
  let mut out := []
  for s in names do
    if !refs.contains s then
      let t := defs.getD s default
      out := diagnostic "" t "unusedFunction" ("The function '" ++ s ++ "' is never used.")
        "style" 561 s :: out
  return out.reverse

structure Local where
  pos : Nat
  stop : Nat
  writeAt : Option Nat := none
  read : Bool := false
  iterator : Bool := false
  ignore : Bool := false
  deriving Inhabited

def qualifier (s : String) :=
  ["const","constexpr","constinit","static","register","volatile","inline",
   "extern","thread_local","mutable","restrict","__restrict","typename"].contains s

-- Read the type prefix once, then split comma declarators at this depth only.
def declarations (a : Tokens) (x : Index) (start stop : Nat) : List Local := Id.run do
  let mut j := start
  let mut builtin := false
  let mut ignored := false
  let mut iter := false
  for _ in [start:stop] do
    let s := word a j
    if qualifier s then
      if ["volatile","extern"].contains s then ignored := true
    else if primitive s then builtin := true
    else break
    j := j+1
  if !builtin then
    if ["struct","union","enum","class"].contains (word a j) then j := j+1
    if !ident (word a j) || control (word a j) then return []
    for _ in [j:stop] do
      iter := (word a j).endsWith "iterator"
      j := j+1
      if word a j == "<" then
        let mut depth := 0
        for _ in [j:stop] do
          let b := word a j
          if b == ";" then return []
          if b == "<" then depth := depth+1
          if b == ">" then depth := depth-1
          if b == ">>" then depth := depth-2
          j := j+1
          if depth == 0 then break
      if word a j != "::" then break
      j := j+1
  let mut ds := []
  for _ in [j:stop] do
    let mut ptr := false
    for _ in [j:stop] do
      let s := word a j
      if ["*","&","&&"].contains s then ptr := true
      else if !qualifier s then break
      j := j+1
    let name := word a j
    if !ident name || control name then break
    let pos := j
    j := j+1
    for _ in [j:stop] do
      if word a j != "[" then break
      j := mate x j + 1
    let n := word a j
    if ![";",",","=","{","("].contains n then break
    if n == "(" && (word a (j+1) == ")" || primitive (word a (j+1))) then break
    let writeAt := if ["=","{","("].contains n then some j else none
    ds := { pos, stop, writeAt, iterator := iter && !ptr,
            ignore := ignored || (!builtin && !ptr) } :: ds
    for _ in [j:stop] do
      let s := word a j
      if [";",",",")","}"].contains s then break
      j := if isOpen s then mate x j + 1 else j+1
    if word a j != "," then break
    j := j+1
  return ds.reverse

def collectLocals (a : Tokens) (x : Index) (f : Func) : List Local := Id.run do
  let mut scopes := [f.stop]
  let mut locals := []
  for i in [f.body+1:f.stop] do
    let s := word a i
    if s == "{" then scopes := mate x i :: scopes
    if s == "}" then scopes := scopes.tail
    let loopInit := prev a i == "(" && word a (i-2) == "for"
    if !loopInit && !["{",";","}"].contains (prev a i) then continue
    if control s then continue
    let mut stop := scopes.headD f.stop
    if loopInit then
      let body := mate x (i-1) + 1
      if word a body == "{" then stop := mate x body
    for d in declarations a x i stop do
      locals := d :: locals
  return locals.reverse

def localMessage (path : String) (a : Tokens) (v : Local) : Diag :=
  let name := word a v.pos
  match v.writeAt with
  | some i =>
    diagnostic path (a[i]?.getD default) "unreadVariable"
      ("Variable '" ++ name ++ "' is assigned a value that is never used.") "style" 563 name
  | none =>
    diagnostic path (a[v.pos]?.getD default) "unusedVariable"
      ("Unused variable: " ++ name) "style" 563 name

def transfer (w : String) : Bool := ["return","break","continue","goto","throw"].contains w

def following (path : String) (a : Tokens) (i : Nat) : Option Diag := Id.run do
  let jump := word a i
  if !transfer jump || !["{",";","}"].contains (prev a i) then return none
  for j in [i+1:a.size] do
    if word a j == "}" then return none
    if word a j != ";" then continue
    let next := word a (j+1)
    if ["case","default","}",";","","else"].contains next || word a (j+2) == ":" then return none
    let t := a[j+1]?.getD default
    if transfer next then
      let msg := "Consecutive return, break, continue, goto or throw statements are unnecessary."
      let d := diagnostic path t "duplicateBreak" msg "style" 561
      return some {d with verbose := msg ++ " The second statement can never be executed, and so should be removed."}
    return some (diagnostic path t "unreachableCode"
      ("Statements following '" ++ jump ++ "' will never be executed.") "style" 561)
  return none

def comparison (path : String) (a : Tokens) (i : Nat) (v : Local) : Option Diag := do
  if !["==","!=","<",">","<=",">="].contains (word a (i+1)) then none else
  let j ← v.writeAt
  if v.read || v.ignore || word a j != "=" || word a (j+2) != ";" || prev a i != "(" ||
      word a (i-2) != "if" || word a (i+3) != ")" || i != j+5 then none else
  let l ← (word a (j+1)).toInt?
  let r ← (word a (i+2)).toInt?
  let op := word a (i+1)
  let yes : Bool := match op with
    | "==" => l == r
    | "!=" => l != r
    | "<" => l < r
    | ">" => l > r
    | "<=" => l ≤ r
    | _ => l ≥ r
  let name := word a i
  let msg := "The comparison '" ++ name ++ " " ++ op ++ " " ++ toString r ++ "' is always " ++ toString yes ++ "."
  let d := diagnostic path (a[i+1]?.getD default) "knownConditionTrueFalse" msg "style" 398
  let note := "'" ++ name ++ "' is assigned value '" ++ toString l ++ "' here."
  let detail := "Finding the same expression on both sides of an operator is suspicious and might indicate a cut and paste or logic error. Please examine this code carefully to determine if it is correct."
  some {d with related := [(a[j+1]?.getD default,note)], verbose := detail}

-- Keep a stack of declarations for each spelling; a use after a nested
-- block belongs to the enclosing binding again.
def bodyLint (o : Opts) (path : String) (a : Tokens) (x : Index) (f : Func) : List Diag := Id.run do
  let mut pending := collectLocals a x f
  let mut vars : Array Local := #[]
  let mut names : Std.HashMap String (List Nat) := {}
  let mut out := []
  for i in [f.body+1:f.stop] do
    let s := word a i
    if let d :: ds := pending then
      if d.pos == i then
        pending := ds
        names := names.insert s (vars.size :: names.getD s [])
        vars := vars.push d
        continue
    let p := prev a i
    if [".","->","::"].contains p then continue
    if o.isOn "style" then
      if let some msg := following path a i then out := msg :: out
      if ident s && word a (i+1) == "=" && word a (i+2) == s && word a (i+3) == ";" then
        out := diagnostic path (a[i+1]?.getD default) "selfAssignment"
          ("Redundant assignment of '" ++ s ++ "' to itself.") "style" 398 s :: out
    let some ids := names[s]? | continue
    let some k := ids.find? (fun k => i < (vars[k]?.getD default).stop) | continue
    let v := vars[k]?.getD default
    let n := word a (i+1)
    if n == "=" && p != "*" then
      vars := vars.set! k { v with writeAt := some (i+1) }
    else
      if o.isOn "style" then
        if let some msg := comparison path a i v then out := msg :: out
      vars := vars.set! k { v with read := true }
      if o.isOn "performance" && v.iterator && ["++","--"].contains n &&
         [";","{"].contains p && [";",")"].contains (word a (i+2)) then
        out := diagnostic path (a[i+1]?.getD default) "postfixOperator"
          "Prefer prefix ++/-- operators for non-primitive types." "performance" :: out
  if o.isOn "style" then
    for assigned in [true,false] do
      for v in vars do
        if !v.read && !v.ignore && v.writeAt.isSome == assigned then out := localMessage path a v :: out
  return out.reverse

def lint (o : Opts) (path : String) (ts : List Tok) : List Diag := Id.run do
  let a := ts.toArray
  let x := indexTokens path a
  if let some e := x.err then return [e]
  if let some e := syntaxIssue path a then return [e]
  let fs := functions a x
  if !o.isOn "style" && !o.isOn "performance" then return []
  return fs.flatMap (bodyLint o path a x)

end Ck.Lint

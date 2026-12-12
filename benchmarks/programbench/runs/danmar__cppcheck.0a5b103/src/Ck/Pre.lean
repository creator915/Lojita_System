import Ck.Base
namespace Ck.Pre
open Ck.Base

def initial (c : Char) : Bool := c.isAlpha || c == '_' || c == '$' || c.toNat > 127
def word (s : String) := initial (s.toList.headD ' ')

def spanNum (xs : List Char) (prev : Char) (n : Nat) : Nat :=
  match xs with
  | [] => n
  | c :: cs =>
    if initial c || c.isDigit || c == '.' || c == '\'' ||
        ("eEpP".contains prev && "+-".contains c) then spanNum cs c (n+1)
    else n

def quoted (xs : List Char) (q : Char) (n : Nat) : Nat :=
  match xs with
  | [] => n
  | '\\' :: _ :: cs => quoted cs q (n+2)
  | c :: cs => if c == q then n+1 else quoted cs q (n+1)

def sizeOfToken (c : Char) (cs : List Char) : Nat := Id.run do
  if c == '"' || c == '\'' then return quoted cs c 1
  if c.isDigit || (c == '.' && (cs.headD ' ').isDigit) then return spanNum cs c 1
  if initial c then
    let rest := cs.takeWhile (fun x => initial x || x.isDigit)
    let n := rest.length + 1
    if ["u","u8","L","U","R"].contains (String.ofList (c :: rest)) then
      let tail := cs.drop rest.length
      let q := tail.headD ' '
      if q == '"' || q == '\'' then return quoted tail.tail q (n+1)
    return n
  let s := String.ofList (c :: cs.take 2)
  if ["<<=",">>=","...","->*","<=>"].contains s then return 3
  if ["::","++","--","->",".*","<<",">>","==","!=","<=",">=","&&","||","+=","-=",
      "*=","/=","%=","|=","&=","^=","##"].contains (s.take 2).toString then return 2
  return 1

def lexLine (file : String) (line : Nat) (src : String) (block : Bool := false) :
    List Tok × Bool := Id.run do
  let mut comment := block
  let mut xs := src.toList
  let mut col := 1
  let mut ts := []
  for _ in [:xs.length] do
    let c :: cs := xs | break
    let d := cs.headD ' '
    let mut n := 1
    if comment then
      if c == '*' && d == '/' then
        comment := false
        n := 2
    else if c == '/' && d == '/' then break
    else if c == '/' && d == '*' then
      comment := true
      n := 2
    else if !c.isWhitespace then
      n := sizeOfToken c cs
      ts := (⟨String.ofList (xs.take n), line, col, file⟩ : Tok) :: ts
    col := col+n
    xs := xs.drop n
  return (ts.reverse, comment)

def lex (file src : String) : List (List Tok) := Id.run do
  let mut out := []
  let mut block := false
  let mut line := 0
  let mut pending := []
  for raw in ((src.replace "\r\n" "\n").replace "\r" "\n").splitOn "\n" do
    line := line+1
    let cont := raw.endsWith "\\"
    let (ts,b) := lexLine file line (if cont then (raw.dropEnd 1).toString else raw) block
    block := b
    pending := pending ++ ts
    if !cont && !pending.isEmpty then
      out := pending :: out
      pending := []
  return out.reverse

structure MacroDef where
  params : Option (List String) := none
  body : List String := []
  deriving Inhabited

abbrev Env := List (String × MacroDef)

def argsUntil (ts : List Tok) : Option (List (List Tok) × List Tok) := Id.run do
  let mut dep := 0
  let mut curr := []
  let mut args := []
  let mut rest := ts
  for t in ts do
    rest := rest.tail
    if t.s == ")" && dep == 0 then return some ((curr.reverse :: args).reverse,rest)
    if t.s == "," && dep == 0 then
      args := curr.reverse :: args
      curr := []
      continue
    if t.s == "(" then dep := dep+1
    if t.s == ")" then dep := dep-1
    curr := t :: curr
  return none

def definition (k : Tok) (ts : List Tok) : MacroDef := Id.run do
  if let l :: tail := ts then
    if l.s == "(" && l.col == k.col+k.s.length then
      if let some (args,rest) := argsUntil tail then
        return ⟨some (args.flatten.map Tok.s), rest.map Tok.s⟩
  return ⟨none,ts.map Tok.s⟩

-- Tag expanded tokens until rendering, preserving the invocation coordinates.
def untag (t : Tok) : Tok :=
  if t.file.startsWith "\x01" then {t with file := skip t.file 1} else t

def subst (t : Tok) (body : List String) (bindings : List (String × List Tok)) : List Tok := Id.run do
  let mut out : List String := []
  let mut op := ""
  for s in body do
    if s == "#" || s == "##" then
      op := s
      continue
    let vals := ((bindings.lookup s).map (List.map Tok.s)).getD [s]
    if op == "#" then out := ("\"" ++ String.intercalate " " vals ++ "\"") :: out
    else if op == "##" then
      out := vals.tail.reverse ++ ((out.headD "" ++ vals.headD "") :: out.tail)
    else out := vals.reverse ++ out
    op := ""
  return out.reverse.map fun s => {t with s, file := "\x01" ++ (untag t).file}

def expand (env : Env) (ts : List Tok) (depth : Nat := 24) : List Tok := Id.run do
  match depth with
  | 0 => return ts
  | d+1 =>
    let mut rest := ts
    let mut out := []
    for _ in ts do
      let t :: tail := rest | break
      rest := tail
      let m := if t.s == "__LINE__" then some ({body := [toString t.line]} : MacroDef)
        else if t.s == "__FILE__" then some {body := ["\"" ++ (untag t).file ++ "\""]}
        else env.lookup t.s
      let some defn := m | out := t :: out; continue
      let mut binds := []
      if let some ps := defn.params then
        let some (args,rem) := (if (tail.headD default).s == "(" then argsUntil tail.tail else none)
          | out := t :: out; continue
        binds := ps.zip args
        rest := rem
      let sub := if ["__LINE__","__FILE__"].contains t.s then
          defn.body.map fun v => {t with s := v}
        else if !binds.isEmpty && !defn.body.any (fun v => v == "#" || v == "##") then
          defn.body.flatMap fun v => (binds.lookup v).getD (subst t [v] [])
        else subst t defn.body binds
      let res := expand (env.filter (·.1 != t.s)) sub d
      out := res.reverse ++ out
    return out.reverse

def bit (b : Bool) : Int := if b then 1 else 0

def binaryOp (op : String) (a b : Int) : Int :=
  match op with
  | "||" => bit (a != 0 || b != 0)
  | "&&" => bit (a != 0 && b != 0)
  | "|" => (a.toNat ||| b.toNat : Nat)
  | "^" => (a.toNat ^^^ b.toNat : Nat)
  | "&" => (a.toNat &&& b.toNat : Nat)
  | "==" => bit (a == b)
  | "!=" => bit (a != b)
  | "<" => bit (a < b)
  | ">" => bit (a > b)
  | "<=" => bit (a <= b)
  | ">=" => bit (a >= b)
  | "<<" => (a.toNat <<< (b.toNat % 64) : Nat)
  | ">>" => (a.toNat >>> (b.toNat % 64) : Nat)
  | "+" => a+b
  | "-" => a-b
  | "*" => a*b
  | "/" => a/b
  | "%" => a%b
  | _ => 0

def prec (s : String) : Nat :=
  [["||"],["&&"],["|"],["^"],["&"],["==","!="],["<","<=",">",">="],
    ["<<",">>"],["+","-"],["*","/","%"]].findIdx (·.contains s)

def expr (xs : List String) (fuel : Nat) : Int := Id.run do
  match fuel with
  | 0 => return 0
  | n+1 =>
    let mut level := 0
    let mut p := 10
    let mut pos := 0
    let mut op := ""
    for s in xs, i in [:xs.length] do
      if s == "(" then level := level+1
      if s == ")" then level := level-1
      if level == 0 && i > 0 && prec s < 10 && prec s <= p then
        p := prec s
        pos := i
        op := s
    if pos > 0 then return binaryOp op (expr (xs.take pos) n) (expr (xs.drop (pos+1)) n)
    match xs with
    | "(" :: rest => return expr rest.dropLast n
    | "!" :: rest => return bit (expr rest n == 0)
    | "-" :: rest => return -(expr rest n)
    | "true" :: _ => return 1
    | x :: _ =>
      if x.toLower.startsWith "0x" then
        let mut val := 0
        for c in (skip x.toLower 2).toList do
          if !c.isDigit && !"abcdef".contains c then break
          val := 16*val + (if c.isDigit then c.toNat-48 else c.toNat-87)
        return val
      return ((String.ofList (x.toList.takeWhile Char.isDigit)).toNat?.getD 0 : Nat)
    | [] => return 0

def definedTokens (env : Env) : List Tok → List Tok
  | d :: l :: x :: r :: tail =>
    if d.s == "defined" && l.s == "(" && r.s == ")" then
      {d with s := toString (bit (env.lookup x.s).isSome)} :: definedTokens env tail
    else if d.s == "defined" then
      {d with s := toString (bit (env.lookup l.s).isSome)} :: definedTokens env (x :: r :: tail)
    else d :: definedTokens env (l :: x :: r :: tail)
  | d :: x :: tail =>
    if d.s == "defined" then {d with s := toString (bit (env.lookup x.s).isSome)} :: definedTokens env tail
    else d :: definedTokens env (x :: tail)
  | ts => ts

def condition (env : Env) (op : String) (args : List Tok) : Bool :=
  let yes := (env.lookup (args.headD default).s).isSome
  if op == "ifdef" then yes else if op == "ifndef" then !yes else
  let xs := (expand env (definedTokens env args)).map Tok.s
  expr xs (xs.length+1) != 0

structure State where
  env : Env := []
  tokens : Array Tok := #[]
  diags : List Diag := []
  once : List String := []
  undef : List String := []
  choices : List String := []
  bad : Bool := false

def bindDef (st : State) (name : String) (val : Option MacroDef) : State :=
  let rest := st.env.filter (·.1 != name)
  {st with env := match val with | some v => (name,v)::rest | none => rest
           undef := if val.isNone then name :: st.undef else st.undef}

def suggest (st : State) (op : String) (args : List Tok) : State := Id.run do
  let xs := args.map Tok.s
  let mut choices := st.choices
  for s in xs, i in [:xs.length] do
    if !word s || ["defined","true","false","__cplusplus"].contains s ||
        (st.env.lookup s).isSome || st.undef.contains s then continue
    let tail := xs.drop (i+1)
    let v := if op == "ifdef" || op == "ifndef" || xs.contains "defined" then s
      else if tail.head? == some "==" then tail.tail.headD "1" else "1"
    let choice := s ++ "=" ++ v
    if !choices.contains choice then choices := choice :: choices
  return {st with choices}

def includeFile (o : Opts) (fs : Files) (path : String) (sys : Bool) (name : String) :
    Option (String × String) := Id.run do
  let dirs := (if sys then [] else [dir path]) ++ o.values "I" ++ [""]
  for d in dirs do
    let f := joinPath d name
    if let some src := lookup fs f then return some (f,src)
  return none

def missing (t : Tok) (sys : Bool) (name : String) : Diag :=
  { id := if sys then "missingIncludeSystem" else "missingInclude"
    severity := "information", file := t.file, line := t.line, col := t.col
    msg := "Include file: " ++ name ++ " not found." ++
      (if sys then " Please note: Standard library headers do not need to be provided to get proper results." else "") }

structure Branch where
  parentOn : Bool
  taken : Bool

def process (o : Opts) (fs : Files) (path : String) (lines : List (List Tok))
    (init : State) (depth : Nat) : State := Id.run do
  match depth with
  | 0 => return init
  | d+1 =>
    let mut st := init
    let mut active := true
    let mut stack : List Branch := []
    let guardName := match lines with
      | [_,op,k] :: (_ :: defn :: key :: _) :: _ =>
        if op.s == "ifndef" && defn.s == "define" && k.s == key.s then k.s else ""
      | _ => ""
    for ts in lines do
      if (ts.headD default).s != "#" then
        if active then st := {st with tokens := st.tokens ++ (expand st.env ts).toArray}
        continue
      let cmd :: args := ts.tail | continue
      let op := cmd.s
      let noIf := ["endif","else","elif"].contains op && stack.isEmpty
      if noIf || (op == "if" && args.isEmpty) then
        let msg := if noIf then "#" ++ op ++ " without #if" else "Syntax error in #if"
        let diag : Diag := {id := "syntaxError", msg, file := path, line := cmd.line, col := cmd.col}
        st := {st with bad := true, diags := diag :: st.diags}
        break
      if ["if","ifdef","ifndef"].contains op then
        if active && !(op == "ifndef" && (args.headD default).s == guardName) then
          st := suggest st op args
        let yes := active && condition st.env op args
        stack := ⟨active,yes⟩ :: stack
        active := yes
      else if op == "elif" || op == "else" then
        let b :: bs := stack | continue
        active := b.parentOn && !b.taken
        if active && op == "elif" then
          st := suggest st op args
          active := condition st.env op args
        stack := {b with taken := b.taken || active} :: bs
      else if op == "endif" then
        let b :: bs := stack | continue
        active := b.parentOn
        stack := bs
      else if active then
        let key := args.headD default
        if op == "define" then st := bindDef st key.s (some (definition key args.tail))
        else if op == "undef" then st := bindDef st key.s none
        else if op == "pragma" && key.s == "once" then st := {st with once := path :: st.once}
        else if op == "error" then
          let msg := "#error " ++ String.intercalate " " (args.map Tok.s)
          let diag : Diag := {id := "preprocessorErrorDirective", msg, file := path, line := cmd.line, col := cmd.col}
          st := {st with bad := true, diags := diag :: st.diags}
          break
        else if op == "include" then
          let parts := (expand st.env args).map Tok.s
          let sys := parts.head? == some "<"
          let raw := if sys then String.join parts else parts.headD ""
          let name := ((skip raw 1).dropEnd 1).toString
          if let some (f,src) := includeFile o fs path sys name then
            if !st.once.contains f then
              st := process o fs f (lex f src) st d
          else
            st := {st with diags := missing cmd sys raw :: st.diags}
    return st

def render (mainPath : String) (tokens : Array Tok) : String := Id.run do
  let mut s := ""
  let mut prev := 1
  let mut file := ""
  for t in tokens do
    let f := (untag t).file
    if f != (if file == "" then mainPath else file) then
      s := s ++ "\n#line " ++ toString t.line ++ " \"" ++ f ++ "\"\n"
      if file != "" then s := s.push ' '
      prev := t.line
    else if file != "" && prev == t.line then s := s.push ' '
    for _ in [prev:t.line] do s := s.push '\n'
    if f != t.file then s := s.push ' '
    s := s ++ t.s
    prev := t.line
    file := f
  return s.push '\n'

def start (o : Opts) (path : String) (defs : List String) : State := Id.run do
  let mut st : State := {undef := o.values "U"}
  let cpp := if o.has "language" then o.val "language" == "c++"
    else !path.endsWith ".c"
  let std := o.val "std"
  let std := if std.startsWith "gnu" then "c" ++ skip std 3 else std
  if cpp then
    let v := match std with
      | "c++03" | "c++98" => "199711L"
      | "c++11" => "201103L"
      | "c++14" => "201402L"
      | "c++17" => "201703L"
      | "c++20" => "202002L"
      | "c++23" | "c++2b" => "202302L"
      | _ => "202400L"
    st := bindDef st "__cplusplus" (some {body := [v]})
  else
    let v := match std with
      | "c89" | "c90" | "iso9899:1990" => ""
      | "c9x" | "c99" | "iso9899:1999" => "199901L"
      | "c11" | "c1x" | "iso9899:2011" => "201112L"
      | "c17" | "c18" | "iso9899:2017" | "iso9899:2018" => "201710L"
      | "c23" | "c2x" => "202311L"
      | _ => "202500L"
    if !v.isEmpty then st := bindDef st "__STDC_VERSION__" (some {body := [v]})
  for pair in defs do
    let k := before pair "="
    let val := after pair "="
    let name :: rest := (lexLine "" 0 (k ++ " " ++ val)).1 | continue
    if !st.undef.contains name.s then
      st := bindDef st name.s (some (definition name rest))
  return st

def preprocess (o : Opts) (fs : Files) (path : String) (src : String) : Preprocessed := Id.run do
  let defs := (o.values "D").map fun s => if s.contains '=' then s else s ++ "=1"
  let lines := lex path src
  let maxCfg := if o.has "force" then 4096 else if !defs.isEmpty && !o.has "max-configs" then 1
    else (o.val "max-configs").toNat?.getD 12
  let mut queue := [defs]
  let mut seen := [defs]
  let mut configs := []
  let mut diags : List Diag := []
  for _ in [:maxCfg] do
    let keys :: tail := queue | break
    queue := tail
    let mut st := start o path keys
    for file in o.values "include" do
      if let some body := lookup fs file then
        st := process o fs file (lex file body) st 40
    st := process o fs path lines st 40
    if st.bad && o.has "E" then
      configs := ({label := String.intercalate ";" keys, output := "\n"} : Config) :: configs
    else if !st.bad then
      let cfg : Config := { label := String.intercalate ";" keys
                            tokens := st.tokens.toList.map untag
                            output := render path st.tokens }
      configs := cfg :: configs
    for diag in st.diags.reverse do
      if !diags.any (fun x => x.id == diag.id && x.file == diag.file && x.line == diag.line) then
        diags := diag :: diags
    for choice in st.choices.reverse do
      let next := keys ++ [choice]
      if seen.length < maxCfg && !seen.any (·.contains choice) then
        queue := queue ++ [next]
        seen := next :: seen
  if !configs.isEmpty then diags := diags.filter (·.id != "preprocessorErrorDirective")
  return ⟨configs.reverse,diags.reverse⟩

end Ck.Pre

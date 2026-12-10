import Fine.Script
namespace Fine.Syntax

open Fine.Script

-- Raw word structure is kept until the parser knows whether a word is an
-- argument, an assignment or a redirect operand. Expansions never make tokens.
private inductive Part where
  | bare (c : Char)
  | lit (c : Char)
  | anchor
  | var (name : String) (quoted : Bool)
  | choose (name : String) (colon : Bool) (op : Char) (replacement : List Char) (quoted : Bool)
  | arith (body : List Char) (quoted : Bool)
  deriving Inhabited

private abbrev Word := List Part

private inductive ROp where
  | input | output | append | dup

private inductive Tok where
  | word (w : Word)
  | redir (fd : Nat) (op : ROp)
  | pipe | andIf | orIf | semi | nl

private inductive Quote where
  | off | single | double
  deriving Inhabited

private def blank (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n'
private def digit (c : Char) : Bool := '0' ≤ c && c ≤ '9'
private def identStart (c : Char) : Bool :=
  c == '_' || ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')
private def identChar (c : Char) : Bool := identStart c || digit c
private def dqEscape (c : Char) : Bool := c == '"' || c == '$' || c == '`' || c == '\\'

private structure Lex where
  q : Quote := .off
  w : Word := []                 -- in reverse order
  out : List Tok := []           -- likewise

private def Lex.add (s : Lex) (p : Part) : Lex := { s with w := p :: s.w }
private def Lex.flush (s : Lex) : Lex :=
  if s.w.isEmpty then s else { s with out := .word s.w.reverse :: s.out, w := [] }
private def Lex.emit (s : Lex) (t : Tok) : Lex :=
  let s := s.flush
  { s with out := t :: s.out }

-- Only literal, unquoted, *adjacent* digits qualify as an IO_NUMBER.
private def rawFd (rev : Word) : Option Nat := do
  if rev.isEmpty then none else
    let cs ← rev.reverse.mapM fun
      | .bare c => if digit c then some c else none
      | _ => none
    (String.ofList cs).toNat?

private def Lex.io (s : Lex) (fd : Nat) (op : ROp) : Lex :=
  if !s.w.isEmpty && (match s.out with | .redir _ _ :: _ => true | _ => false) then
    s.emit (.redir fd op)
  else match rawFd s.w with
  | none => s.emit (.redir fd op)
  | some n => { s with w := [], out := .redir n op :: s.out }

-- Lookahead across backslash-newline. The count is a raw source offset.
private def unsplice (cs : List Char) (n : Nat := 0) : Nat × List Char :=
  match cs with
  | '\\' :: '\n' :: rest => unsplice rest (n+2)
  | rest => (n, rest)

private def nameRun (cs : List Char) (acc : List Char := []) (n : Nat := 0) : String × Nat :=
  match cs with
  | '\\' :: '\n' :: rest => nameRun rest acc (n+2)
  | c :: rest =>
    if identChar c then nameRun rest (c :: acc) (n+1) else (String.ofList acc.reverse, n)
  | [] => (String.ofList acc.reverse, n)

private def arithBody (cs : List Char) (depth : Nat) (acc : List Char) (n : Nat) :
    Except String (List Char × Nat) :=
  match cs with
  | [] => .error "missing closing ))"
  | '\\' :: '\n' :: rest => arithBody rest depth acc (n+2)
  | '(' :: rest => arithBody rest (depth+1) ('(' :: acc) (n+1)
  | ')' :: rest =>
    match depth with
    | d+1 => arithBody rest d (')' :: acc) (n+1)
    | 0 =>
      let (k, tail) := unsplice rest
      match tail with
      | ')' :: _ => .ok (acc.reverse, n+k+2)
      | _ => .error "expected )) to close arithmetic expansion"
  | c :: rest => arithBody rest depth (c :: acc) (n+1)

private def specialParam (c : Char) : Bool :=
  digit c || ['*', '@', '#', '?', '-', '$', '!'].contains c

private def untilBrace : List Char → Nat → List Char → Nat → Except String (List Char × Nat)
  | [], _, _, _ => .error "missing closing }"
  | '\\' :: c :: rest, depth, acc, n => untilBrace rest depth (c :: '\\' :: acc) (n+2)
  | '$' :: '{' :: rest, depth, acc, n => untilBrace rest (depth+1) ('{' :: '$' :: acc) (n+2)
  | '}' :: rest, depth, acc, n =>
    if depth == 0 then .ok (acc.reverse,n+1) else untilBrace rest (depth-1) ('}' :: acc) (n+1)
  | c :: rest, depth, acc, n => untilBrace rest depth (c :: acc) (n+1)

private def dollar (cs : List Char) (quoted : Bool) : Except String (Part × Nat) := do
  let (k, tail) := unsplice cs
  match tail with
  | '{' :: rest =>
    let (l, body) := unsplice rest
    let c :: _ := body | .error "missing closing }"
    if c == '#' then
      let (name, n) := nameRun body.tail
      if (body.tail.drop n).head? == some '}' then return (.var ("#" ++ name) quoted, k+l+n+3)
    if specialParam c && body.tail.head? == some '}' then return (.var (String.singleton c) quoted,k+l+3)
    if !identStart c then throw "unsupported parameter expansion"
    let (name, n) := nameRun body
    match body.drop n with
    | '}' :: _ => return (.var name quoted, k+l+n+2)
    | [] => throw "missing closing }"
    | tail =>
      let (colon, tail) := if tail.head? == some ':' then (true,tail.tail) else (false,tail)
      let op :: after := tail | throw "missing closing }"
      if !['-','+','?','='].contains op then throw "unsupported parameter expansion"
      let (replacement,m) ← untilBrace after 0 [] 0
      return (.choose name colon op replacement quoted, k+l+n+2+(if colon then 1 else 0)+m)
  | '(' :: rest =>
    let (l, inner) := unsplice rest
    let '(' :: body := inner | .error "command substitution is not supported"
    let (expr, n) ← arithBody body 0 [] 0
    return (.arith expr quoted, k+l+n+2)
  | c :: _ =>
    if identStart c then
      let (name, n) := nameRun tail
      return (.var name quoted, k+n)
    if specialParam c then return (.var (String.singleton c) quoted, k+1)
    if !quoted && (c == '\'' || c == '"') then throw "unsupported dollar quoting"
    return (if quoted then .lit '$' else .bare '$', k)
  | [] => return (if quoted then .lit '$' else .bare '$', k)

-- Each step has already consumed c; it may consume additional raw input.
private def lexStep (shell : Bool) (s : Lex) (c : Char) (cs : List Char) :
    Except String (Lex × Nat) := do
  match s.q with
  | .single =>
    if c == '\'' then return ({ s with q := .off }, 0)
    return (s.add (.lit c), 0)
  | .double =>
    if c == '"' then return ({ s with q := .off }, 0)
    if c == '\\' then
      match cs with
      | '\n' :: _ => return (s, 1)
      | d :: _ => if dqEscape d then return (s.add (.lit d), 1)
      | [] => throw "missing closing quote"
    if shell && c == '$' then
      let (p, k) ← dollar cs true
      return (s.add p, k)
    if shell && c == '`' then throw "command substitution is not supported"
    return (s.add (.lit c), 0)
  | .off =>
    if c == '\'' then return ({ s with q := .single, w := .anchor :: s.w }, 0)
    if c == '"' then return ({ s with q := .double, w := .anchor :: s.w }, 0)
    if c == '\\' then
      match cs with
      | '\n' :: _ => return (s, 1)
      | d :: _ => return (s.add (.lit d), 1)
      | [] =>
        if shell then throw "incomplete escape"
        return (s.add (.lit c), 0)
    if c == '#' && s.w.isEmpty then return (s, (cs.takeWhile (· != '\n')).length)
    if shell && c == '\n' then return (s.emit .nl, 0)
    if blank c then return (s.flush, 0)
    if !shell then return (s.add (.bare c), 0)
    match c with
    | '$' =>
      let (p, k) ← dollar cs false
      return (s.add p, k)
    | '`' => throw "command substitution is not supported"
    | '(' | ')' => throw "shell grouping and subshells are not supported"
    | ';' => return (s.emit .semi, 0)
    | '&' =>
      let (k, tail) := unsplice cs
      let '&' :: _ := tail | .error "background commands are not supported"
      return (s.emit .andIf, k+1)
    | '|' =>
      let (k, tail) := unsplice cs
      match tail with
      | '|' :: _ => return (s.emit .orIf, k+1)
      | '&' :: _ => throw "unsupported |& operator"
      | _ => return (s.emit .pipe, k)
    | '<' =>
      let (k, tail) := unsplice cs
      match tail with
      | '<' :: _ => throw "here-documents and here-strings are not supported"
      | '>' :: _ => throw "read-write redirects are not supported"
      | '&' :: _ => return (s.io 0 .dup, k+1)
      | _ => return (s.io 0 .input, k)
    | '>' =>
      let (k, tail) := unsplice cs
      match tail with
      | '>' :: _ => return (s.io 1 .append, k+1)
      | '&' :: _ => return (s.io 1 .dup, k+1)
      | '|' :: _ => return (s.io 1 .output, k+1)
      | _ => return (s.io 1 .output, k)
    | _ => return (s.add (.bare c), 0)

private def lexLoop (shell : Bool) (s : Lex) (cs : List Char) : Except String (List Tok) := do
  match cs with
  | [] =>
    match s.q with
    | .off => return s.flush.out.reverse
    | _ => throw "missing closing quote"
  | c :: rest =>
    let (next, k) ← lexStep shell s c rest
    lexLoop shell next (rest.drop k)
termination_by cs.length
decreasing_by simp; omega

private def tokenize (shell : Bool) (s : String) : Except String (List Tok) :=
  let cs := s.toList
  if cs.contains (Char.ofNat 0) then .error "NUL in command string" else lexLoop shell {} cs

private def plainText (w : Word) : String :=
  String.ofList (w.filterMap fun | .bare c | .lit c => some c | _ => none)

-- Shell-word splitting for direct execution and custom shell argv. In this
-- mode redirection/control characters and dollar signs are ordinary text.
def words (s : String) : Except String (List String) := do
  let ts ← tokenize false s
  return ts.filterMap fun | .word w => some (plainText w) | _ => none


-- None in a binding means its value depends on the outcome of an earlier
-- guarded assignment or redirection. Do not guess it during eager expansion.
private abbrev Scope := List (String × Option String)

private def lookup (name : String) : Scope → Except String (Option String)
  | [] => .ok none
  | (key, val) :: rest =>
    if key != name then lookup name rest else
    match val with
    | none => .error ("value of " ++ name ++ " depends on command execution")
    | some s =>
      if s.toList.contains (Char.ofNat 0) then .error ("NUL in variable " ++ name)
      else .ok (some s)

private def hexVal (c : Char) : Option Nat :=
  if digit c then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (10 + c.toNat - 'a'.toNat)
  else if 'A' ≤ c && c ≤ 'F' then some (10 + c.toNat - 'A'.toNat)
  else none

private def magnitude (cs : List Char) : Except String Int := do
  let (base, ds) : Nat × List Char :=
    match cs with
    | '0' :: 'x' :: rest | '0' :: 'X' :: rest => (16, rest)
    | '0' :: _ => (8, cs)
    | _ => (10, cs)
  if ds.isEmpty then throw "missing arithmetic operand"
  let n ← ds.foldlM (init := 0) fun acc c => do
    let some d := hexVal c | throw "invalid arithmetic integer"
    if d ≥ base then throw "invalid arithmetic digit"
    return acc * base + d
  return Int.ofNat n

private def arithVar (scope : Scope) (name : String) : Except String Int := do
  let s := (← lookup name scope).getD ""
  let ds := ((s.toList.dropWhile blank).reverse.dropWhile blank).reverse
  match ds with
  | [] => return 0
  | '+' :: rest => magnitude rest
  | '-' :: rest => return -(← magnitude rest)
  | _ => magnitude ds

private inductive AOp where
  | left | pos | neg | add | sub | mul | div | rem

private def precedence : AOp → Nat
  | .left => 0
  | .add | .sub => 1
  | .mul | .div | .rem => 2
  | .pos | .neg => 3

private def reduceOne (op : AOp) (vs : List Int) : Except String (List Int) :=
  match op, vs with
  | .pos, v :: rest => .ok (v :: rest)
  | .neg, v :: rest => .ok ((-v) :: rest)
  | .add, b :: a :: rest => .ok ((a+b) :: rest)
  | .sub, b :: a :: rest => .ok ((a-b) :: rest)
  | .mul, b :: a :: rest => .ok ((a*b) :: rest)
  | .div, b :: a :: rest =>
    if b == 0 then .error "division by zero" else .ok (a.tdiv b :: rest)
  | .rem, b :: a :: rest =>
    if b == 0 then .error "division by zero" else .ok (a.tmod b :: rest)
  | _, _ => .error "missing arithmetic operand"

private def reduceTo (p : Nat) (ops : List AOp) (vs : List Int) :
    Except String (List AOp × List Int) := do
  match ops with
  | [] => return ([], vs)
  | op :: rest =>
    if p ≤ precedence op then reduceTo p rest (← reduceOne op vs)
    else return (ops, vs)

private structure Calc where
  wantVal : Bool := true
  vs : List Int := []
  ops : List AOp := []

private def calcStep (scope : Scope) (s : Calc) (c : Char) (cs : List Char) :
    Except String (Calc × Nat) := do
  if blank c then return (s, 0)
  if (c == '+' || c == '-') && cs.head? == some c then
    throw "increment and decrement are not supported"
  if s.wantVal then
    if c == '(' then return ({ s with ops := .left :: s.ops }, 0)
    if c == '+' || c == '-' then
      return ({ s with ops := (if c == '-' then .neg else .pos) :: s.ops }, 0)
    let (v, n) ← (do
      if digit c || identStart c then
        let (token, n) := nameRun cs [c]
        let v ← if digit c then magnitude token.toList else arithVar scope token
        return (v, n)
      if c == '$' then
        let (.var name _, n) ← dollar cs false | throw "unsupported arithmetic parameter"
        return (← arithVar scope name, n)
      throw "expected arithmetic operand" : Except String (Int × Nat))
    return ({ s with wantVal := false, vs := v :: s.vs }, n)
  if c == ')' then
    let (ops, vs) ← reduceTo 1 s.ops s.vs
    let .left :: rest := ops | throw "unexpected arithmetic )"
    return (⟨false, vs, rest⟩, 0)
  let op ← (match c with
    | '+' => .ok .add | '-' => .ok .sub | '*' => .ok .mul
    | '/' => .ok .div | '%' => .ok .rem
    | _ => .error "unsupported arithmetic operator" : Except String AOp)
  let (ops, vs) ← reduceTo (precedence op) s.ops s.vs
  return (⟨true, vs, op :: ops⟩, 0)

private def calculate (scope : Scope) (s : Calc) (cs : List Char) : Except String Int := do
  match cs with
  | [] =>
    if s.wantVal then throw "missing arithmetic operand"
    let (ops, vs) ← reduceTo 1 s.ops s.vs
    if !ops.isEmpty then throw "unclosed arithmetic parenthesis"
    let [v] := vs | throw "invalid arithmetic expression"
    return v
  | c :: rest =>
    let (next, n) ← calcStep scope s c rest
    calculate scope next (rest.drop n)
termination_by cs.length
decreasing_by simp; omega

private inductive Use where
  | arg | path | assignment
  deriving BEq

-- The Bool marks characters that may still be active pathname metacharacters.
-- A standalone "[" (e.g. the test utility) is not a bracket pattern.
private def pathPattern (cs : List (Char × Bool)) (bracket : Nat := 0) : Bool :=
  match cs with
  | [] => false
  | (c, active) :: rest =>
    if active && (c == '*' || c == '?' || (c == ']' && bracket ≥ 2)) then true
    else if c == '/' then pathPattern rest 0
    else if bracket > 0 then pathPattern rest (bracket+1)
    else pathPattern rest (if active && c == '[' then 1 else 0)

private structure Fields where
  chars : List (Char × Bool) := []
  present : Bool := false
  pendingWS : Bool := false
  rev : List String := []

private def Fields.finish (s : Fields) (force : Bool := false) : Except String Fields := do
  if !s.present && !force then return { s with pendingWS := false }
  let cs := s.chars.reverse
  return { rev := (String.ofList (cs.map Prod.fst)) :: s.rev }

private def Fields.keep (s : Fields) : Except String Fields := do
  let s ← if s.pendingWS then s.finish else .ok s
  return { s with present := true }

private def Fields.put (s : Fields) (c : Char) (active : Bool) : Except String Fields := do
  let s ← s.keep
  return { s with chars := (c, active) :: s.chars }

private def insertValue (s : Fields) (scope : Scope) (use : Use) (v : String) (quoted : Bool) :
    Except String Fields := do
  if quoted || use != .arg then
    let s ← s.keep
    return v.toList.foldl (fun f c => { f with chars := (c, false) :: f.chars }) s
  if v.isEmpty then return s
  let ifs := ((← lookup "IFS" scope).getD " \t\n").toList
  v.toList.foldlM (init := s) fun f c =>
    if !ifs.contains c then f.put c true
    else if blank c then .ok { f with pendingWS := true }
    else f.finish true

private def tildeEnd (use : Use) (ps : Word) : Bool :=
  match ps with
  | [] | .bare '/' :: _ => true
  | .bare ':' :: _ => use == .assignment
  | _ => false

-- A quote anywhere in the tilde prefix disables tilde expansion, even when
-- the leading tilde itself is unquoted (e.g. ~"alice"/bin).
private def quotedTildePrefix (use : Use) : Word → Bool
  | [] | .bare '/' :: _ => false
  | .bare c :: rest =>
    if use == .assignment && c == ':' then false else quotedTildePrefix use rest
  | .anchor :: _ | .lit _ :: _ => true
  | .var _ q :: rest | .choose _ _ _ _ q :: rest | .arith _ q :: rest => q || quotedTildePrefix use rest

private def parameter (scope : Scope) (name : String) : Except String String := do
  if name.startsWith "#" && name.length > 1 then
    return toString ((← lookup (name.drop 1).toString scope).getD "").length
  return (← lookup name scope).getD ""

private def selection (scope : Scope) (name : String) (colon : Bool) (op : Char) :
    Except String (Option String) := do
  let v ← lookup name scope
  let set := v.isSome && (!colon || v != some "")
  if op == '+' then return (if set then none else some "")
  if set then return v
  if op == '?' then throw ("parameter " ++ name ++ " is not set")
  return none

private def replacementText : Nat → Scope → List Char → Except String String
  | _, _, [] => .ok ""
  | 0, _, cs => .ok (String.ofList cs)
  | n+1, scope, '$' :: cs => do
    let (p,k) ← dollar cs true
    let v ← match p with
      | .var name _ => parameter scope name
      | .arith body _ => toString <$> calculate scope {} body
      | .choose name colon op sub _ => do
        let val ← selection scope name colon op
        match val with
        | some s => pure s
        | none => replacementText n scope sub
      | _ => pure "$"
    return v ++ (← replacementText n scope (cs.drop k))
  | n+1, scope, '\\' :: c :: cs => return String.singleton c ++ (← replacementText n scope cs)
  | n+1, scope, c :: cs => return String.singleton c ++ (← replacementText n scope cs)

private def renderLoop (scope : Scope) (use : Use) (s : Fields) (atTilde : Bool) (w : Word) :
    Except String (List String) := do
  match w with
  | [] => return (← s.finish).rev.reverse
  | .bare c :: rest =>
    if atTilde && c == '~' && tildeEnd use rest then
      let some h ← lookup "HOME" scope | throw "HOME is not set for tilde expansion"
      renderLoop scope use (← insertValue s scope use h true) false rest
    else
      if atTilde && c == '~' && !quotedTildePrefix use rest then
        throw "named-user tilde expansion is not supported"
      let s ← s.put c (use == .arg)
      renderLoop scope use s (use == .assignment && c == ':') rest
  | .anchor :: rest => renderLoop scope use (← s.keep) false rest
  | .lit c :: rest => renderLoop scope use (← s.put c false) false rest
  | .var name q :: rest =>
    let v ← parameter scope name
    renderLoop scope use (← insertValue s scope use v q) false rest
  | .choose name colon op sub q :: rest =>
    let val ← selection scope name colon op
    let v ← match val with
      | some s => pure s
      | none => replacementText sub.length scope sub
    renderLoop scope use (← insertValue s scope use v q) false rest
  | .arith body q :: rest =>
    let n ← calculate scope {} body
    renderLoop scope use (← insertValue s scope use (toString n) q) false rest

private def render (scope : Scope) (use : Use) (w : Word) : Except String (List String) :=
  renderLoop scope use { present := use != .arg } true w

private def scalar (scope : Scope) (use : Use) (w : Word) : Except String String := do
  let [v] ← render scope use w | throw "expected a single word"
  return v

private def assignTail (cs : List Char) : Word → Option (String × Word)
  | .bare '=' :: rest => some (String.ofList cs.reverse, rest)
  | .bare c :: rest => if identChar c then assignTail (c :: cs) rest else none
  | _ => none

private def assignment? : Word → Option (String × Word)
  | .bare c :: rest => if identStart c then assignTail [c] rest else none
  | _ => none

private def reserved (w : Word) : Bool :=
  match w.mapM (fun | .bare c => some c | _ => none) with
  | none => false
  | some cs =>
    ["if", "then", "else", "elif", "fi", "do", "done", "while", "until",
     "for", "case", "esac", "in", "{", "}", "!", "[[", "]]"].contains (String.ofList cs)

private def makeRedir (fd : Nat) (op : ROp) (target : String) : Except String Redir :=
  match op with
  | .input => .ok (.readFile fd target)
  | .output => .ok (.writeFile fd target false)
  | .append => .ok (.writeFile fd target true)
  | .dup =>
    match target.toNat? with
    | some n => .ok (.dupFd fd n)
    | none => .error "descriptor duplication requires a numeric source fd"

private structure Building where
  argsRev : List String := []
  envRev : Env := []
  redirsRev : List Redir := []
  rhsEnv : Option Scope := none
  sawWord : Bool := false
  target : Option (Nat × ROp) := none

private def Building.started (b : Building) : Bool :=
  b.sawWord || !b.envRev.isEmpty || !b.redirsRev.isEmpty

private def Building.command (b : Building) : Except String Cmd := do
  if b.target.isSome then throw "missing redirection target"
  if !b.started then throw "expected a command"
  return ⟨b.argsRev.reverse, b.envRev.reverse, b.redirsRev.reverse⟩

private def Building.word (b : Building) (scope : Scope) (w : Word) : Except String Building := do
  if let some (fd, op) := b.target then
    let r ← makeRedir fd op (← scalar scope .path w)
    return { b with target := none, redirsRev := r :: b.redirsRev }
  if !b.sawWord then
    if let some (name, rhs) := assignment? w then
      let localEnv := b.rhsEnv.getD scope
      let value ← scalar localEnv .assignment rhs
      return { b with envRev := (name, value) :: b.envRev,
                      rhsEnv := some ((name, some value) :: localEnv) }
    if reserved w then throw ("unsupported shell reserved word: " ++ plainText w)
  -- Prefix assignments go in Cmd.env; they do not affect expansion of argv.
  let args ← render scope .arg w
  return { b with sawWord := true, argsRev := args.reverse ++ b.argsRev }

private structure Parsing where
  scope : Scope
  doneRev : List Chain := []
  guard : Guard := .always
  stagesRev : List Cmd := []
  cmd : Building := {}

private def Parsing.finish (p : Parsing) (nextGuard : Guard) : Except String Parsing := do
  let cmd ← p.cmd.command
  let chain : Chain := ⟨p.guard, (cmd :: p.stagesRev).reverse⟩
  -- An unconditional standalone assignment persists. Pipelines don't export
  -- assignments. A conditional/redirected assignment can depend on runtime.
  let scope := if p.stagesRev.isEmpty && cmd.args.isEmpty then
      let certain := p.guard == .always && cmd.redirs.isEmpty
      p.cmd.envRev.map (fun (k, v) => (k, if certain then some v else none)) ++ p.scope
    else p.scope
  return { scope := scope, doneRev := chain :: p.doneRev, guard := nextGuard }

private def Parsing.step (p : Parsing) (t : Tok) : Except String Parsing := do
  match t with
  | .word w => return { p with cmd := ← p.cmd.word p.scope w }
  | .redir fd op =>
    if p.cmd.target.isSome then throw "missing redirection target"
    return { p with cmd := { p.cmd with target := some (fd, op) } }
  | .pipe =>
    let cmd ← p.cmd.command
    return { p with stagesRev := cmd :: p.stagesRev, cmd := {} }
  | .andIf => p.finish .onSuccess
  | .orIf => p.finish .onFailure
  | .semi => p.finish .always
  | .nl =>
    if p.cmd.target.isSome then throw "missing redirection target"
    if p.cmd.started then p.finish .always else return p

-- Parse the non-interactive command subset. Input bindings are used for
-- expansion, not copied into each Cmd.env. Guards, pipeline stages and all
-- descriptor changes retain source order; no command or shell is invoked.
def script (env : Env) (s : String) : Except String (List Chain) := do
  let ts ← tokenize true s
  let init : Parsing := { scope := env.map (fun (k, v) => (k, some v)) }
  let p ← ts.foldlM Parsing.step init
  if p.cmd.started || p.cmd.target.isSome then
    return (← p.finish .always).doneRev.reverse
  if !p.stagesRev.isEmpty || p.guard != .always then throw "expected a command"
  return p.doneRev.reverse

end Fine.Syntax

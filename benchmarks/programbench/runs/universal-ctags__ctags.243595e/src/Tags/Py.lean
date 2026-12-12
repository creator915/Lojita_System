import Tags.Types
namespace Tags.Py
open Tags.Types

/-- Depth at a bracket is the depth on its *outside*. This lets all
    statement parsers skip nested expressions without reparsing them. -/
structure Tok where
  txt : String
  line : Nat
  depth : Nat
  gap : Bool
  deriving Inhabited

def Tok.isName (t : Tok) : Bool :=
  match t.txt.toList with
  | [] => false
  | c :: _ => isIdent c && !c.isDigit

structure Lex where
  rev : List Tok := []
  indent : Nat := 0
  depth : Nat := 0
  gap : Bool := false
  continued : Bool := false
  quote : Option Char := none
  triple : Bool := false
  literal : String := ""
  first : Nat := 0
  deriving Inhabited

def emitTok (l : Lex) (txt : String) (line : Nat) : Lex :=
  let d := if [")", "]", "}"].contains txt then l.depth - 1 else l.depth
  let next := if ["(", "[", "{"].contains txt then d + 1 else d
  { l with rev := ⟨txt, line, d, l.gap⟩ :: l.rev, gap := false, depth := next }

def indentation (cs : List Char) : Nat := Id.run do
  let mut n := 0
  for c in cs do
    if c == ' ' then n := n + 1
    else if c == '\t' then n := n + (8 - n % 8)
    else if c == '\x0c' then n := 0
    else break
  return n

def lexLine (prev : Lex) (s : String) (line : Nat) : Lex := Id.run do
  let mut cs := s.toList
  let mut l := { prev with continued := false, gap := prev.quote.isNone }
  if prev.rev.isEmpty && prev.quote.isNone && !prev.continued then
    l := { l with indent := indentation cs }
  -- At least one character is consumed on every iteration.
  for _ in [:cs.length] do
    let c :: rest := cs | break
    cs := rest
    if let some q := l.quote then
      let str := l.literal.push c
      if c == '\\' then
        if let a :: tail := rest then
          l := { l with literal := str.push a }
          cs := tail
        else
          l := { l with continued := true, literal := str }
      else if c == q && (!l.triple || rest.take 2 == [q,q]) then
        let value := if l.triple then (str.push q).push q else str
        if l.triple then cs := rest.drop 2
        l := emitTok { l with quote := none, literal := "" } value l.first
      else
        l := { l with literal := str }
    else if c == '#' then break
    else if c.isWhitespace then l := { l with gap := true }
    else if c == '\\' && rest.isEmpty then
      l := { l with continued := true }
    else if c == '\'' || c == '"' then
      let triple := rest.take 2 == [c,c]
      if triple then cs := rest.drop 2
      l := { l with quote := some c, triple := triple, first := line,
                    literal := String.ofList (if triple then [c,c,c] else [c]) }
    else if isIdent c then
      let w := rest.takeWhile isIdent
      cs := rest.drop w.length
      l := emitTok l (String.ofList (c :: w)) line
    else
      let pair := String.ofList [c, rest.headD ' ']
      if ["==", "<=", ">=", "!=", ":=", "->", "**", "//", "+=", "-=", "*=", "/=",
          "%=", "&=", "|=", "^=", "@="].contains pair then
        cs := rest.drop 1
        l := emitTok l pair line
      else
        l := emitTok l (String.singleton c) line
  if l.quote.isSome then
    if l.triple || l.continued then
      l := { l with literal := l.literal.push ' ' }
    else
      l := emitTok { l with quote := none, literal := "" } l.literal l.first
  return l

abbrev Tokens := List Tok

def starts (xs : Tokens) (s : String) : Bool :=
  xs.head?.any (·.txt == s)

def Tok.atSep (depth : Nat) (sep : String) (x : Tok) : Bool :=
  x.depth == depth && x.txt == sep

def before (xs : Tokens) (sep : String) (d := 0) : Tokens :=
  xs.takeWhile (fun t => !t.atSep d sep)

def after (xs : Tokens) (sep : String) (d := 0) : Tokens :=
  (xs.dropWhile (fun t => !t.atSep d sep)).drop 1

def splitAtLevel (xs : Tokens) (sep : String) (d := 0) : List Tokens := Id.run do
  let mut rev := []
  let mut curr := []
  -- Commas in a lambda's argument list aren't parameter separators.
  let mut lambdas := 0
  for x in xs do
    if sep == "," && x.atSep d "lambda" then lambdas := lambdas + 1
    if x.atSep d ":" then lambdas := lambdas - 1
    if lambdas == 0 && x.atSep d sep then
      rev := curr.reverse :: rev
      curr := []
    else
      curr := x :: curr
  return (curr.reverse :: rev).reverse

def render (xs : Tokens) (paramDepth : Option Nat := none) : String := Id.run do
  let mut str := ""
  for t in xs do
    if !str.isEmpty && t.gap && !(paramDepth == some t.depth && t.txt == "=") then
      str := str.push ' '
    str := str ++ t.txt
  return str

def typeRef (xs : Tokens) : String :=
  if xs.isEmpty then "" else "typename:" ++ render xs

structure Frame where
  indent : Nat
  index : Nat
  scope : String
  kind : String
  deriving Inhabited

structure Parser where
  out : Array Tag := #[]
  stack : List Frame := []
  lastLine : Nat := 0
  decorators : List String := []
  deriving Inhabited

def Parser.scope (p : Parser) : String :=
  (p.stack.head?.map (·.scope)).getD ""

def Parser.parentKind (p : Parser) : String :=
  (p.stack.head?.map (·.kind)).getD ""

def Parser.inFunction (p : Parser) : Bool :=
  p.parentKind == "function" || p.parentKind == "member"

def Parser.add (p : Parser) (t : Tag) : Parser :=
  { p with out := p.out.push t }

def Parser.dedent (p : Parser) (indent : Nat) : Parser := Id.run do
  let last := p.lastLine
  let frames := p.stack
  let ds := p.decorators
  let mut stack := frames
  let mut out := p.out
  for fr in frames do
    if indent > fr.indent then break
    out := out.modify fr.index fun t => { t with endLine := last }
    stack := stack.drop 1
  return ⟨out, stack, last, ds⟩

def definition (p : Parser) (n : Tok) (k : String) : Tag :=
  let acc :=
    if p.inFunction then "private"
    else if n.txt.startsWith "__" && n.txt.endsWith "__" then "public"
    else if n.txt.startsWith "__" && p.parentKind == "class" then "private"
    else if n.txt.startsWith "_" then "protected"
    else "public"
  { tag n.txt n.line k with
    scope := p.scope, scopeKind := p.parentKind,
    file := acc == "private", access := acc }

def parameters (p : Parser) (args : Tokens) : Parser := Id.run do
  let ctx := { p with out := #[] }
  let mut state := p
  for arg in splitAtLevel args "," 1 do
    let lhs := before arg "=" 1
    let some n := (lhs.dropWhile fun t => t.txt == "*" || t.txt == "**").head? | continue
    if n.isName && n.depth == 1 then
      let ty := typeRef (after lhs ":" 1)
      state := state.add { definition ctx n "z" with typeref := ty }
  return state

def functionKind (p : Parser) : String :=
  if p.parentKind == "class" then "m" else "f"

def header (kinds : String) (p : Parser) (indent : Nat) (xs : Tokens) : Parser := Id.run do
  let kw :: n :: body := xs | return p
  if !n.isName then return p
  let cls := kw.txt == "class"
  if !(kinds.contains (if cls then 'c' else 'f')) then return p
  let k := if cls then "c" else functionKind p
  let kind := if cls then "class" else if k == "m" then "member" else "function"
  let group := body.dropWhile (fun x => !x.atSep 0 "(")
  if !cls && group.isEmpty then return p
  let args := before (group.drop 1) ")"
  let sig := render (group.take (args.length + 2)) (if cls || !kinds.contains 'z' then none else some 1)
  let bases := trim (drop (take sig (sig.length - 1)) 1)
  let ty := typeRef (after (after group ")") "->")
  let fields := if p.decorators.isEmpty then []
                else [("decorators", String.intercalate "," p.decorators.reverse)]
  let t := { definition p n k with
    signature := if cls then "" else sig
    inherits := if cls then bases else ""
    typeref := if cls then "" else ty
    fields }
  let frame : Frame := ⟨indent, p.out.size, joinScope p.scope n.txt, kind⟩
  let next := { p.add t with stack := frame :: p.stack }
  return if cls then next else parameters next args

def moduleName (xs : Tokens) : String :=
  String.join (xs.map (·.txt))

def imports (p : Parser) (xs : Tokens) : Parser := Id.run do
  let fromMod := starts xs "from"
  let modTokens := before (xs.drop 1) "import"
  let mod := if fromMod then moduleName modTokens else ""
  let ctx := { p with out := #[] }
  let mut state := p
  if fromMod then
    let some m := modTokens.head? | return p
    if !xs.any (·.txt == "import") then return p
    state := state.add { tag mod m.line "i" with role := "namespace" }
  let items := (after xs "import").filter fun t => t.txt != "(" && t.txt != ")"
  let d := (items.head?.map (·.depth)).getD 0
  for item in splitAtLevel items "," d do
    let some n := item.head? | continue
    if !n.isName then continue
    let name := moduleName (before item "as" d)
    let alias := (after item "as" d).head?
    let role := if alias.isSome then "indirectlyImported" else "imported"
    let k := if fromMod then "Y" else "i"
    state := state.add { tag name n.line k with
      scope := mod, scopeKind := if fromMod then "module" else "", role }
    if let some a := alias then
      let ref := (if fromMod then "unknown:" else "module:") ++ name
      let defn := definition ctx a (if fromMod then "Y" else "I")
      state := state.add { defn with fields := [("nameref", ref)] }
  return state

/-- Extract bare binding targets, not attribute writes or index expressions.
    Parenthesized and list unpacking can be nested. -/
def targets (xs : Tokens) : List Tok := Id.run do
  let mut names := []
  let mut head := true
  let mut good := true
  let mut level := 0
  let mut candidate : Option Tok := none
  for t in xs do
    if t.depth > level then continue
    if t.txt == "," || t.depth < level then
      level := t.depth
      if let some n := candidate then
        if good then names := n :: names
      candidate := none
      head := t.txt == ","
      good := head
    else if head && (t.txt == "(" || t.txt == "[") then
      level := level + 1
    else if head && t.txt == "*" then
      continue
    else if head && t.isName then
      candidate := some t
      head := false
    else
      head := false
      good := false
  if let some n := candidate then
    if good then names := n :: names
  return names.reverse

def bindings (p : Parser) (xs : Tokens) : Parser := Id.run do
  let parts := splitAtLevel xs "="
  let standalone := parts.length == 1
  if standalone then return p
  -- Keep only the scope metadata while pushing to the output array.
  let ctx := { p with out := #[] }
  let mut state := p
  let mut rest := parts
  for lhs in parts do
    rest := rest.drop 1
    if rest.isEmpty && !standalone then break
    let rhs := rest.headD []
    let lam := starts rhs "lambda"
    let names := targets (before lhs ":")
    let ty := typeRef (after lhs ":")
    let k := if lam then functionKind ctx else if ctx.inFunction then "l" else "v"
    let sig := if lam then
        "(" ++ render (before (after xs "lambda") ":") ++ ")"
      else ""
    for n in names do
      state := state.add { definition ctx n k with typeref := ty, signature := sig }
    if lam then break
  return state

def simple (p : Parser) (xs : Tokens) : Parser := Id.run do
  let n :: rest := xs | return p
  if n.txt == "import" || n.txt == "from" then return imports p xs
  if ["del", "return", "assert", "raise", "yield", "global", "nonlocal", "lambda",
      "pass", "break", "continue", "await"].contains n.txt then return p
  if n.txt == "type" && rest.head?.any Tok.isName && rest.any (·.atSep 0 "=") then
    return p.add (definition p (rest.headD default) (if p.inFunction then "l" else "v"))
  return bindings p xs

/-- Dedent only on logical lines. A semicolon starts another simple
    statement but never closes a surrounding one-line suite. -/
def statement (kinds : String) (prev : Parser) (l : Lex) (last : Nat) : Parser := Id.run do
  let xs := l.rev.reverse
  if xs.isEmpty then return prev
  let mut p := { prev.dedent l.indent with lastLine := last }
  if starts xs "@" then
    return { p with decorators := render (xs.drop 1) :: p.decorators }
  let xs := if starts xs "async" then xs.drop 1 else xs
  let some kw := xs.head? | return { p with decorators := [] }
  let mut body := xs
  if kw.txt == "def" || kw.txt == "class" then
    p := header kinds p l.indent (before xs ":")
    body := after xs ":"
  else if ["if", "elif", "else", "try", "except", "finally", "while", "for", "with"].contains kw.txt ||
          (["match", "case"].contains kw.txt && xs.any (·.atSep 0 ":") &&
            !(starts (xs.drop 1) ":")) then
    body := after xs ":"
  p := { p with decorators := [] }
  for stmt in splitAtLevel body ";" do
    p := simple p stmt
  return p

def parse (s : Src) : List Tag := Id.run do
  let mut p : Parser := {}
  let mut l : Lex := {}
  for i in [:s.lines.size] do
    l := lexLine l s.lines[i]! (i+1)
    if l.depth == 0 && l.quote.isNone && !l.continued then
      p := statement s.kinds p l (i+1)
      l := {}
  if !l.rev.isEmpty then
    p := statement s.kinds p l s.lines.size
  if !s.content.endsWith "\n" then return p.out.toList
  return (p.dedent 0).out.toList

end Tags.Py

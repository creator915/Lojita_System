import LJ.Types
namespace LJ.Parse
open LJ.Types

abbrev Err := Nat × String
abbrev Chars := List Char

structure Token where
  line : Nat
  kind : String
  raw : String
  value : V := .nil
  deriving Inhabited

def nl : Char := '\n'

-- Treat CR, LF and either pair as a single line break, even in long strings.
def normalize (xs : Chars) (acc : Chars) : Chars :=
  match xs with
  | '\n'::'\r'::ys | '\r'::'\n'::ys => normalize ys (nl::acc)
  | '\r'::ys => normalize ys (nl::acc)
  | c::ys => normalize ys (c::acc)
  | [] => acc.reverse

def blank (c : Char) : Bool := c == ' ' || (9 ≤ c.toNat && c.toNat ≤ 13)
def alpha (c : Char) : Bool := c.isAlpha || c == '_' || c.toNat ≥ 128
def ident (c : Char) : Bool := alpha c || c.isDigit

def splitChars (p : Char → Bool) (xs : Chars) (acc : Chars := []) : Chars × Chars :=
  match xs with
  | [] => (acc.reverse, [])
  | c::ys => if p c then splitChars p ys (c::acc) else (acc.reverse,xs)

def countNL (xs : Chars) (l : Nat) := xs.foldl (fun n c => if c == nl then n+1 else n) l

def keywords := ["and","break","do","else","elseif","end","false","for","function",
  "if","in","local","nil","not","or","repeat","return","then","true","until","while"]

def sep (c : Char) (xs : Chars) : Option (Nat × Chars) :=
  let (eqs,rest) := splitChars (· == '=') xs
  match rest with
  | d::ys => if d == c then some (eqs.length,ys) else none
  | [] => none

abbrev Scanned := Except Err (String × Nat × Chars)

def longText (comment : Bool) (depth : Nat) (l : Nat) (xs acc : Chars) : Scanned :=
  match xs with
  | [] => .error (l, if comment then "unfinished long comment near '<eof>'"
                    else "unfinished long string near '<eof>'")
  | c::ys =>
    if c == ']' then
      match sep ']' ys with
      | some (d,zs) => if d == depth then .ok (String.ofList acc.reverse,l,zs)
                       else longText comment depth l ys (c::acc)
      | none => longText comment depth l ys (c::acc)
    else longText comment depth (if c == nl then l+1 else l) ys (if comment then [] else c::acc)

def longStart (com : Bool) (d l : Nat) (xs : Chars) : Scanned :=
  match xs with
  | '\n'::ys => longText com d (l+1) ys []
  | _ => longText com d l xs []

def hexVal (c : Char) : Nat :=
  if c.isDigit then c.toNat - 48
  else if 'a' ≤ c.toLower && c.toLower ≤ 'f' then c.toLower.toNat - 87 else 16

def decimalEscape (c : Char) (xs : Chars) : Nat × Chars := Id.run do
  let mut v := hexVal c
  let mut rest := xs
  for _ in [:2] do
    if let d::ys := rest then
      if d.isDigit then
        v := v*10 + hexVal d
        rest := ys
  return (v,rest)

def escapes : List (Char × Char) :=
  [('a',Char.ofNat 7),('b',Char.ofNat 8),('f',Char.ofNat 12),('n',nl),('r','\r'),
   ('t','\t'),('v',Char.ofNat 11),('\\','\\'),('\'','\''),('"','"'),(nl,nl)]

def shortText (q : Char) : Nat → Nat → Chars → Chars → Scanned
  | 0,l,_,_ | _,l,[],_ | _,l,['\\'],_ => .error (l,"unfinished string near '<eof>'")
  | n+1,l,'\\'::c::xs,acc =>
    let bad := Except.error (l, "invalid escape sequence near '" ++ String.ofList (q::acc.reverse) ++ "'")
    if c == 'z' then
      let (ws,rest) := splitChars blank xs
      shortText q n (countNL ws l) rest acc
    else if c == 'x' then
      match xs with
      | a::b::ys =>
        if hexVal a < 16 && hexVal b < 16 then
          shortText q n l ys (Char.ofNat (16*hexVal a + hexVal b)::acc)
        else bad
      | _ => bad
    else if c == 'u' then
      match xs with
      | '{'::ys =>
        let (ds,rest) := splitChars (fun d => hexVal d < 16) ys
        let v := ds.foldl (fun i d => 16*i + hexVal d) 0
        match rest with
        | '}'::zs =>
          if ds.isEmpty || v > 0x10ffff || (0xd800 ≤ v && v ≤ 0xdfff) then bad
          else
            let bs := (String.singleton (Char.ofNat v)).toUTF8.data.toList
            shortText q n l zs (bs.foldl (fun a b => Char.ofNat b.toNat :: a) acc)
        | _ => bad
      | _ => bad
    else if c.isDigit then
      let (v,rest) := decimalEscape c xs
      if v > 255 then bad else shortText q n l rest (Char.ofNat v::acc)
    else
      match escapes.lookup c with
      | some d => shortText q n (if c == nl then l+1 else l) xs (d::acc)
      | none => bad
  | n+1,l,c::xs,acc =>
    if c == q then .ok (String.ofList acc.reverse,l,xs)
    else if c == nl then .error (l,"unfinished string near '" ++ String.ofList (q::acc.reverse) ++ "'")
    else shortText q n l xs (c::acc)

def numeral (exp : Char) (xs acc : Chars) : String × Chars :=
  match xs with
  | [] => (String.ofList acc.reverse,[])
  | c::ys =>
    if ident c || c == '.' ||
       ((c == '-' || c == '+') && (acc.headD ' ').toLower == exp) then numeral exp ys (c::acc)
    else (String.ofList acc.reverse,xs)

def symbol (c : Char) (xs : Chars) : String × Chars :=
  match c,xs with
  | '.', '.'::'.'::ys => ("...",ys)
  | '.', '.'::ys => ("..",ys)
  | ':', ':'::ys => ("::",ys)
  | _, '='::ys => if ['<','>','=','~'].contains c then (String.ofList [c,'='],ys)
                  else (String.singleton c,xs)
  | _, _ => (String.singleton c,xs)

def lex (parseNum : String → Option V) (budget : Nat) :
    Nat → Nat → Chars → List Token → Except Err (List Token)
  | _, l, [], ts => .ok (⟨l,"<eof>","<eof>",.nil⟩::ts).reverse
  | 0, l, _, _ => .error (l,"chunk has too many tokens")
  | n+1, l, '-'::'-'::ys, ts => do
    if let '['::zs := ys then
      if let some (d,rest) := sep '[' zs then
        let (_,l',more) ← longStart true d l rest
        return ← lex parseNum budget n l' more ts
    lex parseNum budget n l (ys.dropWhile (· != nl)) ts
  | n+1, l, c::ys, ts => do
    if blank c then return ← lex parseNum budget n (if c == nl then l+1 else l) ys ts
    if alpha c then
      let (word,rest) := splitChars ident ys [c]
      let s := String.ofList word
      let k := if keywords.contains s then s else "<name>"
      return ← lex parseNum budget n l rest (⟨l,k,s,.nil⟩::ts)
    if c.isDigit || (c == '.' && (ys.headD ' ').isDigit) then
      let exp := if c == '0' && (ys.headD ' ').toLower == 'x' then 'p' else 'e'
      let (s,rest) := numeral exp ys [c]
      let some v := parseNum s | throw (l,"malformed number near '" ++ s ++ "'")
      return ← lex parseNum budget n l rest (⟨l,"<number>",s,v⟩::ts)
    if c == '"' || c == '\'' then
      let (s,l',rest) ← shortText c budget l ys []
      return ← lex parseNum budget n l' rest (⟨l,"<string>",String.singleton c ++ s ++ String.singleton c,.str s⟩::ts)
    if c == '[' then
      if let some (d,zs) := sep '[' ys then
        let (s,l',rest) ← longStart false d l zs
        return ← lex parseNum budget n l' rest (⟨l,"<string>","[[" ++ s ++ "]]",.str s⟩::ts)
      if ys.head? == some '=' then throw (l,"invalid long string delimiter near '[='")
    let (s,rest) := symbol c ys
    lex parseNum budget n l rest (⟨l,s,s,.nil⟩::ts)

structure Cursor where
  tokens : List Token
  bound : Nat
  dots : Bool := true
  loop : Bool := false
  labels : List String := []
  jumps : List (Nat × String) := []

abbrev P := StateT Cursor (Except Err)

def peek : P Token := do
  return (← get).tokens.headD default

def kind : P String := do return (← peek).kind

def pop : P Token := do
  let t ← peek
  modify fun s => { s with tokens := s.tokens.drop 1 }
  return t

def eat (k : String) : P Bool := do
  if (← kind) != k then return false
  let _ ← pop
  return true

def failAt {α : Type} (t : Token) (msg : String) : P α :=
  throw (t.line, msg ++ " near '" ++ t.raw ++ "'")

def failHere {α : Type} (msg : String) : P α := do failAt (← peek) msg

def want (k : String) : P Unit := do
  if !(← eat k) then failHere ("'" ++ k ++ "' expected")

def closeAt (k start : String) (line : Nat) : P Unit := do
  if !(← eat k) then
    let ctx := if (← peek).line == line then "" else
      " (to close '" ++ start ++ "' at line " ++ toString line ++ ")"
    failHere ("'" ++ k ++ "' expected" ++ ctx)

def name : P String := do
  if (← kind) != "<name>" then failHere "'<name>' expected"
  return (← pop).raw

def moreNames (first : String) : P (List String) := do
  let mut ns := [first]
  for _ in [:(← get).bound] do
    unless ← eat "," do break
    ns := (← name)::ns
  return ns.reverse

def terminator (s : String) := ["end","else","elseif","until","<eof>"].contains s

-- Recursive descent only counts nesting depth. Each flat repetition consumes
-- at least one token per iteration and has a separate input-sized bound.
structure Grammar where
  expr : Nat → P Node
  block : P Block

def exprs (g : Grammar) : P Block := do
  let mut es := [← g.expr 0]
  for _ in [:(← get).bound] do
    unless ← eat "," do break
    es := (← g.expr 0)::es
  return es.reverse

def checkJumps : P Unit := do
  if let some (l,label) := (← get).jumps.getLast? then
    throw (l,"undefined label '" ++ label ++ "'")

def func (g : Grammar) (l : Nat) (method : Bool := false) : P Node := do
  want "("
  let mut params := if method then ["self"] else []
  let mut dots := false
  if (← kind) != ")" then
    for _ in [:(← get).bound] do
      if ← eat "..." then
        dots := true
        break
      if (← kind) != "<name>" then failHere "<name> or '...' expected"
      params := (← name)::params
      unless ← eat "," do break
  want ")"
  let outer ← get
  modify fun s => { s with dots, loop := false, jumps := [] }
  let body ← g.block
  checkJumps
  let stop := (← peek).line
  closeAt "end" "function" l
  modify fun s => { s with dots := outer.dots, loop := outer.loop, jumps := outer.jumps }
  return .fn l params.reverse dots body stop

def isField : P Bool := do
  match (← get).tokens with
  | a::b::_ => return a.kind == "<name>" && b.kind == "="
  | _ => return false

def tableExpr (g : Grammar) : P Node := do
  let l := (← pop).line
  let mut fields := []
  for _ in [:(← get).bound] do
    if (← kind) == "}" then break
    let mut key := none
    if ← eat "[" then
      key := some (← g.expr 0)
      want "]"
      want "="
    else if ← isField then
      let t ← pop
      want "="
      key := some (Node.lit t.line (.str t.raw))
    fields := (key, ← g.expr 0)::fields
    unless ← eat "," do
      unless ← eat ";" do break
  closeAt "}" "{" l
  return .table l fields.reverse

def arguments (g : Grammar) : P Block := do
  let t ← peek
  if ← eat "(" then
    if ← eat ")" then return []
    let es ← exprs g
    closeAt ")" "(" t.line
    return es
  if t.kind == "{" then return [← tableExpr g]
  if ← eat "<string>" then return [.lit t.line t.value]
  failHere "function arguments expected"

def suffixExpr (g : Grammar) : P Node := do
  let t ← peek
  let mut x := Node.dots t.line
  if ← eat "(" then
    x := .single t.line (← g.expr 0)
    closeAt ")" "(" t.line
  else if ← eat "<name>" then
    x := .var t.line t.raw
  else failHere "unexpected symbol"
  for _ in [:(← get).bound] do
    let op ← peek
    match op.kind with
    | "." =>
      want "."
      x := .index op.line x (.lit op.line (.str (← name)))
    | "[" =>
      want "["
      x := .index op.line x (← g.expr 0)
      want "]"
    | ":" =>
      want ":"
      let field ← name
      x := .method op.line x field (← arguments g)
    | "(" | "{" | "<string>" => x := .call op.line x (← arguments g)
    | _ => break
  return x

def atom (g : Grammar) : P Node := do
  let t ← peek
  let l := t.line
  match t.kind with
  | "nil" => want "nil"; return .lit l .nil
  | "true" | "false" => want t.kind; return .lit l (.bool (t.kind == "true"))
  | "<string>" | "<number>" => want t.kind; return .lit l t.value
  | "..." =>
    if !(← get).dots then failHere "cannot use '...' outside a vararg function"
    want "..."
    return .dots l
  | "function" => want "function"; func g l
  | "{" => tableExpr g
  | "-" | "#" | "not" => want t.kind; return .un l t.kind (← g.expr 7)
  | _ => suffixExpr g

def priority : String → Nat
  | "or" => 1
  | "and" => 2
  | "<" | ">" | "<=" | ">=" | "==" | "~=" => 3
  | ".." => 4
  | "+" | "-" => 5
  | "*" | "/" | "%" => 6
  | "^" => 8
  | _ => 0

def expression (g : Grammar) (limit : Nat) : P Node := do
  let mut x ← atom g
  for _ in [:(← get).bound] do
    let op ← peek
    let p := priority op.kind
    if p ≤ limit then break
    want op.kind
    let right := op.kind == ".." || op.kind == "^"
    let y ← g.expr (if right then p-1 else p)
    x := .bin op.line op.kind x y
  return x

def funcDecl (g : Grammar) (l : Nat) : P Node := do
  let mut x := Node.var l (← name)
  let mut method := false
  for _ in [:(← get).bound] do
    let op ← peek
    if op.kind != ":" && op.kind != "." then break
    want op.kind
    x := .index op.line x (.lit op.line (.str (← name)))
    if op.kind == ":" then
      method := true
      break
  return .assign l [x] [← func g l method]

def writable (x : Node) : P Unit := do
  match x with
  | .var .. | .index .. => return ()
  | _ => failHere "syntax error"

def callOrAssign (g : Grammar) (l : Nat) : P Node := do
  let x ← suffixExpr g
  match x with
  | .call .. | .method .. => return x
  | _ => writable x
  let mut xs := [x]
  for _ in [:(← get).bound] do
    unless ← eat "," do break
    let y ← suffixExpr g
    writable y
    xs := y::xs
  want "="
  return .assign l xs.reverse (← exprs g)

def ifStmt (g : Grammar) (l : Nat) : P Node := do
  let mut branches : List (Nat × Node × Block) := []
  let mut line := l
  for _ in [:(← get).bound] do
    let test ← g.expr 0
    want "then"
    branches := (line,test,← g.block)::branches
    line := (← peek).line
    unless ← eat "elseif" do break
  let mut rest ← if ← eat "else" then g.block else pure []
  closeAt "end" "if" l
  for (i,test,body) in branches do
    rest := [Node.cond i test body rest]
  return rest.headD default

def loopBody (g : Grammar) (k : String) (l : Nat) : P Block := do
  if k != "repeat" then want "do"
  let old := (← get).loop
  modify fun s => {s with loop := true}
  let b ← g.block
  modify fun s => {s with loop := old}
  closeAt (if k == "repeat" then "until" else "end") k l
  return b

def forStmt (g : Grammar) (l : Nat) : P Node := do
  let n ← name
  if ← eat "=" then
    let low ← g.expr 0
    want ","
    let high ← g.expr 0
    let step ← if ← eat "," then g.expr 0 else pure (Node.lit l (V.nat 1))
    return .fornum l n low high step (← loopBody g "for" l)
  if (← kind) != "," && (← kind) != "in" then failHere "'=' or 'in' expected"
  let ns ← moreNames n
  want "in"
  let es ← exprs g
  return .forin l ns es (← loopBody g "for" l)

def isJump : P Bool := do
  match (← get).tokens with
  | a::b::_ => return a.kind == "<name>" && a.raw == "goto" && b.kind == "<name>"
  | _ => return false

def stmt (g : Grammar) : P Node := do
  let t ← peek
  let l := t.line
  match t.kind with
  | "local" =>
    want "local"
    if ← eat "function" then
      let n ← name
      return .localfn l n (← func g l)
    let ns ← moreNames (← name)
    let es ← if ← eat "=" then exprs g else pure []
    return .decl l ns es
  | "function" => want "function"; funcDecl g l
  | "if" => want "if"; ifStmt g l
  | "do" =>
    want "do"
    let b ← g.block
    closeAt "end" "do" l
    return .scope l b
  | "while" =>
    want "while"
    let test ← g.expr 0
    return .loop l test (← loopBody g "while" l)
  | "repeat" =>
    want "repeat"
    let b ← loopBody g "repeat" l
    return .rep l b (← g.expr 0)
  | "for" => want "for"; forStmt g l
  | "return" =>
    want "return"
    let k ← kind
    if terminator k || k == ";" then return .ret l []
    return .ret l (← exprs g)
  | "break" =>
    if !(← get).loop then throw (l,"no loop to break")
    want "break"
    return .brk l
  | "::" =>
    want "::"
    let n ← name
    if (← get).labels.contains n then throw (l,"duplicate label '" ++ n ++ "'")
    modify fun s => {s with labels := n::s.labels}
    want "::"
    return .label l n
  | _ =>
    if ← isJump then
      want "<name>"
      let n ← name
      modify fun s => {s with jumps := (l,n)::s.jumps}
      return .jump l n
    callOrAssign g l

def blockBody (g : Grammar) : P Block := do
  let outer ← get
  modify fun s => {s with labels := [], jumps := []}
  let mut body := []
  for _ in [:outer.bound] do
    let k ← kind
    if terminator k then break
    if ← eat ";" then continue
    let x ← stmt g
    body := x::body
    if k == "return" then
      let _ ← eat ";"
      break
  let s ← get
  let missing := s.jumps.filter fun p => !s.labels.contains p.2
  set {s with labels := outer.labels, jumps := missing ++ outer.jumps}
  return body.reverse

def grammar : Nat → Grammar
  | 0 => ⟨fun _ => failHere "chunk has too many syntax levels",
          failHere "chunk has too many syntax levels"⟩
  | n+1 =>
    let sub := grammar n
    ⟨expression sub,blockBody sub⟩

def chunk : P Block := do
  let body ← (grammar 320).block
  if (← kind) != "<eof>" then failHere "'<eof>' expected"
  checkJumps
  return body

def parse (parseNum : String → Option V) (src : String) : Except (Nat × String) Block := do
  let xs := normalize src.toList []
  let n := xs.length + 1
  let ts ← lex parseNum n n 1 xs []
  let (b,_) ← chunk.run {tokens := ts, bound := ts.length}
  return b

end LJ.Parse

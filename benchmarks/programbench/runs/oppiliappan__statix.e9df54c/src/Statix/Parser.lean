import Statix.Types
import Statix.Lexer
namespace Statix.Parser

open Statix.Types Statix.Lexer

structure Cursor where
  chars : Chars
  tokens : Array Tok
  index : Nat := 0
  problems : List Report := []

abbrev Read (α : Type) := StateM Cursor α

def Cursor.tok (s : Cursor) (ahead : Nat := 0) : Tok :=
  let i := s.index + ahead
  match s.tokens[i]? with
  | some t => t
  | none =>
    let hi := (s.tokens.back?.getD default).sp.hi
    { sp := ⟨hi,hi⟩ }

def nextTok : Read Tok := do return (← get).tok

def key : Read String := do return (← nextTok).k

def remaining : Read Nat := do
  let s ← get
  return s.tokens.size - s.index

def previous : Read Tok := do
  let s ← get
  return (s.tokens[s.index-1]?).getD default

def issue (sp : Span) (msg : String) : Read Unit :=
  modify fun s => { s with problems := warn 0 "Syntax error" msg sp :: s.problems }

def eof : Read Unit := issue {} "Unexpected end of file"

def shift : Read Tok := do
  let t ← nextTok
  if t.k == "" then eof else modify fun s => { s with index := s.index + 1 }
  return t

def tokNames (ks : List String) : String :=
  ", wanted any of [" ++ String.intercalate ", " (ks.map tokenName) ++ "]"

def rangeText (a b : Tok) : String := toString a.blo ++ ".." ++ toString b.bhi

/-- The reference joins a contiguous run of unexpected significant tokens
    into one report. Trailing trivia is not included in that run. -/
def syncEnd (ts : Array Tok) (ks : List String) : Nat → Nat → Nat
  | 0, i => i
  | n+1, i =>
    let k := (ts[i]?.getD default).k
    if k == "" || ks.contains k then i else syncEnd ts ks n (i+1)

def wanted (ks : List String) : Read Tok := do
  let s ← get
  let t := s.tok
  if ks.contains t.k then return ← shift
  let j := syncEnd s.tokens ks (s.tokens.size-s.index) s.index
  if j > s.index then
    let last := s.tokens[j-1]?.getD t
    issue ⟨t.sp.lo,last.sp.hi⟩ ("Unexpected " ++ tokenName t.k ++ " at " ++ rangeText t last ++ tokNames ks)
    modify fun st => {st with index := j}
  let found ← nextTok
  if found.k == "" then
    issue {} ("Unexpected end of file" ++ tokNames ks)
    return found
  shift

def endSpan (lo : Nat) : Read Span := do
  return ⟨lo,max lo (← previous).sp.hi⟩

def finish (tag : String) (lo : Nat) (v : String) (xs : List Node) : Read Node := do
  return .mk tag (← endSpan lo) v xs

def literal (tag : String) (t : Tok) : Node := .mk tag t.sp t.raw []

def emptyNode (p : Nat) : Node := .mk "error" ⟨p,p⟩ "" []

def rawNode (tag : String) (lo : Nat) (xs : List Node) : Read Node := do
  let sp ← endSpan lo
  return .mk tag sp (lexeme (← get).chars sp.lo sp.hi) xs

def interpAfter (expr : Read Node) (t : Tok) : Read Node := do
  let x ← expr
  let _ ← wanted ["de"]
  finish "dynamic" t.sp.lo "" [x]

def stringLoop (expr : Read Node) : Nat → List Node → Read (List Node)
  | 0, xs => pure xs.reverse
  | n+1, xs => do
    let t ← wanted ["sEnd","sText","ds"]
    match t.k with
    | "sEnd" => return xs.reverse
    | "ds" => stringLoop expr n ((← interpAfter expr t)::xs)
    | "sText" => stringLoop expr n xs
    | _ =>
      let _ ← wanted ["sEnd"]
      return xs.reverse

def strAfter (expr : Read Node) (t : Tok) : Read Node := do
  let xs ← stringLoop expr ((← remaining)+1) []
  rawNode "str" t.sp.lo xs

def pathLoop (expr : Read Node) : Nat → List Node → Read (List Node)
  | 0, xs => pure xs.reverse
  | n+1, xs => do
    let t ← nextTok
    if t.k != "ds" then return xs.reverse
    let _ ← shift
    let d ← interpAfter expr t
    if (← key) == "frag" then let _ ← shift
    let after ← nextTok
    if after.sp.lo == (← previous).sp.hi then pathLoop expr n (d::xs)
    else return (d::xs).reverse

def pathAfter (expr : Read Node) (t : Tok) : Read Node := do
  if (← key) != "ds" then return literal "file" t
  let xs ← pathLoop expr ((← remaining)+1) []
  rawNode "file" t.sp.lo xs

def dynamicItems (expr : Read Node) : Nat → List Node → Read (List Node)
  | 0, acc => pure acc.reverse
  | n+1, acc => do
    match ← key with
    | "" => eof; return acc.reverse
    | "de" => let _ ← shift; return acc.reverse
    | _ => dynamicItems expr n ((← expr)::acc)

def component (expr : Read Node) : Read Node := do
  match ← key with
  | "ds" =>
    let t ← shift
    let xs ← dynamicItems expr ((← remaining)+1) []
    finish "dynamic" t.sp.lo "" xs
  | "sStart" => strAfter expr (← shift)
  | _ =>
    let t ← wanted ["id","or"]
    if t.k == "" then return emptyNode t.sp.lo
    return literal "id" t

def attrTail (expr : Read Node) : Nat → List Node → Read (List Node)
  | 0, acc => pure acc.reverse
  | n+1, acc => do
    if (← key) != "." then return acc.reverse
    let _ ← shift
    attrTail expr n ((← component expr)::acc)

def attributes (expr : Read Node) : Read Node := do
  let lo := (← nextTok).sp.lo
  let first ← component expr
  let xs ← attrTail expr (← remaining) [first]
  finish "attrs" lo "" xs

def inheritLoop (expr : Read Node) : Nat → List Node → Read (List Node)
  | 0, acc => pure acc.reverse
  | n+1, acc => do
    match ← key with
    | "" => eof; return acc.reverse
    | ";" => return acc.reverse
    | _ =>
      let a ← component expr
      inheritLoop expr n (if a.tag == "error" then acc else a::acc)

def inheritance (expr : Read Node) (lo : Nat) : Read Node := do
  let froms ← if (← key) == "(" then do
      let p ← shift
      let x ← expr
      let _ ← wanted [")"]
      let f ← finish "from" p.sp.lo "" [x]
      pure [f]
    else pure []
  let kids ← inheritLoop expr ((← remaining)+1) froms
  let _ ← wanted [";"]
  finish "inherit" lo "" kids

def binding (expr : Read Node) : Read Node := do
  let lo := (← nextTok).sp.lo
  let path ← attributes expr
  let _ ← wanted ["="]
  let rhs ← expr
  let _ ← wanted [";"]
  finish "binding" lo "" [path,rhs]

def entries (expr : Read Node) (untilK : String) : Nat → List Node → Read (List Node)
  | 0, acc => pure acc.reverse
  | n+1, acc => do
    let t ← nextTok
    if t.k == "" then eof; return acc.reverse
    if t.k == untilK then
      let _ ← shift
      return acc.reverse
    let b ← if t.k == "inherit" then do let _ ← shift; inheritance expr t.sp.lo
             else binding expr
    entries expr untilK n (b::acc)

def setAfter (expr : Read Node) (t : Tok) : Read Node := do
  if t.k == "rec" then let _ ← wanted ["{"]
  let bs ← entries expr "}" ((← remaining)+1) []
  finish "set" t.sp.lo (if t.k == "rec" then "rec" else "") bs

def patternHere (s : Cursor) : Bool :=
  let k := s.tok.k
  let q := (s.tok 1).k
  (k == "id" && ["}",",","?"].contains q) || (k == "..." && q == "}") ||
  (k == "}" && [":","@"].contains q)

def formals (expr : Read Node) : Nat → List Node → Read (List Node)
  | 0, acc => pure acc.reverse
  | n+1, acc => do
    let t ← wanted ["}","...","id"]
    if t.k == "" || t.k == "}" then return acc.reverse
    if t.k == "..." then
      let _ ← wanted ["}"]
      return ((Node.mk "ellipsis" t.sp "" []) :: acc).reverse
    let deflt ← if (← key) == "?" then do let _ ← shift; pure [← expr] else pure []
    let f ← finish "formal" t.sp.lo t.raw deflt
    if (← key) == "," then
      let _ ← shift
      formals expr n (f::acc)
    else
      let _ ← wanted ["}"]
      return (f::acc).reverse

def lambdaAfter (expr : Read Node) (p : Node) : Read Node := do
  let _ ← wanted [":"]
  let body ← expr
  finish "lambda" p.sp.lo "" [p,body]

def patternAfter (expr : Read Node) (lo : Nat) (preBind : String) : Read Node := do
  let fs ← if (← key) == "" then do eof; pure [] else formals expr ((← remaining)+1) []
  let name ← if (← key) == "@" then do
      let atSign ← shift
      let idt ← wanted ["id"]
      if preBind != "" then
        let t ← previous
        issue ⟨atSign.sp.lo,t.sp.hi⟩ ("Unexpected double bind at " ++ rangeText atSign t)
        pure preBind
      else pure idt.raw
    else pure preBind
  let p ← finish "pattern" lo name fs
  lambdaAfter expr p

def listLoop (sel : Read Node) : Nat → List Node → Read (List Node)
  | 0, acc => pure acc.reverse
  | n+1, acc => do
    let k ← key
    if k == "" then eof; return acc.reverse
    if k == "]" then
      let _ ← shift
      return acc.reverse
    listLoop sel n ((← sel)::acc)

def atomicNames := ["(","rec","{","[","sStart","id"]

/-- In a list an item is a selection, not an application. Parenthesizing
    an item re-enters the full expression grammar. -/
def atom (expr sel : Read Node) : Read Node := do
  let t ← shift
  match t.k with
  | "" => return emptyNode t.sp.lo
  | "id" =>
    let ident := literal "id" t
    match ← key with
    | ":" => lambdaAfter expr ident
    | "@" =>
      let _ ← shift
      let _ ← wanted ["{"]
      patternAfter expr t.sp.lo t.raw
    | _ => return ident
  | "int" | "float" => return literal "num" t
  | "uri" => return literal "uri" t
  | "path" | "frag" => pathAfter expr t
  | "sStart" => strAfter expr t
  | "(" =>
    let x ← expr
    -- Legacy-let stops immediately after its closing brace. The paren
    -- consumer in this case takes raw following trivia, if present.
    let state ← get
    let nextStart := if state.tok.k.isEmpty then state.chars.size else state.tok.sp.lo
    if !(x.tag == "legacy" && x.sp.hi < nextStart) then
      let _ ← shift
    finish "paren" t.sp.lo "" [x]
  | "[" => finish "list" t.sp.lo "" (← listLoop sel ((← remaining)+1) [])
  | "rec" => setAfter expr t
  | "{" =>
    if patternHere (← get) then patternAfter expr t.sp.lo "" else setAfter expr t
  | _ =>
    issue t.sp ("Unexpected " ++ tokenName t.k ++ " at " ++ rangeText t t ++ tokNames atomicNames)
    return .mk "error" t.sp t.raw []

def appNode (a b : Node) : Node := .mk "apply" ⟨a.sp.lo,b.sp.hi⟩ "" [a,b]

def selection (expr sel : Read Node) : Read Node := do
  let a ← atom expr sel
  if (← key) == "." then
    let _ ← shift
    let path ← attributes expr
    let deflt ← if (← key) == "or" then do let _ ← shift; pure [← sel] else pure []
    finish "select" a.sp.lo "" ([a,path] ++ deflt)
  else if (← key) == "or" then
    return appNode a (literal "id" (← shift))
  else return a

def startsAtom (k : String) : Bool :=
  ["id","int","float","uri","path","frag","sStart","(","[","rec","{"].contains k

def appTail (sel : Read Node) : Nat → Node → Read Node
  | 0, a => pure a
  | n+1, a => do
    if startsAtom (← key) then appTail sel n (appNode a (← sel)) else return a

def application (sel : Read Node) : Read Node := do
  let a ← sel
  appTail sel (← remaining) a

def hasTail (expr : Read Node) : Nat → Node → Read Node
  | 0, a => pure a
  | n+1, a => do
    if (← key) != "?" then return a
    let _ ← shift
    let path ← attributes expr
    hasTail expr n (← finish "has" a.sp.lo "" [a,path])

def hasExpr (expr sub : Read Node) : Read Node := do
  let a ← sub
  hasTail expr (← remaining) a

def prefixLoop (op : String) (sub : Read Node) : Nat → List Tok → Read Node
  | 0, acc => do
    return acc.foldl (fun a t => Node.mk "unary" ⟨t.sp.lo,a.sp.hi⟩ op [a]) (← sub)
  | n+1, acc => do
    if (← key) == op then prefixLoop op sub n ((← shift)::acc)
    else return acc.foldl (fun a t => Node.mk "unary" ⟨t.sp.lo,a.sp.hi⟩ op [a]) (← sub)

def prefixed (op : String) (sub : Read Node) : Read Node := do
  if (← key) == op then prefixLoop op sub (← remaining) [] else sub

inductive Assoc where
  | left | right | once
  deriving BEq

def binNode (lhs : Node) (op : String) (rhs : Node) : Node :=
  .mk "bin" ⟨lhs.sp.lo,rhs.sp.hi⟩ op [lhs,rhs]

def foldRight (pending : List (Node × String)) (last : Node) : Node :=
  pending.foldl (fun rhs e => binNode e.1 e.2 rhs) last

def binLoop (assoc : Assoc) (ops : List String) (sub : Read Node) :
    Nat → Node → List (Node × String) → Read Node
  | 0, a, ps => pure (foldRight ps a)
  | n+1, a, ps => do
    let k ← key
    if !ops.contains k then return foldRight ps a
    let _ ← shift
    let b ← sub
    match assoc with
    | .once => return binNode a k b
    | .left => binLoop assoc ops sub n (binNode a k b) ps
    | .right => binLoop assoc ops sub n b ((a,k)::ps)

def binary (assoc : Assoc) (ops : List String) (sub : Read Node) : Read Node := do
  let a ← sub
  if !ops.contains (← key) then return a
  binLoop assoc ops sub (← remaining) a []

def opsExpr (expr sel : Read Node) : Read Node :=
  let neg := prefixed "-" (application sel)
  let has := hasExpr expr neg
  let cat := binary .right ["++"] has
  let mul := binary .left ["*","/"] cat
  let add := binary .left ["+","-"] mul
  let inv := prefixed "!" add
  let upd := binary .right ["//"] inv
  let cmp := binary .once ["<","<=",">",">="] upd
  let eqn := binary .once ["==","!="] cmp
  let conj := binary .left ["&&"] eqn
  let disj := binary .left ["||"] conj
  let imp := binary .right ["->"] disj
  binary .right ["<|"] (binary .left ["|>"] imp)

def full (expr sel : Read Node) : Read Node := do
  let t ← nextTok
  match t.k with
  | "assert" | "with" =>
    let _ ← shift
    let x ← expr
    let _ ← wanted [";"]
    let body ← expr
    finish t.k t.sp.lo "" [x,body]
  | "if" =>
    let _ ← shift
    let x ← expr
    let _ ← wanted ["then"]
    let yes ← expr
    let _ ← wanted ["else"]
    let no ← expr
    finish "if" t.sp.lo "" [x,yes,no]
  | "let" =>
    let _ ← shift
    if (← key) == "{" then
      let _ ← shift
      let bs ← entries expr "}" ((← remaining)+1) []
      finish "legacy" t.sp.lo "" bs
    else
      let bs ← entries expr "in" ((← remaining)+1) []
      let body ← expr
      finish "let" t.sp.lo "" (bs ++ [body])
  | _ => opsExpr expr sel

inductive Entry where
  | fullExpr | selectExpr

/-- Only recursive *nesting* goes through this parameter. Flat lists,
    applications, operator runs, bindings, and attribute paths use their
    own token-bounded loops. Each nested form consumes a token, except
    for the transition from the expression level to its first atom. -/
def readExpr : Nat → Entry → Read Node
  | 0, _ => do return emptyNode (← nextTok).sp.lo
  | depth+1, .fullExpr => fun s => full (readExpr depth .fullExpr) (readExpr depth .selectExpr) s
  | depth+1, .selectExpr => fun s => selection (readExpr depth .fullExpr) (readExpr depth .selectExpr) s

def parse (source : String) : Node × List Report := Id.run do
  let chars := source.toList.toArray
  let tokens := tokenize chars
  let (x,s) := (readExpr (2*tokens.size+8) .fullExpr).run {chars,tokens}
  let bad := s.tok
  let rs := if bad.k == "" then s.problems else
    let last := tokens.back?.getD bad
    warn 0 "Syntax error" ("Unexpected token at " ++ rangeText bad last) ⟨bad.sp.lo,last.sp.hi⟩ :: s.problems
  return (.mk "root" ⟨0,chars.size⟩ "" [x],rs.reverse)

end Statix.Parser


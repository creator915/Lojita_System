import Std
import Ag.Types
namespace Ag.Syntax
open Ag.Types

def language (s : String) : String :=
  match s.toLower with
  | "javascript" | "jsx" | "mjs" | "cjs" => "js"
  | "typescript" => "ts"
  | "python" => "py"
  | "rust" => "rs"
  | "c++" => "cpp"
  | "csharp" | "c#" => "cs"
  | "golang" => "go"
  | "kotlin" => "kt"
  | "ruby" => "rb"
  | "shell" | "sh" => "bash"
  | x => x

def isJs (l : String) := ["js","ts","tsx"].contains l
def isTypedJs (l : String) := ["ts","tsx"].contains l

structure Pos where
  byte : Nat := 0
  row : Nat := 0
  col : Nat := 0
  deriving Inhabited, Repr, BEq

def bump (p : Pos) (c : Char) : Pos :=
  if c == '\n' then ⟨p.byte+1,p.row+1,0⟩ else ⟨p.byte+c.utf8Size,p.row,p.col+c.utf8Size⟩

def move (p : Pos) (s : List Char) : Pos := s.foldl bump p

structure Tag where
  k : String := ""
  v : String := ""
  named : Bool := true
  a : Pos := {}
  b : Pos := {}
  deriving Inhabited, Repr

inductive N where
  | mk (tag : Tag) (cs : List N)
  deriving Inhabited

def N.d : N → Tag | .mk t _ => t
def N.k (n : N) := n.d.k
def N.v (n : N) := n.d.v
def N.named (n : N) := n.d.named
def N.a (n : N) := n.d.a
def N.b (n : N) := n.d.b
def N.cs : N → List N | .mk _ c => c
def N.span (n : N) : Span := ⟨n.a.byte,n.b.byte⟩

def N.asKind (n : N) (k : String) (named := true) : N :=
  .mk { n.d with k, named } n.cs
def N.anon (n : N) : N := n.asKind n.v false

def tok (k : String) (v : String) (named : Bool) (a b : Pos) : N :=
  .mk ⟨k,v,named,a,b⟩ []

def node (k : String) (xs : List N) : N :=
  .mk { k, a := (xs.headD default).a, b := (xs.getLastD default).b } xs

def atom (k : String) (v : List Char) (named : Bool) (a : Pos) : N :=
  tok k (String.ofList v) named a (move a v)

def N.group (n : N) (op : String) := n.k == "@" ++ op

def isIdentStart (c : Char) := c.isAlpha || c == '_' || c == '$' || c.toNat >= 128
def isIdentRest (c : Char) := isIdentStart c || c.isDigit

def takeUntil (endMark : List Char) : List Char → List Char × List Char
  | [] => ([], [])
  | c :: cs =>
    if endMark.isPrefixOf (c::cs) then ([], c::cs)
    else let (s,r) := takeUntil endMark cs; (c::s,r)

def quoted (q : List Char) : List Char → List Char × List Char
  | [] => ([], [])
  | '\\' :: c :: cs => let (s,r) := quoted q cs; ('\\'::c::s,r)
  | c :: cs =>
    if q.isPrefixOf (c::cs) then ([],c::cs)
    else let (s,r) := quoted q cs; (c::s,r)

def untilBrace (depth : Nat) : List Char → List Char × List Char
  | [] => ([],[])
  | '\\'::c::cs => let (s,r) := untilBrace depth cs; ('\\'::c::s,r)
  | c::cs =>
    if c == '}' && depth == 0 then ([],cs)
    else let (s,r) := untilBrace (if c == '{' then depth+1 else if c == '}' then depth-1 else depth) cs
         (c::s,r)

def strParts (fuel : Nat) (k esc : String) (template pyf : Bool)
    (a : Pos) (cs : List Char) : List N :=
  match fuel, cs with
  | 0, _ | _, [] => []
  | m+1, h::t =>
    let isStart := fun (l : List Char) => l.head? == some '\\' ||
      (template && ['$', '{'].isPrefixOf l) || (pyf && l.head? == some '{')
    if h == '\\' then
      let more := if t.head? == some 'u' then 5 else if t.head? == some 'x' then 3 else 1
      let raw := h :: t.take more
      atom esc raw true a :: strParts m k esc template pyf (move a raw) (t.drop more)
    else if (template && h == '$' && t.head? == some '{') || (pyf && h == '{') then
      let op := if template then ['$', '{'] else ['{']
      let (inner,r) := untilBrace 0 (if template then t.drop 1 else t)
      let b := move a op
      let c := move b inner
      let n := node (if template then "template_substitution" else "interpolation")
        [atom (String.ofList op) op false a, atom "@embed" inner true b, atom "}" ['}'] false c]
      n :: strParts m k esc template pyf (bump c '}') r
    else
      let predicate := fun (c : Char) => c != '\\' && (!template || c != '$') && (!pyf || c != '{')
      let s := h :: t.takeWhile predicate
      let r := t.dropWhile predicate
      if !isStart r && r.head? == some '$' then
        let n := atom k s true a
        n :: strParts m k esc template pyf n.b r
      else atom k s true a :: strParts m k esc template pyf (move a s) r

def stringLit (l : String) (p : Pos) (pref q : List Char)
    (inner closer : List Char) : N :=
  let isTemp := isJs l && q == ['`']
  let py := l == "py"
  let k := if py || isJs l || ["json","json5","php","rb"].contains l then
      (if isTemp then "template_string" else "string")
    else if l == "go" && q == ['`'] then "raw_string_literal"
    else if l == "go" && q == ['\''] then "rune_literal"
    else if l == "go" then "interpreted_string_literal"
    else if q == ['\''] && ["rs","java","c","cpp","cs"].contains l then "char_literal"
    else "string_literal"
  let frag := if ["py","json","json5","rs","rb","c","cpp"].contains l then "string_content"
    else if l == "go" then (if q == ['`'] then "raw_string_literal_content" else "interpreted_string_literal_content")
    else "string_fragment"
  let opener := pref ++ q
  let start := atom (if py then "string_start" else String.ofList opener) opener py p
  let closePos := move start.b inner
  let stop := if closer == [] then [] else
    [atom (if py then "string_end" else String.ofList closer) closer py closePos]
  let parts := strParts (inner.length+1) frag "escape_sequence" isTemp
    (py && (String.ofList pref).toLower.contains 'f') start.b inner
  let parts := if py && parts.length > 1 && !(String.ofList pref).toLower.contains 'f' then
    [node "string_content" parts] else parts
  node k ([start] ++ parts ++ stop)

def rxBody (inSet : Bool) : List Char → Option (List Char × List Char)
  | [] | '\n'::_ => none
  | '\\' :: c :: cs => (rxBody inSet cs).map fun (s,r) => ('\\'::c::s, r)
  | c::cs => if c == '/' && !inSet then some ([], cs)
    else (rxBody (if c == '[' then true else if c == ']' then false else inSet) cs).map
           fun (s,r) => (c::s,r)

def punctuation : List String :=
  [">>>=","===","!==","**=","??=","&&=","||=","<<=",">>=","...","..=","<=>","->*",
   ">>>","=>","->","<-","::","?.","==","!=","<=",">=","&&","||","??","++","--","**","//",
   "..","+=","-=","*=","/=","%=","&=","|=","^=",":=","<<",">>","|>","?.","?:","=~","!~","<>" ]

def numChars (cs : List Char) : List Char :=
  let h := cs.takeWhile (fun c => c.isAlphanum || c == '_')
  let t := cs.drop h.length
  let tailDigits := if t.head? == some '.' && t[1]? != some '.' then
     '.' :: ((t.drop 1).takeWhile (fun c => c.isAlphanum || c == '_')) else []
  let pre := h ++ tailDigits
  let r := cs.drop pre.length
  if [some 'e',some 'E'].contains pre.getLast? && [some '+', some '-'].contains r.head? then
    pre ++ (r.take 1) ++ ((r.drop 1).takeWhile Char.isDigit)
  else pre

def directive (p : Pos) (cs : List Char) : N × List Char :=
  let (line,rem) := cs.span (· != '\n')
  let (sp,v) := line.span Char.isWhitespace
  let (name,remain) := v.span isIdentRest
  let word := "#" ++ String.ofList name
  let kw := atom word ('#' :: sp ++ name) false p
  let (ws,r) := remain.span Char.isWhitespace
  let pos := move kw.b ws
  let rawV := (r.reverse.dropWhile Char.isWhitespace).reverse
  let (kind,body) := if word == "#include" then
      ("preproc_include", if rawV.head? == some '"' then
        let (v,t) := quoted ['"'] (rawV.drop 1)
        [stringLit "c" pos [] ['"'] v (t.take 1)]
        else [atom (if rawV.head? == some '<' then "system_lib_string" else "identifier") rawV true pos])
    else if word == "#define" then
      let (idC,t) := rawV.span isIdentRest
      let idn := atom "identifier" idC true pos
      let fn := t.head? == some '('
      let (ps,tl) := if fn then takeUntil [')'] t else ([],t)
      let paran := if fn then ps ++ tl.take 1 else []
      let pp := move idn.b paran
      let (w,arg) := (if fn then tl.drop 1 else t).span Char.isWhitespace
      (if fn then "preproc_function_def" else "preproc_def",
       [idn] ++ (if fn then [atom "preproc_params" paran true idn.b] else []) ++
         (if arg.isEmpty then [] else [atom "preproc_arg" arg true (move pp w)]))
    else ("preproc_call",(if rawV.isEmpty then [] else [atom "preproc_arg" rawV true pos]))
  let d := node kind (kw::body)
  (.mk {d.d with b := move p ('#' :: line ++ rem.take 1)} d.cs, rem.drop 1)

def nestedComment (level : Nat) : List Char → List Char × List Char
  | [] => ([],[])
  | '/'::'*'::t => let (s,r) := nestedComment (level+1) t; ('/'::'*'::s,r)
  | '*'::'/'::t => if level == 0 then (['*','/'],t) else
                     let (s,r) := nestedComment (level-1) t; ('*'::'/'::s,r)
  | c::t => let (s,r) := nestedComment level t; (c::s,r)

def rsRaw (p : Pos) (all : List Char) : Option (N × List Char) := do
  let op := if ['b','r'].isPrefixOf all then ['b','r'] else ['r']
  if !op.isPrefixOf all then none else
    let (hash,r) := (all.drop op.length).span (· == '#')
    if r.head? != some '"' then none else
      let start := op ++ hash ++ ['"']
      let close := '"' :: hash
      let (str,tl) := takeUntil close (r.drop 1)
      let a := move p start
      let f := atom "string_content" str true a
      let b := move f.b (tl.take close.length)
      some (.mk {k := "raw_string_literal",a := p,b} [f],tl.drop close.length)

def lexStep (l : String) (allowRx : Bool) (p : Pos) (c : Char) (cs : List Char)
    : N × List Char :=
  let all := c :: cs
  let starts := fun (s : String) => s.toList.isPrefixOf all
  let hashLang := ["py","bash","rb","yaml","toml","r","nix","php","elixir","dockerfile"].contains l
  let isSql := ["sql","lua","haskell"].contains l
  if c == '#' && ["c","cpp"].contains l then directive p cs
  else if l == "rs" && starts "/*" then
    let (v,r) := nestedComment 0 (all.drop 2)
    (atom "block_comment" (['/','*'] ++ v) true p,r)
  else if let some val := (if l == "rs" && (c == 'r' || c == 'b') then rsRaw p all else none) then val
  else if (c == '#' && (hashLang || (p.byte == 0 && isJs l && starts "#!"))) ||
      (!["py","html","bash","yaml","toml","rb","haskell"].contains l && starts "//") ||
      (isSql && starts "--") then
    let v := all.takeWhile (· != '\n')
    let k := if p.byte == 0 && isJs l && starts "#!" then "hash_bang_line"
             else if ["rs","java","kt"].contains l then "line_comment" else "comment"
    (atom k v true p, all.drop v.length)
  else if starts "/*" || (["html","vue","svelte","xml"].contains l && starts "<!--") then
    let html := c == '<'
    let (mid,r) := takeUntil (if html then "-->".toList else "*/".toList) (all.drop (if html then 4 else 2))
    let v := (all.take (if html then 4 else 2)) ++ mid ++ r.take (if html then 3 else 2)
    (atom (if ["rs","java","kt"].contains l then "block_comment" else "comment") v true p,
      r.drop (if html then 3 else 2))
  else
    let pre := if l == "py" && c.isAlpha then all.takeWhile Char.isAlpha else []
    let after := all.drop pre.length
    let preOK := pre.isEmpty || ["r","b","u","f","br","rb","rf","fr"].contains (String.ofList pre).toLower
    let isQuote := [some '"',some '\'',some '`'].contains after.head?
    let life := l == "rs" && c == '\'' && (cs.headD ' ').isAlpha && cs[1]? != some '\''
    if preOK && isQuote && !life then
      let h := after.headD '"'
      let q := if ["py","java","kt"].contains l && [h,h,h].isPrefixOf after then [h,h,h] else [h]
      let (s,r) := quoted q (after.drop q.length)
      let close := r.take q.length
      (stringLit l p pre q s close, r.drop q.length)
    else if ((isJs l || l == "rb") && allowRx && c == '/') then
      match rxBody false cs with
      | some (body,r) =>
        let op := atom "/" ['/'] false p
        let pat := atom "regex_pattern" body true op.b
        let cl := atom "/" ['/'] false pat.b
        let flags := r.takeWhile Char.isAlpha
        (node "regex" ([op,pat,cl] ++ (if flags.isEmpty then [] else [atom "regex_flags" flags true cl.b])),
          r.drop flags.length)
      | none => (atom "/" ['/'] false p,cs)
    else if isIdentStart c then
      let tail := cs.takeWhile isIdentRest
      (atom "identifier" (c::tail) true p, cs.drop tail.length)
    else if c.isDigit || (c == '.' && (cs.headD ' ').isDigit) then
      let v := numChars all
      let k := if ["rb","py"].contains l then (if (String.ofList v).toLower.contains '.' || (String.ofList v).toLower.contains 'e' then "float" else "integer")
        else if l == "java" then (if v.contains '.' then "decimal_floating_point_literal" else "decimal_integer_literal")
        else if ["go","rs"].contains l then (if v.contains '.' then "float_literal" else if l == "go" then "int_literal" else "integer_literal")
        else if ["c","cpp"].contains l then "number_literal" else "number"
      (atom k v true p, all.drop v.length)
    else
      let op := (punctuation.find? starts).getD (String.singleton c)
      (atom op op.toList false p, all.drop op.length)

def nextRx (n : N) := if n.k == "identifier" then
  ["return","throw","yield","case","delete","typeof","void","await","in","of"].contains n.v
  else !n.named && ![")","]","}","++","--","."].contains n.v

def lexLoop (fuel : Nat) (l : String) (cs : List Char) (p : Pos)
    (rx : Bool) (acc : List N) : List N :=
  match fuel, cs with
  | 0, _ | _, [] => acc.reverse
  | m+1, c::r =>
    if c.isWhitespace then lexLoop m l r (bump p c) rx acc
    else
      let (n, t) := lexStep l rx p c r
      lexLoop m l t n.b (if n.k.endsWith "comment" then rx else nextRx n) (n::acc)

def lex (l s : String) (p : Pos := {}) : List N :=
  lexLoop (s.length+1) l s.toList p true []

abbrev Frame := String × List N

def closeOf (s : String) : String := if s == "(" then ")" else if s == "[" then "]" else "}"

def groupStep (st : List Frame × List N) (n : N) : List Frame × List N :=
  if ["(","[","{"].contains n.v then ((n.v,st.2)::st.1,[n])
  else match st.1 with
    | (op,prev)::rest => if n.v == closeOf op then
        (rest, node ("@"++op) (n::st.2).reverse :: prev)
      else (st.1,n::st.2)
    | [] => ([], n::st.2)

def groupTokens (xs : List N) : List N :=
  let (stack,out) := xs.foldl groupStep ([],[])
  let merged := stack.foldl (fun curr (op,prev) => node ("@"++op) curr.reverse :: prev) out
  merged.reverse

def raw (l s : String) (p : Pos := {}) : List N := groupTokens (lex l s p)

end Ag.Syntax

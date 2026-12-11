import Std
namespace Ag.DebugTree

def langId (s : String) : String :=
  match s.toLower with
  | "javascript" | "jsx" => "js"
  | "typescript" => "ts"
  | "python" => "py"
  | "golang" => "go"
  | "rs" => "rust"
  | "c++" => "cpp"
  | "csharp" | "c#" => "cs"
  | "yml" => "yaml"
  | x => x

structure Ctx where
  lang : String
  src : String
  raw : Bool := false
  inBody : Bool := false
  deriving Inhabited

def Ctx.js (c : Ctx) := ["js","ts","tsx"].contains c.lang
def Ctx.ts (c : Ctx) := ["ts","tsx"].contains c.lang
def Ctx.py (c : Ctx) := c.lang == "py"
def Ctx.cc (c : Ctx) := ["c","cpp"].contains c.lang

def sub (s : String) (l h : Nat) :=
  (String.fromUTF8? (s.toUTF8.extract l h)).getD ""

def point (s : String) (n : Nat) : Nat × Nat :=
  let before := sub s 0 n
  let lines := before.splitOn "\n"
  (lines.length - 1, (lines.getLast?.getD "").utf8ByteSize)

def metaName (s : String) : Option String := do
  let (ds, rest) := s.toList.span (· == '$')
  let k := ds.length
  if k < 1 || k > 3 then none else
    if k == 3 && rest.isEmpty then some "$$$" else
      let fst ← rest.head?
      if !(fst.isUpper || fst == '_' || (k == 3 && fst.isDigit)) || !(rest.all (fun x => x.isUpper || x == '_' || x.isDigit)) then none else
        if k == 3 then some (if fst == '_' then "$$$" else "$$$" ++ String.ofList rest)
        else some (if fst == '_' then "$_" else "$" ++ String.ofList rest)

structure Tok where
  s : String := ""
  lo : Nat := 0
  hi : Nat := 0
  deriving Inhabited

def idChar (x : Char) := x.isAlphanum || x == '_' || x == '$' || x.toNat ≥ 128
def isId (s : String) := s.toList.head?.any (fun x => idChar x && !x.isDigit)
def isNum (s : String) := s.toList.head?.any Char.isDigit
def isQuote (s : String) := s.startsWith "\"" || s.startsWith "'" || s.startsWith "`"

private def quotedTail (q : Char) : List Char → List Char
  | [] => []
  | '\\' :: c :: r => '\\' :: c :: quotedTail q r
  | c :: r => c :: (if c == q then [] else quotedTail q r)

private def blockTail : List Char → List Char
  | [] => []
  | '*' :: '/' :: _ => ['*','/']
  | c :: r => c :: blockTail r

def ops := [">>>=","===","!==","**=","...","??=","&&=","||=",">>>","<<=",">>=","=>","==","!=","<=",">=",
  "&&","||","??","?.","++","--","+=","-=","*=","/=","%=","&=","|=","^=","**","//","<<",">>","->",
  "::",":=","<-","</","/>",".."]

def lexAt (c : Ctx) : Nat → List Char → Nat → List Tok
  | 0, _, _ => []
  | _+1, [], _ => []
  | f+1, x :: r, pos =>
    if x.isWhitespace then lexAt c f r (pos + x.utf8Size) else
    let all := x :: r
    let cs :=
      if (x == '#' && ["py","yaml","bash","ruby"].contains c.lang) ||
          (!c.py && x == '/' && r.head? == some '/') then x :: r.takeWhile (· != '\n')
      else if x == '/' && r.head? == some '*' then x :: '*' :: blockTail (r.drop 1)
      else if x == '"' || x == '\'' || x == '`' then x :: quotedTail x r
      else if x.isDigit then x :: r.takeWhile (fun t => t.isAlphanum || t == '.' || t == '_')
      else if idChar x then x :: r.takeWhile idChar
      else match ops.find? (fun o => all.take o.length == o.toList) with
           | some op => op.toList
           | none => [x]
    let val := String.ofList cs
    let stop := pos + val.utf8ByteSize
    ⟨val,pos,stop⟩ :: lexAt c f (all.drop cs.length) stop

def lex (c : Ctx) := lexAt c (c.src.length+1) c.src.toList 0

inductive G where
  | atom (t : Tok)
  | grp (a : Tok) (gs : List G) (b : Option Tok)
  deriving Inhabited

def G.tok : G → Tok | .atom t | .grp t _ _ => t
def G.s (g : G) := g.tok.s
def G.lo (g : G) := g.tok.lo
def G.hi : G → Nat
  | .atom t => t.hi
  | .grp a _ b => (b.getD a).hi
def G.inside : G → List G | .grp _ gs _ => gs | _ => []
def G.closed : G → Bool | .grp _ _ none => false | _ => true
def G.group : G → Bool | .grp .. => true | _ => false

private def closer : String → String
  | "(" => ")" | "[" => "]" | "{" => "}" | _ => ""

private def closeRest (acc : List G) : List (Tok × List G) → List G
  | [] => acc.reverse
  | (a,r) :: st => closeRest (.grp a acc.reverse none :: r) st

private def groupLoop (acc : List G) (st : List (Tok × List G)) : List Tok → List G
  | [] => closeRest acc st
  | t :: ts =>
    if closer t.s != "" then groupLoop [] ((t,acc)::st) ts
    else match st with
    | (a,r)::ss => if t.s == closer a.s then groupLoop (.grp a acc.reverse t :: r) ss ts
                    else groupLoop (.atom t :: acc) st ts
    | [] => groupLoop (.atom t :: acc) st ts

def groupsAt (c : Ctx) (s : String) (base : Nat) := groupLoop [] [] (lexAt c (s.length+1) s.toList base)

def groups (c : Ctx) := groupLoop [] [] (lex c)

inductive N where
  | mk (kind : String) (lo hi : Nat) (named : Bool) (field : String) (kids : List N)
  deriving Inhabited

def N.k : N → String | .mk k .. => k
def N.lo : N → Nat | .mk _ l .. => l
def N.hi : N → Nat | .mk _ _ h .. => h
def N.named : N → Bool | .mk _ _ _ b .. => b
def N.field : N → String | .mk _ _ _ _ f _ => f
def N.ns : N → List N | .mk _ _ _ _ _ ns => ns
def N.asF (n : N) (field : String) := match n with
  | .mk k l h b _ cs => N.mk k l h b field cs
def N.asK (n : N) (kind : String) (named := true) := match n with
  | .mk _ l h _ f cs => N.mk kind l h named f cs
def N.span (n : N) (l h : Nat) := match n with
  | .mk k _ _ b f cs => N.mk k l h b f cs
def N.text (n : N) (c : Ctx) := sub c.src n.lo n.hi
def leaf (k : String) (t : Tok) (named := true) : N := .mk k t.lo t.hi named "" []
def anon (g : G) := leaf g.s g.tok false
def idn (g : G) (k := "identifier") := leaf k g.tok
def skipN : N := .mk "#skip" 0 0 false "" []
def node (k : String) (kids : List N) : N :=
  let ns := kids.filter (·.k != "#skip")
  .mk k (ns.head?.map N.lo |>.getD 0) (ns.getLast?.map N.hi |>.getD 0) true "" ns
def wrap (k : String) (g : G) (inside : List N) :=
  match g with
  | .grp a _ b =>
    node k ([leaf a.s a false] ++ inside ++ (b.map (fun (t : Tok) => leaf t.s t false)).toList)
  | _ => node k inside
def ungrouped (g : G) (inside : List N) := (wrap "" g inside).ns

def headS (gs : List G) := (gs.head?.map G.s).getD ""
def lastS (gs : List G) := (gs.getLast?.map G.s).getD ""
def strIs (v : String) (g : G) := g.s == v
def hasS (gs : List G) (s : String) := gs.any (strIs s)

abbrev Parser := String → List G → N

/-- Split a flat syntactic list while retaining separators and skipping empty items. -/
def separated (p : List G → N) (delim : List String) (gs : List G) : List N :=
  let (rev,cur) := gs.foldl (fun (st : List N × List G) g =>
    if delim.contains g.s then
      (anon g :: (if st.2.isEmpty then st.1 else p st.2.reverse :: st.1), [])
    else (st.1, g :: st.2)) ([],[])
  (if cur.isEmpty then rev else p cur.reverse :: rev).reverse

def splitAtS (gs : List G) (s : String) : List G × List G :=
  gs.span (fun g => g.s != s)
def onSub (p : Parser) (k : String) (gs : List G) (f := "") :=
  if gs.isEmpty then skipN else (p k gs).asF f

def isComment (c : Ctx) (s : String) :=
  s.startsWith "/*" || (!c.py && s.startsWith "//") ||
    (["py","yaml","bash","ruby"].contains c.lang && s.startsWith "#")

end Ag.DebugTree

import Css.Types
namespace Css.Selector
open Css.Types

def ws (c : Char) : Bool := c.isWhitespace || c == '\x0c'

def identChar (c : Char) : Bool :=
  c.isAlphanum || c == '-' || c == '_' || c.toNat >= 128

def hex (c : Char) : Bool := c.isDigit || (c.toLower >= 'a' && c.toLower <= 'f')

def readEscape (cs : List Char) : Char × List Char :=
  let digits := (cs.take 6).takeWhile hex
  if digits.isEmpty then (cs.headD '�', cs.drop 1)
  else
    let n := digits.foldl (fun k c =>
      k * 16 + (if c.isDigit then c.toNat - 48 else c.toLower.toNat - 87)) 0
    let tail := cs.drop digits.length
    (if n == 0 || n > 1114111 || (55296 <= n && n < 57344) then '�' else Char.ofNat n,
      if ws (tail.headD '!') then tail.drop 1 else tail)

def wordAux : Nat → List Char → Option Char → String → Option (String × List Char)
  | 0, _, _, _ => none
  | _+1, [], q, acc => if q.isSome then none else some (acc, [])
  | n+1, c::cs, q, acc =>
    if q == some c then some (acc, cs)
    else if c == '\\' then
      if cs.head? == some '\n' then
        if q.isSome then wordAux n (cs.drop 1) q acc else none
      else
        let (x, rest) := readEscape cs
        wordAux n rest q (acc.push x)
    else if q.isSome && c == '\n' then none
    else if q.isSome || identChar c then wordAux n cs q (acc.push c)
    else some (acc, c::cs)

def hexStr (n : Nat) : String :=
  let d := "0123456789abcdef".toList
  String.ofList ((if n < 16 then [] else [d[n/16]?.getD '0']) ++ [d[n%16]?.getD '0'])

def escape (c : Char) := "\\" ++ hexStr c.toNat ++ " "

def ident (s : String) : String := Id.run do
  if s == "-" then return "\\-"
  let mut res := ""
  for c in s.toList do
    if c.toNat < 32 || c.toNat == 127 || (c.isDigit && (res.isEmpty || res == "-")) then
      res := res ++ escape c
    else
      if !identChar c then res := res.push '\\'
      res := res.push c
  return res

def quoted (s : String) : String := Id.run do
  let mut res := "\""
  for c in s.toList do
    if c.toNat < 32 || c.toNat == 127 then res := res ++ escape c
    else
      if c == '\\' || c == '"' then res := res.push '\\'
      res := res.push c
  return res.push '"'

abbrev Tok := String × String

def validStart : List Char → Bool
  | [] => false
  | '-' :: xs => match xs with
    | [] => false
    | c::_ => (identChar c && !c.isDigit) || c == '\\'
  | c::_ => (identChar c && !c.isDigit) || c == '\\'

def lexAux : Nat → List Char → List Tok → Option (List Tok)
  | 0, _, _ => none
  | _+1, [], acc => some acc.reverse
  | n+1, c::cs, acc => do
    if ws c then lexAux n (cs.dropWhile ws) ((" ", " ") :: acc)
    else if c == '\'' || c == '"' then
      let (v,r) ← wordAux (n+1) cs (some c) ""
      lexAux n r (("s",v)::acc)
    else if identChar c || c == '\\' then
      let (v,r) ← wordAux (n+1) (c::cs) none ""
      lexAux n r (((if validStart (c::cs) then "i" else "n"),v)::acc)
    else lexAux n cs ((String.singleton c,String.singleton c)::acc)

def lex (s : String) := lexAux (s.length + 1) s.toList []

def rawTok (x : Tok) : String :=
  match x with
  | ("i", s) => ident s
  | ("s", s) => quoted s
  | (_,s) => s

-- Group only the outer level: commas and combinators in functional pseudos
-- and attribute values must not separate selectors.
inductive Group where
  | tok (t : Tok)
  | block (op : String) (body : List Tok)

def group (ts : List Tok) : Option (List Group) := do
  let mut depth : List String := []
  let mut inner := []
  let mut out := []
  for t in ts do
    if t.1 == "(" || t.1 == "[" then
      if !depth.isEmpty then inner := t::inner
      depth := t.1 :: depth
    else if t.1 == ")" || t.1 == "]" then
      let op := if t.1 == ")" then "(" else "["
      guard (depth.head? == some op)
      depth := depth.drop 1
      if depth.isEmpty then
        out := Group.block op inner.reverse :: out
        inner := []
      else inner := t::inner
    else if depth.isEmpty then out := Group.tok t :: out
    else inner := t::inner
  guard depth.isEmpty
  return out.reverse

def sym (x : Group) : String :=
  match x with
  | .tok t => t.1
  | .block op _ => op

def strip (xs : List Group) :=
  ((xs.dropWhile fun x => sym x == " ").reverse.dropWhile fun x => sym x == " ").reverse

def parts (xs : List Group) : List (List Group) := Id.run do
  let mut acc := []
  let mut curr := []
  for x in xs do
    if sym x == "," then
      acc := strip curr.reverse :: acc
      curr := []
    else curr := x::curr
  return (strip curr.reverse :: acc).reverse

def attrVal (o : Options) (v : String) :=
  let i := ident v
  let s := quoted v
  if o.mini && !i.isEmpty && i.length < s.length then i else s

def attrSel (o : Options) (body : List Tok) : Option String := do
  let ts := body.filter (fun x => x.1 != " ")
  let (name, rest) ← match ts with
    | ("*",_)::("|",_)::("i",k)::r => some ("*|" ++ ident k,r)
    | ("|",_)::("i",k)::r => some (ident k,r)
    | ("i",k)::("|",_)::("i",j)::r => some (ident k ++ "|" ++ ident j,r)
    | ("i",k)::r => some (ident k,r)
    | _ => none
  if rest.isEmpty then return "[" ++ name ++ "]"
  let (op, args) ← match rest with
    | ("=",_)::r => some ("=",r)
    | (a,_)::("=",_)::r => if ["~","|","^","$","*"].contains a then some (a ++ "=",r) else none
    | _ => none
  let (k,v)::flags := args | none
  guard (k == "i" || k == "s")
  let f ← match flags with
    | [] => some ""
    | [("i",m)] => if ["i","s"].contains m.toLower then some (" " ++ m.toLower) else none
    | _ => none
  return "[" ++ name ++ op ++ attrVal o v ++ f ++ "]"

def signed (s : String) := if s.startsWith "+" then (s.drop 1).toString.toNat?.map Int.ofNat else s.toInt?

def formula (s : String) : Option String := do
  if s == "odd" then return "odd"
  if s == "even" then return "2n"
  match s.splitOn "n" with
  | [k] => return toString (← signed k)
  | [a,b] =>
    let x ← match a with
      | "" | "+" => some 1
      | "-" => some (-1)
      | _ => signed a
    guard (b.isEmpty || b.startsWith "+" || b.startsWith "-")
    let y ← if b.isEmpty then some 0 else signed b
    if x == 0 then return toString y
    if x == 2 && y == 1 then return "odd"
    let p := if x == 1 then "" else if x == -1 then "-" else toString x
    return p ++ "n" ++ (if y == 0 then "" else if y < 0 then toString y else "+" ++ toString y)
  | _ => none

def old (o : Options) (chrome ff safari : Nat) : Bool :=
  o.targets.any fun (b,v) => v < match b with
    | "chrome" | "and_chr" | "android" => chrome
    | "edge" => max 79 chrome
    | "opera" => chrome - 14
    | "firefox" | "and_ff" => ff
    | "safari" | "ios_saf" => safari
    | _ => 999

def isList (o : Options) (xs : List String) := ":is(" ++ String.intercalate (comma o) xs ++ ")"

def notList (o : Options) (xs : List String) :=
  ":not(" ++ (if xs.length > 1 && old o 88 84 9 then isList o xs
    else String.intercalate (comma o) xs) ++ ")"

def languages (o : Options) (xs : List String) (neg := false) :=
  let ys := if xs.length > 1 && old o 999 999 11 then xs.map (fun x => ":lang(" ++ x ++ ")")
    else [":lang(" ++ String.intercalate (comma o) xs ++ ")"]
  if neg then notList o ys else if ys.length > 1 then isList o ys else ys.headD ""

def rtl := "ae ar arc bcc bqi ckb dv fa glk he ku mzn nqo pnb ps sd ug ur yi".splitOn " "

def comb (s : String) := s == ">" || s == "+" || s == "~"

def simple (xs : List Group) := xs.all (fun x => !comb (sym x) && sym x != " ")

def canInline (xs : List Group) :=
  simple xs && [".","#","[",":","&"].contains (xs.head?.map sym |>.getD "")

def parentText (o : Options) (ps : List String) (first : Bool) :=
  match ps with
  | [] => "&"
  | [p] =>
    if first || (((lex p >>= group).map canInline).getD false) then p else isList o ps
  | _ => isList o ps

def pseudos := ("active any-link autofill blank checked current default defined disabled empty enabled first-child first-of-type focus focus-visible focus-within fullscreen future hover host indeterminate in-range invalid last-child last-of-type link local-link modal only-child only-of-type optional out-of-range past paused picture-in-picture placeholder-shown playing popover-open read-only read-write required root scope target target-within user-invalid user-valid valid visited selection placeholder marker backdrop file-selector-button cue spelling-error grammar-error").splitOn " "

def legacy (k : String) := ["before","after","first-letter","first-line"].contains k

abbrev Sub := String → List Tok → Option (List String)

def nth (sub : Sub) (k : String) (body : List Tok) : Option String := do
  let lhs := body.takeWhile (fun t => t.1 != "i" || t.2.toLower != "of")
  let ab ← formula ((String.join (lhs.filterMap fun t =>
    if t.1 == " " then none else some (rawTok t))).toLower)
  let tail := body.drop lhs.length
  let ofSel ← if tail.isEmpty then some "" else do
    guard (k.endsWith "child")
    let xs ← sub "of" (tail.drop 1)
    pure (" of " ++ xs.headD "")
  if ab == "1" && ofSel == "" then
    let pos := if k.startsWith "nth-last" then ":last-" else ":first-"
    return pos ++ (if k.endsWith "child" then "child" else "of-type")
  return ":" ++ k ++ "(" ++ ab ++ ofSel ++ ")"

def pseudoFn (o : Options) (sub : Sub) (dbl : Bool) (name : String)
    (body : List Tok) : Option String := do
  let k := name.toLower
  let mark := if dbl then "::" else ":"
  if (!dbl && ["not","is","where","has","host","-webkit-any","-moz-any"].contains k)
    || (dbl && ["slotted","cue","cue-region"].contains k) then
    let xs ← sub k body
    if k == "not" then return notList o xs
    if k == "is" && xs.length == 1 then
      let groups := (parts (← group body)).filter canInline
      if !groups.isEmpty then return xs.headD ""
    return mark ++ k ++ "(" ++ String.intercalate (comma o) xs ++ ")"
  if !dbl && ["nth-child","nth-last-child","nth-of-type","nth-last-of-type"].contains k then
    return ← nth sub k body
  if k == "dir" && !dbl then
    let [("i",d)] := body.filter (·.1 != " ") | none
    guard (["rtl","ltr"].contains d.toLower)
    if old o 120 49 17 then return languages o rtl (d.toLower == "ltr")
    return ":dir(" ++ d.toLower ++ ")"
  if k == "lang" && !dbl then
    let xs ← (parts (← group body)).mapM fun
      | [.tok ("i",x)] | [.tok ("s",x)] => some (ident x)
      | _ => none
    return languages o xs
  if dbl && k == "part" then
    let xs ← (body.filter (·.1 != " ")).mapM fun
      | ("i",x) => some (ident x)
      | _ => none
    guard (!xs.isEmpty)
    return "::part(" ++ String.intercalate " " xs ++ ")"
  return mark ++ ident name ++ "(" ++ String.join (body.map rawTok) ++ ")"

-- Convert pseudo names and their optional arguments into single render tokens.
def compilePseudos (o : Options) (sub : Sub) (inner : Bool) :
    Nat → List Group → Option (List Group)
  | 0, _ => none
  | _+1, [] => some []
  | n+1, .tok (":",_) :: ts => do
    let dbl := ts.head?.map sym == some ":"
    let .tok ("i",name)::rest := (if dbl then ts.drop 1 else ts) | none
    let k := name.toLower
    let elem := dbl || legacy k
    guard (!elem || !inner)
    let tag := if elem then "e" else "c"
    match rest with
    | .block "(" body :: more =>
      let x ← pseudoFn o sub dbl name body
      return .tok (tag,x) :: (← compilePseudos o sub inner n more)
    | _ =>
      let p := if dbl && !legacy k then "::" else ":"
      let x := p ++ ident (if legacy k || pseudos.contains k then k else name)
      return .tok (tag,x) :: (← compilePseudos o sub inner n rest)
  | n+1, t :: ts => return t :: (← compilePseudos o sub inner n ts)

def typeName : Group → Option String
  | .tok ("*",_) => some "*"
  | .tok ("i",s) => some (ident s)
  | _ => none

def render (o : Options) (ps : List String) (relative : Bool) :
    List Group → String → Bool → Bool → Option String
  | [], acc, start, _ => if start then none else some acc
  | .tok (" ",_) :: ts, acc, start, elem =>
    if start || (ts.head?.map (fun x => comb (sym x))).getD false then
      render o ps relative ts acc start elem
    else if elem then none else render o ps relative ts (acc ++ " ") true false
  | .tok (a,u) :: .tok ("|",_) :: t :: ts, acc, start, _ => do
    guard start
    let b ← typeName t
    let v := if a == "*" then "*" else ident u
    guard (a == "*" || a == "i")
    render o ps relative ts (acc ++ v ++ "|" ++ b) false false
  | .tok ("|",_) :: t :: ts, acc, start, _ => do
    guard start
    let b ← typeName t
    render o ps relative ts (acc ++ "|" ++ b) false false
  | .tok (p,_) :: .tok ("i",s) :: ts, acc, start, elem => do
    guard (!elem)
    if p == "." || p == "#" then
      render o ps relative ts (acc ++ p ++ ident s) false false
    else if p == "&" then
      let v := if ps.isEmpty then "&" ++ ident s else ident s ++ parentText o ps false
      render o ps relative ts (acc ++ v) false false
    else if comb p && (!start || (relative && acc.isEmpty)) then
      render o ps relative ts (acc ++ sp o ++ p ++ sp o ++ ident s) false false
    else none
  | .tok ("&",_) :: .tok ("*",_) :: ts, acc, _, false =>
    render o ps relative ts (acc ++ (if ps.isEmpty then "&*" else "*" ++ parentText o ps false)) false false
  | .block "[" body :: ts, acc, _, false => do
    let x ← attrSel o body
    render o ps relative ts (acc ++ x) false false
  | .tok (p,s) :: ts, acc, start, elem => do
    if p == "c" || p == "e" then render o ps relative ts (acc ++ s) false (elem || p == "e")
    else
      guard (!elem)
      if comb p then
        guard (!start || (relative && acc.isEmpty))
        render o ps relative ts (acc ++ sp o ++ p ++ sp o) true false
      else if p == "&" then
        render o ps relative ts (acc ++ parentText o ps acc.isEmpty) false false
      else
        guard (start && (p == "i" || p == "*"))
        let skip := p == "*" && (ts.head?.map (fun x => !comb (sym x) && sym x != " ")).getD false
        let v := if skip then "" else if p == "*" then "*" else ident s
        render o ps relative ts (acc ++ v) false false
  | _,_,_,_ => none

def hasAmp : Group → Bool
  | .tok ("&",_) => true
  | .block "(" ts => ts.any (·.1 == "&")
  | _ => false

def one (o : Options) (ps : List String) (nested : Bool) (mode : String)
    (sub : Sub) (xs : List Group) : Option String := do
  let some h := xs.head? | none
  let gs ← compilePseudos o sub (mode != "") (xs.length+1) xs
  let gs := if nested && (comb (sym h) || !(xs.any hasAmp)) then
      Group.tok ("&","&") :: (if comb (sym h) then gs else .tok (" "," ") :: gs)
    else gs
  render o ps (mode == "has") gs "" true false

def normalize (o : Options) (ps : List String) : Nat → Bool → Sub
  | 0, _, _, _ => none
  | n+1, nested, mode, ts => do
    let xs := parts (← group ts)
    let f := one o ps nested mode (normalize o ps n false)
    if ["is","where","has"].contains mode then return xs.filterMap f
    let ys ← xs.mapM f
    if mode == "of" then return [String.intercalate (comma o) ys]
    return ys

def selectors (o : Options) (parent : List String) (nested : Bool) (raw : String) : List String :=
  let ps := if !nested && lowerNesting o then [":scope"] else parent
  ((lex raw).bind (normalize o ps (raw.length+1) nested "")).getD []

-- A selector with a feature unknown to a target is put in its own rule.
-- This keeps it from invalidating the compatible portion of the list.
def unsupported (o : Options) (k : String) : Bool :=
  match k with
  | "is" | "where" => old o 88 78 14
  | "has" => old o 105 121 16
  | "focus-visible" => old o 86 85 16
  | "focus-within" => old o 60 52 11
  | "placeholder" => old o 57 51 11
  | "placeholder-shown" => old o 47 51 9
  | "selection" => old o 1 62 1
  | "read-only" | "read-write" => old o 1 78 4
  | "any-link" => old o 65 50 9
  | "fullscreen" => old o 71 64 17
  | "marker" => old o 86 68 12
  | "autofill" => old o 110 86 15
  | "file-selector-button" | "part" | "host" | "slotted" => true
  | "user-invalid" | "user-valid" => old o 119 88 17
  | "defined" => old o 54 63 11
  | "scope" => old o 27 32 7
  | "lang" | "not" | "dir" | "nth-child" | "nth-last-child"
  | "nth-of-type" | "nth-last-of-type" => false
  | _ => !(legacy k || pseudos.contains k)

def splitRule (o : Options) (s : String) : Bool := Id.run do
  if s.contains " of " && s.contains ":nth-" && old o 111 113 9 then return true
  let mut colon := false
  let mut depth := 0
  for t in (lex s).getD [] do
    if t.1 == "(" then depth := depth + 1
    if t.1 == ")" then depth := depth - 1
    if depth == 0 && colon && t.1 == "i" && unsupported o t.2 then return true
    if t.1 == "]" && ((s.contains " i]" && old o 49 47 9) ||
      (s.contains " s]" && old o 999 66 999)) then return true
    colon := t.1 == ":"
  return false

def webkit (o : Options) (c safari : Nat) :=
  o.targets.any fun (b,v) => match b with
    | "chrome" | "android" | "and_chr" => v < c
    | "safari" | "ios_saf" => v < safari
    | "opera" => v < c - 14 && v >= 15
    | "edge" => v >= 79 && v < c
    | _ => false

def vendorName (o : Options) (v k : String) : String :=
  let ff := isOld o "firefox"
  let ie := isOld o "ie" 12
  let ms := ie || isOld o "edge" 19
  match v,k with
  | "webkit", "placeholder" => if webkit o 57 11 then "-webkit-input-placeholder" else k
  | "webkit", "fullscreen" => if webkit o 71 17 then "-webkit-full-screen" else k
  | "webkit", "file-selector-button" => if webkit o 89 15 then "-webkit-file-upload-button" else k
  | "webkit", "autofill" => if webkit o 110 15 then "-webkit-autofill" else k
  | "webkit", "any-link" => if webkit o 65 9 then "-webkit-any-link" else k
  | "webkit", "is" => if webkit o 88 14 then "-webkit-any" else k
  | "moz", "is" => if ff 78 then "-moz-any" else k
  | "moz", "placeholder" | "moz", "placeholder-shown" => if ff 51 then "-moz-" ++ k else k
  | "moz", "any-link" => if ff 50 then "-moz-any-link" else k
  | "moz", "fullscreen" => if ff 64 then "-moz-full-screen" else k
  | "moz", "selection" => if ff 62 then "-moz-selection" else k
  | "moz", "read-only" | "moz", "read-write" => if ff 78 then "-moz-" ++ k else k
  | "ms", "placeholder" => if ms && !isOld o "ie" 10 then "-ms-input-placeholder" else k
  | "ms", "placeholder-shown" => if ie then "-ms-placeholder-shown" else k
  | "ms", "fullscreen" => if (ie && !isOld o "ie" 11) || isOld o "edge" 15 then "-ms-fullscreen" else k
  | "ms", "file-selector-button" => if ms then "-ms-browse" else k
  | _,_ => k

def vendorSel (o : Options) (v s : String) : String := Id.run do
  if !(s.contains ':') then return s
  let mut out := ""
  let mut changed := false
  let mut colon := false
  let ts := (lex s).getD []
  let mut allowAny := true
  if s.contains ":is(" then
    for g in (ts |> group).getD [] do
      if let .block "(" args := g then
        if !(parts ((group args).getD [])).all simple then allowAny := false
  for t in ts do
    if colon && t.1 == "i" && (allowAny || t.2 != "is") then
      let k := vendorName o v t.2
      changed := changed || k != t.2
      out := out ++ ident k
    else out := out ++ rawTok t
    colon := t.1 == ":"
  return if changed then out else s

def variants (o : Options) (sels : List String) : List (List String) :=
  if o.targets.isEmpty || sels.isEmpty then [sels]
  else
    let (split,ok) := sels.partition (splitRule o)
    let groups := (if ok.isEmpty then [] else [ok]) ++ split.map (fun x => [x])
    groups.flatMap fun xs =>
      (["webkit","moz","ms"].filterMap fun v =>
        let ys := xs.map (vendorSel o v)
        if ys == xs then none else some ys) ++ [xs]

end Css.Selector

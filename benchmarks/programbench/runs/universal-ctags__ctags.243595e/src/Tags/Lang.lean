import Tags.Types
namespace Tags.Lang
open Tags.Types

structure Tok where
  val : String := ""
  ln : Nat := 0
  sp : Bool := false
  stop : Nat := 0
  deriving Inhabited

abbrev StreamT := Array Tok
def tok (a : StreamT) (i : Nat) := a[i]?.getD {}
def val (a : StreamT) (i : Nat) := (tok a i).val
def ln (a : StreamT) (i : Nat) := (tok a i).ln
def step (a : StreamT) (i : Nat) := max (i+1) (tok a i).stop
def quoted (x : String) := x.startsWith "\"" || x.startsWith "'" || x.startsWith "`"
def bare (x : String) := if quoted x then take (drop x 1) (x.length-2) else x
def word (x : String) := x != "" && isIdent (x.toList.headD ' ')

-- Retain spacing and matching delimiters for signatures and balanced skips.
def lex (s : Src) : StreamT := Id.run do
  let mut a : StreamT := #[]
  let mut stack : List Nat := []
  let mut block := ""
  let hash := ["Sh","Ruby","PHP"].contains s.lang
  let slash := !["Sh","Ruby","SQL","Lua"].contains s.lang
  for l in [:s.lines.size] do
    let cs := (s.lines[l]?.getD "").toList.toArray
    let c := fun j => cs[j]?.getD ' '
    let mut next := 0
    for i in [:cs.size] do
      if i < next then continue
      let x := c i
      let y := c (i+1)
      let xy := String.ofList [x,y]
      if block != "" then
        if xy == block then
          block := ""
          next := i+2
        continue
      if x.isWhitespace then continue
      if (hash && x == '#') || (slash && xy == "//") || (["Lua","SQL"].contains s.lang && xy == "--") then break
      if xy == "/*" && (slash || s.lang == "SQL") then
        block := "*/"
        next := i+2
        continue
      if s.lang == "PHP" && xy == "<?" then
        next := i + (if c (i+2) == 'p' then 5 else 2)
        continue
      let mut j := i+1
      if isIdent x then
        for k in [i+1:cs.size] do
          if !isIdent (c k) then break
          j := k+1
      else if x == '"' || x == '`' || (x == '\'' && !(s.lang == "Rust" && isIdent y && c (i+2) != '\'')) then
        let mut esc := false
        for k in [i+1:cs.size] do
          j := k+1
          if !esc && c k == x then break
          esc := !esc && c k == '\\'
      else if ["::","->","=>","<<",":="].contains xy then j := i+2
      let v := String.ofList (cs.extract i j).toList
      if ["(","[","{"].contains v then stack := a.size :: stack
      if [")","]","}"].contains v then
        if let h::hs := stack then
          stack := hs
          a := a.set! h { tok a h with stop := a.size+1 }
      a := a.push ⟨v,l+1,i > next || i == 0,0⟩
      next := j
  return a

def render (a : StreamT) (i j : Nat) : String := Id.run do
  let mut r := ""
  for k in [i:min a.size j] do
    r := r ++ (if k > i && (tok a k).sp then " " else "") ++ val a k
  return r

def findAt (a : StreamT) (i : Nat) (ends : List String) (lineOnly := false) (angles := false) : Nat := Id.run do
  let mut skip := i
  let mut depth := 0
  for j in [i:a.size] do
    if j < skip then continue
    let v := val a j
    if depth == 0 && (ends.contains v || (lineOnly && j > i && ln a j != ln a (j-1) && val a (j-1) != ",")) then return j
    if angles then
      if v == "<" then depth := depth+1
      if v == ">" then depth := depth-1
    skip := step a j
  return a.size

def mk (a : StreamT) (i : Nat) (k kind : String) (p : Tag := default) (sep := ".") : Tag :=
  { name := bare (val a i), line := ln a i, k, kind, scopeKind := p.kind
    scope := joinScope p.scope p.name sep }

def ty (x : String) := if x == "" then "" else "typename:" ++ x
def lastLn (a : StreamT) (j : Nat) := if (tok a j).stop == 0 then 0 else ln a (step a j - 1)

def goTags (a : StreamT) : Array Tag := Id.run do
  let v := val a
  let mut out : Array Tag := #[]
  let mut pkg : Tag := default
  let mut owner : Tag := default
  let mut close := 0
  let mut group := ""
  let mut finish := 0
  let mut skip := 0
  for i in [:a.size] do
    if i < skip || v i == ";" then continue
    if i >= finish then group := ""
    let inside := i < close
    let cmd := if inside then owner.kind else if group != "" then group else v i
    let mut j := if inside || group != "" then i else i+1
    if !inside && group == "" && ["import","const","type","var"].contains cmd && v j == "(" then
      group := cmd
      finish := step a j - 1
      skip := j+1
      continue
    if cmd == "package" then
      pkg := mk a j "p" "package"
      out := out.push pkg
      skip := j+1
    else if cmd == "import" then
      let k := if quoted (v j) then j else j+1
      if quoted (v k) then
        out := out.push { mk a k "p" "package" with role := "imported" }
        if j < k && word (v j) && v j != "_" then
          out := out.push { mk a j "a" "packageName" pkg with typeref := "package:" ++ bare (v k) }
      skip := k+1
    else if cmd == "type" && word (v j) then
      let mut b := j+1
      if v b == "[" then b := step a b
      if v b == "=" then b := b+1
      if ["struct","interface"].contains (v b) && v (b+1) == "{" then
        owner := { mk a j (if v b == "struct" then "s" else "i") (v b) pkg with endLine := lastLn a (b+1) }
        out := out.push owner
        close := step a (b+1) - 1
        skip := b+2
      else
        skip := findAt a b [";",")"] true
        out := out.push { mk a j "t" "type" pkg with typeref := ty (render a b skip) }
    else if cmd == "func" || (cmd == "interface" && v (j+1) == "(") then
      let mut parent := if inside then owner else pkg
      if v j == "(" then
        let base := if v (j+1) == "*" || v (j+2) == ")" || v (j+2) == "[" then j+1 else j+2
        let n := if v base == "*" then base+1 else base
        parent := (out.find? (fun t => t.name == v n && ["struct","type","interface"].contains t.kind)).getD (mk a n "s" "struct" pkg)
        let f := step a j
        if base == j+2 then
          out := out.push { mk a (j+1) "r" "receiver" (mk a f "f" "func" parent) with typeref := ty (v n) }
        j := f
      let b := if v (j+1) == "[" then step a (j+1) else j+1
      if v b != "(" then continue
      let r := step a b
      let e := if ln a r != ln a (r-1) then r else findAt a r ["{",";","}"] true
      let body := !inside && v e == "{"
      let t := if inside then mk a j "M" "methodSpec" parent else mk a j "f" "func" parent
      out := out.push { t with signature := render a b r, typeref := ty (render a r e)
                              , endLine := if body then lastLn a e else 0 }
      skip := if body then step a e else e
    else if ["const","var","struct","interface"].contains cmd then
      let e := findAt a j [";",")","}"] true
      skip := e
      let mut names := #[j]
      let mut b := j+1
      for k in [j+1:e] do
        if k == b && v k == "," then
          names := names.push (k+1)
          b := k+2
      let mut stop := e
      for k in [b:e] do
        if v k == "=" || quoted (v k) then
          stop := k
          break
      if inside && (b >= stop || v j == "*" || v b == "." || cmd == "interface") then
        let n := if v j == "*" then j+1 else j
        let n := if v (n+1) == "." then n+2 else n
        if word (v n) then out := out.push { mk a n "m" "member" owner with typeref := ty (render a j stop) }
      else
        let typ := ty (render a b stop)
        for n in names do
          let t := if inside then mk a n "m" "member" owner else if cmd == "const" then mk a n "c" "const" pkg else mk a n "v" "var" pkg
          if word (v n) then out := out.push { t with typeref := typ }
  return out

def rustNames : List (String × String × String) :=
  [("mod","n","module"),("struct","s","struct"),("trait","i","interface"),("enum","g","enum"),
   ("type","t","type"),("union","u","union"),("static","v","variable"),("const","C","constant"),
   ("impl","c","implementation"),("macro_rules","M","macro"),("macro","M","macro")]

def braceTags (a : StreamT) (lang : String) : Array Tag := Id.run do
  let rs := lang == "Rust"
  let php := lang == "PHP"
  let kt := lang == "Kotlin"
  let v := val a
  let mut out : Array Tag := #[]
  let mut stack : List (Nat × Tag) := []
  let mut skip := 0
  let mut access := ""
  for i in [:a.size] do
    if i < skip then continue
    if let (endAt,_)::rest := stack then
      if i >= endAt then stack := rest
    let p := (stack.headD (0,default)).2
    let x := v i
    let sep := if rs then "::" else if php then (if p.kind == "namespace" then "\\" else "::") else "."
    let make := fun n k kind => mk a n k kind p (if php then "\\" else sep)
    if ["}", ";",","].contains x then
      access := ""
      continue
    if ["[","(","{"].contains x then
      skip := step a i
      continue
    if !rs && ["public","private","protected","internal"].contains x then
      access := x
      continue
    let mut t : Tag := default
    let mut body := false
    let mut j := i+1
    if rs && ["struct","union","enum"].contains p.kind then
      if !word x || x == "pub" then continue
      if p.kind == "enum" then t := make i "e" "enumerator"
      else if v j == ":" then t := make i "P" "field"
      skip := findAt a j [",","}"] false true
    else if (rs && x == "fn") || (php && x == "function") || (kt && x == "fun") then
      if v j == "&" then j := j+1
      if !word (v j) then continue
      let meth := rs && ["implementation","interface"].contains p.kind
      t := if meth then make j "m" "method" else make j "f" "function"
      let b := findAt a (j+1) ["(","{",";"] false true
      if v b != "(" then continue
      let e := step a b
      let r := findAt a e ["{",";","where","="] kt
      t := { t with signature := render a b (if rs then r else e) }
      if php && v e == ":" then t := { t with typeref := ty (render a (e+1) r) }
      j := r
      body := true
    else if rs then
      let some (k,kind) := rustNames.lookup x | continue
      if x == "const" && ["fn","unsafe"].contains (v j) then continue
      if v j == "!" || v j == "mut" then j := j+1
      if x == "impl" then
        let e := findAt a j ["{","where",";"] false true
        if v j == "<" then j := findAt a (j+1) [">"] false true + 1
        let f := findAt a j ["for","{","where",";"] false true
        if f < e then j := f+1
        for n in [j:e] do
          if v n == "<" then break
          if word (v n) then t := make n k kind
      else if word (v j) then t := make j k kind
      body := true
    else if ["class","interface","trait","namespace","enum","struct","object","package"].contains x then
      if !word (v j) then continue
      let k := if x == "trait" then "t" else if x == "package" then "p" else take x 1
      t := make j k x
      j := j+1
      if ["namespace","package"].contains x then
        j := if v j == ";" || v j == "{" || ln a j != ln a i then j else findAt a j [";","{"] true
        t := { t with name := render a (i+1) j }
        if v j != "{" then stack := [(a.size,t)]
      else if ["extends","implements",":"].contains (v j) then
        let e := findAt a (j+1) ["{",";"] kt
        t := { t with inherits := (render a (j+1) e).replace " implements " "," }
      body := true
    else if php && x == "$" && word (v j) && (v (j+1) == "=" || p.kind == "class" || access != "") then
      t := make j "v" "variable"
      skip := j+1
    else if x == "const" || (php && x == "define" && v j == "(") then
      t := make (if x == "define" || lang == "C#" then j+1 else j) "d" "constant"
    else if kt && ["val","var"].contains x then
      t := make j "p" "property"
    else if lang == "C#" && word x && ["class","struct","interface","enum"].contains p.kind then
      if v j == "(" then
        t := { make i "m" "method" with signature := render a j (step a j) }
        body := true
      else if v j == "{" || v j == "=>" then
        t := make i "p" "property"
        body := true
      else if p.kind == "enum" then t := make i "e" "enumerator"
      else if [";","=",","].contains (v j) then t := make i "f" "field"
    if t.name == "" then continue
    if rs then t := { t with qual := some "" }
    else
      t := { t with access }
      if php && t.scope != "" then t := { t with qual := some (joinScope t.scope t.name sep) }
      access := ""
    if body then
      let b := if kt && j > i+1 && ln a j != ln a (j-1) && v j != "{" then j else findAt a j ["{",";"] kt
      skip := b
      if v b == "{" then
        if ["function","method","macro","variable","constant"].contains t.kind then skip := step a b
        else
          stack := (step a b - 1,t)::stack
          skip := b+1
        if lang == "C#" then t := { t with endLine := lastLn a b }
    out := out.push t
  return out

def scriptTags (a : StreamT) (lang : String) : Array Tag := Id.run do
  let v := val a
  let mut out : Array Tag := #[]
  let mut stack : List (Tag × Option Nat) := []
  let mut skip := 0
  for i in [:a.size] do
    if i < skip then continue
    let x := v i
    let j := i+1
    let first := i == 0 || ln a i != ln a (i-1) || [";","{","then","do"].contains (v (i-1))
    if lang == "Sh" then
      let mut b := j
      if first && word x then
        for k in [j:a.size] do
          if (tok a k).sp || !(word (v k) || ["-","."].contains (v k)) then break
          b := k+1
      if x == "function" || (first && word x && v b == "(" && v (b+1) == ")") then
        let n := if x == "function" then j else i
        let e := findAt a n ["(","{",";"] true
        out := out.push { mk a n "f" "function" with name := (render a n e).splitOn " " |>.headD "" }
        skip := e
      else if first && x == "alias" then
        let e := findAt a j ["=",";"] true
        if v e == "=" then out := out.push { mk a j "a" "alias" with name := render a j e }
      else if first && ["source","."].contains x then
        let mut e := j+1
        for k in [j+1:a.size] do
          if (tok a k).sp || v k == ";" then break
          e := k+1
        out := out.push { mk a j "s" "script" with name := bare (render a j e), role := "loaded" }
      continue
    if lang == "Lua" then
      if x == "function" then
        if v j == "(" && i >= 2 && v (i-1) == "=" then
          let mut n := i-2
          for _ in [:i] do
            if n < 2 || v (n-1) != "." then break
            n := n-2
          out := out.push { mk a n "f" "function" with name := render a n (i-1) }
        else if word (v j) then
          let b := findAt a j ["("] true
          out := out.push { mk a j "f" "function" with name := render a j b }
      continue
    let p := (stack.headD (default,none)).1
    if x == "end" then
      if let (_,n)::rest := stack then
        stack := rest
        if let some k := n then
          out := out.set! k { out[k]! with endLine := ln a i }
    else if x == "do" || (first && ["if","unless","while","for","until","begin","case"].contains x) then
      stack := (p,none)::stack
    else if x == "class" || x == "module" || x == "def" then
      if x == "class" && v j == "<<" then
        stack := ({ p with extra := "singleton" },none)::stack
        continue
      let mut t : Tag := default
      let mut n := j
      for _ in [j:a.size] do
        if !["::","."].contains (v (n+1)) then break
        n := n+2
      if x == "def" then
        t := if n > j || p.extra == "singleton" then mk a n "F" "singletonMethod" p else mk a n "f" "method" p
        let mut b := n+1
        if ["!","?","="].contains (v b) && !(tok a b).sp then
          t := { t with name := t.name ++ v b }
          b := b+1
        if v b == "(" then
          skip := step a b
          t := { t with signature := render a b skip }
        else
          skip := if ln a b == ln a n then findAt a b [";","="] true else b
          t := { t with signature := "(" ++ render a b skip ++ ")" }
      else
        t := mk a n (if x == "module" then "m" else "c") x p
        if n > j then t := { t with scope := (render a j (n-1)).replace "::" ".", scopeKind := "module" }
        skip := findAt a n [";"] true
        if v (n+1) == "<" then t := { t with inherits := render a (n+2) skip }
      t := { t with qual := some "" }
      if x != "def" || v skip != "=" then stack := (t,some out.size)::stack
      out := out.push t
    else if ["attr_accessor","attr_reader","attr_writer","attr"].contains x then
      skip := findAt a j [";"] true
      for n in [j:skip] do
        if quoted (v n) || v (n-1) == ":" then
          let t := { mk a n "a" "accessor" p with qual := some "" }
          if x != "attr_writer" then out := out.push t
          if x == "attr_writer" || x == "attr_accessor" then out := out.push { t with name := t.name ++ "=" }
    else if first && (x.toList.headD ' ').isUpper && v j == "=" then
      out := out.push { mk a i "C" "constant" p with qual := some "" }
  return out

def sqlTags (a : StreamT) : Array Tag := Id.run do
  let v := fun n => (val a n).toLower
  let mut out : Array Tag := #[]
  let mut skip := 0
  for i in [:a.size] do
    if i < skip || v i != "create" then continue
    let mut j := i+1
    for n in [j:a.size] do
      if !["or","replace","temporary","temp","unique","materialized"].contains (v n) then break
      j := n+1
    let kind := v j
    let some k := [("table","t"),("view","w"),("function","f"),("procedure","p"),("trigger","T"),("index","i"),("schema","s")].lookup kind | continue
    j := if v (j+1) == "if" then j+4 else j+1
    if v (j+1) == "." then j := j+2
    let t := mk a j k kind
    out := out.push t
    if kind == "table" && v (j+1) == "(" then
      skip := step a (j+1)
      let mut start := j+2
      for n in [start:skip-1] do
        if n < start then continue
        if !["primary","unique","foreign","check","constraint","key","index"].contains (v n) then
          out := out.push (mk a n "F" "field" t)
        start := findAt a n [",",")"] + 1
  return out

def parse (s : Src) : List Tag :=
  let a := lex s
  match s.lang with
  | "Go" => (goTags a).toList
  | "Rust" | "PHP" | "C#" | "Kotlin" => (braceTags a s.lang).toList
  | "Ruby" | "Lua" | "Sh" => (scriptTags a s.lang).toList
  | "SQL" => (sqlTags a).toList
  | _ => []

end Tags.Lang

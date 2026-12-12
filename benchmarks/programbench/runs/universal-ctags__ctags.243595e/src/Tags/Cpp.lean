import Tags.Types
namespace Tags.Cpp
open Tags.Types

private inductive Tok where
  | mk (v : String) (ln stop : Nat) (inside : List Tok)
  deriving Inhabited
private abbrev Ts := List Tok
private def val : Tok → String | .mk v _ _ _ => v
private def line : Tok → Nat | .mk _ n _ _ => n
private def stop : Tok → Nat | .mk _ _ n _ => n
private def sub : Tok → Ts | .mk _ _ _ a => a
private def tok (v : String) (n : Nat) := Tok.mk v n n []
private def hd (a : Ts) := val (a.headD default)
private def last (a : Ts) := val (a.getLast?.getD default)
private def nameOk (v : String) :=
  v.toList.head?.any fun c => (isIdent c && !c.isDigit) || c == '$'
private def render (a : Ts) : String := Id.run do
  let mut r := ""
  let mut p := ""
  for t in a do
    let v := val t
    if p != "" && !["::",","].contains p && !["::",","].contains v &&
       !v.startsWith "<" && !v.startsWith "[" &&
       !(v.startsWith "(" && (p == ")" || p.endsWith ")" || p == "decltype" || p == "noexcept")) &&
       !(p == "*" && v == "*") then r := r ++ " "
    r := r ++ v
    p := v
  return r

private def lex (str : String) (n : Nat) (block : Bool) : Ts × Bool := Id.run do
  let mut b := block
  let mut cs := str.toList
  let mut ts := #[]
  for _ in [:cs.length] do
    let c :: xs := cs | break
    cs := xs
    let d := xs.headD ' '
    if b then
      if c == '*' && d == '/' then
        b := false
        cs := xs.drop 1
    else if c == '/' && d == '/' then break
    else if c == '/' && d == '*' then
      b := true
      cs := xs.drop 1
    else if !c.isWhitespace then
      let mut w := [c]
      if isIdent c || c == '$' then
        let more := xs.takeWhile (fun x => isIdent x || x == '$')
        cs := xs.drop more.length
        w := c :: more
      else if c == '"' || c == '\'' then
        let mut esc := false
        for x in xs do
          cs := cs.drop 1
          w := x :: w
          if !esc && x == c then break
          esc := !esc && x == '\\'
        w := w.reverse
      else if c == '.' && xs.take 2 == ['.', '.'] then
        w := ['.','.','.']
        cs := xs.drop 2
      else if ["::","&&","->","++","--","==","!=","||","<=",">=","##"].contains (String.ofList [c,d]) then
        w := [c,d]
        cs := xs.drop 1
      ts := ts.push (tok (String.ofList w) n)
  return (ts.toList,b)

-- Collapse balanced delimiters, keeping source positions and the tokenized interiors.
private def group (ts : Ts) (cpp : Bool) : Ts := Id.run do
  let mut stack : List (Tok × Ts) := []
  let mut acc : Ts := []
  for t in ts do
    let v := val t
    let op := match v with
      | ")" => "(" | "]" => "[" | "}" => "{" | ">" => "<" | _ => ""
    if [";",")","]","}"].contains v then
      for (l,a) in stack do
        if val l != "<" then break
        acc := acc ++ (l :: a)
        stack := stack.drop 1
    if op != "" && stack.head?.any (fun e => val e.1 == op) then
      let (l,a) := stack.headD default
      stack := stack.drop 1
      let items := acc.reverse
      let text := if op == "{" then "{}" else op ++ render items ++ v
      acc := .mk text (line l) (line t) items :: a
    else if ["(","[","{"].contains v ||
        (cpp && v == "<" && nameOk (hd acc) && hd acc != "operator") then
      stack := (t,acc) :: stack
      acc := []
    else
      acc := t :: acc
  for (l,a) in stack do
    if val l == "{" then acc := .mk "{}" (line l) (stop (ts.getLast?.getD default)) acc.reverse :: a
    else acc := acc ++ (l :: a)
  return acc.reverse

private def comma (a : Ts) := a.splitOnP (fun t => val t == ",")
private def header (s : Src) :=
  let flag := s.opt "h" "default"
  let ext := ((s.path.splitOn ".").getLast?.getD "")
  let defs := ["h","H","hh","hpp","hxx","h++","inc","def"]
  if flag == "default" then defs.contains ext else
    (flag.startsWith "+" && defs.contains ext) || (flag.splitOn ".").contains ext

private def preprocess (s : Src) : Ts × List Tag := Id.run do
  let mut tags := #[]
  let mut ts := #[]
  let mut block := false
  let mut skip := false
  let mut cond : List (Bool × Bool) := []
  let mut buf := ""
  let mut defs : List (String × String) := []
  let expand := ["yes","true","1"].contains (s.opt "param-CPreProcessor._expand")
  for (k,v) in s.opts do
    if ["I","D","param-CPreProcessor.define","param-CPreProcessor.ignore"].contains k then
      for x in v.splitToList (fun c => c.isWhitespace || c == ',') do
        if ident x != "" then defs := (ident x, if x.endsWith "+" then "+" else right x "=") :: defs
  for i in [:s.lines.size] do
    let raw := s.lines[i]!
    if raw.endsWith "\\" then
      buf := buf ++ take raw (raw.length - 1) ++ "\n"
      continue
    let n := i+1 - ((buf.splitOn "\n").length - 1)
    let st := buf ++ raw
    buf := ""
    let (xs,b) := lex st n block
    block := b
    if hd xs == "#" then
      let cmd := hd (xs.drop 1)
      let args := xs.drop 2
      let nm := hd args
      if ["if","ifdef","ifndef"].contains cmd then
        let off := cmd == "if" && nm == "0" && !["yes","on","true","1",""].contains (s.opt "if0" (s.opt "param-CPreProcessor.if0" "no"))
        cond := (skip,off) :: cond
        skip := skip || off
      else if cmd == "endif" then
        skip := (cond.headD default).1
        cond := cond.drop 1
      else if cmd == "else" || cmd == "elif" then
        if let (outer,off) :: rest := cond then
          skip := outer || (!off && ts.size > 0 && val (ts.back?.getD default) != ";"
            && val (ts.back?.getD default) != "}")
          cond := (outer,false) :: rest
      else if !skip && nm != "" then
        if cmd == "include" || cmd == "include_next" || cmd == "import" then
          let sys := nm == "<"
          let file := if sys then String.join (((args.drop 1).takeWhile (fun t => val t != ">")).map val)
                      else if nm.startsWith "\"" then take (drop nm 1) (nm.length-2) else nm
          tags := tags.push { tag file n "h" with role := if sys then "system" else "local", truncate := true }
        else if cmd == "undef" then
          tags := tags.push { tag nm n "d" with role := "undef", truncate := true, file := !header s }
          defs := defs.filter (·.1 != nm)
        else if cmd == "define" then
          let rest := right (unlead (right st "define")) nm
          let mut sig := ""
          if rest.startsWith "(" then
            let ps := (left (drop rest 1) ")").splitOn "," |>.map trim
            sig := "(" ++ String.intercalate "," ps ++ ")"
            for j in [:ps.length] do
              let p := ident ps[j]!
              if p != "" then
                tags := tags.push { tag p n "D" with scope := nm, scopeKind := "macro", nth := some j, qual := some "" }
          else if expand then defs := (nm, rest) :: defs
          tags := tags.push { tag nm n "d" with signature := sig, file := !header s, truncate := true, endLine := i+1 }
    else if !skip then
      if defs.isEmpty then ts := ts ++ xs.toArray
      else
        let mut ignoreArgs := 0
        let mut plus := false
        for t in xs do
          let w := val t
          if (plus && w == "(") || ignoreArgs > 0 then
            if w == "(" then ignoreArgs := ignoreArgs + 1
            if w == ")" then ignoreArgs := ignoreArgs - 1
            plus := false
            continue
          plus := false
          match defs.lookup w with
          | some "+" => plus := true
          | some x => ts := ts ++ (lex x n false).1.toArray
          | none => ts := ts.push t
  return (ts.toList,tags.toList)

private structure Ctx where
  sc : String := ""
  kind : String := ""
  access : String := ""
  src : Bool
  cpp : Bool
  hidden : Bool := false
private def Ctx.child (c : Ctx) (nm k : String) (ac := "") : Ctx :=
  { c with sc := joinScope c.sc nm "::", kind := k, access := ac }
private def Ctx.make (c : Ctx) (nm : Tok) (k : String) (file : Bool) : Tag :=
  { tag (val nm) (line nm) k with scope := c.sc, scopeKind := c.kind, access := c.access, file }
private def Ctx.localFn (c : Ctx) := c.kind == "function"

private structure Out where
  tags : Array Tag := #[]
  hash : String
  num : Nat := 0
private abbrev M := StateM Out
private def emit (t : Tag) : M Unit := modify fun o => { o with tags := o.tags.push t }
private def hex (n size : Nat) : String := Id.run do
  let mut s := ""
  let mut x := n
  for _ in [:size] do
    s := String.singleton ("0123456789abcdef".toList[x%16]!) ++ s
    x := x / 16
  return s
private def anon (k n : Nat) : M Tok := do
  let o ← get
  set { o with num := o.num + 1 }
  return tok ("__anon" ++ o.hash ++ hex (o.num+1) 2 ++ hex k 2) n

private def keys := ["struct","enum","union","class","namespace"]
private def accessKeys := ["public","protected","private"]
private def mods := ["static","extern","inline","typedef","virtual","register","friend","explicit","mutable","constexpr","consteval","constinit","thread_local","__inline","__inline__","__extension__","__forceinline","_Noreturn","__stdcall","__cdecl"]
private def quals := ["const","volatile","restrict","typename","__restrict","__restrict__"]
private def prim := ["void","char","short","int","long","float","double","signed","unsigned","bool","auto","_Bool","wchar_t","char16_t","char32_t","size_t"]
private def ptr := ["*","&","&&"]
private def par (t : Tok) := (val t).startsWith "("
private def cut (a : Ts) (w : String) := a.takeWhile (fun t => val t != w)
private def after (a : Ts) (w : String) := a.drop ((cut a w).length+1)
private def has (a : Ts) (w : String) := a.any (fun t => val t == w)
private def clean (a : Ts) := a.filter fun t => !mods.contains (val t) && !(val t).startsWith "\""
private def tr (a : Ts) : String :=
  if a.isEmpty then ""
  else if keys.contains (hd a) then hd a ++ ":" ++ render (a.drop 1)
  else "typename:" ++ render a

-- Return the identifier, its type, and the shared specifiers for later declarators.
private def decl (a : Ts) : Option (Tok × Ts × Ts) := Id.run do
  let b := clean (cut (cut (cut a "=") ":") "{}")
  let pre := b.takeWhile (fun t => !par t && !(val t).startsWith "[")
  let tail := b.drop pre.length
  if let p :: more := tail then
    if par p && ptr.contains (hd (sub p)) && !more.isEmpty then
      let ns := sub p
      let nm := ns.getLast?.getD default
      if nameOk (val nm) then
        return some (nm, pre ++ [tok ("(" ++ render ns.dropLast ++ ")") (line p)] ++ more,pre)
  let some nm := pre.getLast? | return none
  let v := val nm
  if !nameOk v || prim.contains v || quals.contains v || keys.contains v then return none
  let ty := pre.dropLast
  if last ty == "::" || !ty.any (fun t => nameOk (val t) && !keys.contains (val t) && !quals.contains (val t)) then return none
  if ty.any (fun t => !(nameOk (val t) || ptr.contains (val t) || val t == "::" || ((val t).startsWith "<" && (val t).endsWith ">"))) then return none
  let base := ty.takeWhile fun t => !ptr.contains (val t)
  return some (nm, ty ++ tail.takeWhile (fun t => (val t).startsWith "["),base)

private def params (c : Ctx) (p : Tok) (templ := false) : M Unit := do
  let mut j := 0
  for xs in comma (sub p) do
    let a := cut xs "="
    if a.isEmpty || hd a == "..." || (a.length == 1 && hd a == "void") then continue
    let k := if templ then "Z" else "z"
    if templ && ["typename","class"].contains (hd a) then
      if let some nm := a.getLast? then
        if a.length > 1 then
          emit { c.make nm k false with typeref := "meta:" ++ hd a, nth := some j }
    else
      let d := decl a
      let nm ← match d with
        | some (t,_,_) => pure t
        | none => anon 13 (line (a.headD default))
      let ty := match d with | some (_,t,_) => t | none => a
      emit { c.make nm k (!templ) with
        typeref := tr ty
        nth := some j
        extra := if d.isNone then "anonymous" else ""
        qual := if templ then none else some "" }
    j := j+1

private def stripAttrs (xs : Ts) : Ts := Id.run do
  let mut a := #[]
  let mut skip := false
  for t in xs do
    if skip && par t then
      skip := false
      continue
    skip := ["__attribute__","__declspec","alignas","asm","__asm__"].contains (val t)
    if !skip && !(val t).startsWith "[[" then a := a.push t
  return a.toList

private def templatePart (xs : Ts) : Tok × Ts :=
  if hd xs == "template" && (hd (xs.drop 1)).startsWith "<" then
    ((xs.drop 1).headD default,xs.drop 2)
  else (default,xs)

private def unqual (c : Ctx) (before : Ts) : Ctx × Ts := Id.run do
  let mut r := before.reverse
  let mut ns := []
  for _ in before do
    if hd r != "::" then break
    r := r.drop 1
    if (hd r).startsWith "<" then r := r.drop 1
    if !nameOk (hd r) then break
    ns := hd r :: ns
    r := r.drop 1
  if ns.isEmpty then return (c,r.reverse)
  return (c.child (String.intercalate "::" ns) "class",r.reverse)

private def controls := ["if","for","while","do","switch","else","try","catch","return","case","break","continue","goto","delete","new","throw","static_assert","_Static_assert","sizeof","co_return","assert","default"]

private def functionTag (c : Ctx) (a : Ts) (tp : Tok) (body : Bool) (finish : Nat) :
    M (Option Ctx) := do
  if c.localFn && !body then return none
  let mut pre := a.takeWhile (fun t => !par t)
  if hd pre == "decltype" then pre := a.take 2 ++ ((a.drop 2).takeWhile (fun t => !par t))
  if has pre "operator" && hd (a.drop pre.length) == "()" && (hd (a.drop (pre.length+1))).startsWith "(" then
    pre := a.take (pre.length+1)
  let p :: post := a.drop pre.length | return none
  if (has pre "," && !has pre "operator") || has pre "." || has pre "->" then return none
  let mut nm := pre.getLast?.getD default
  if has pre "operator" then
    let op := after pre "operator"
    nm := tok ("operator" ++ (if nameOk (hd op) then " " else "") ++ render op) (line nm)
    pre := cut pre "operator"
  else
    if has pre "=" || !nameOk (val nm) || prim.contains (val nm) then return none
    pre := pre.dropLast
    if last pre == "~" then
      pre := pre.dropLast
      nm := tok ("~" ++ val nm) (line nm)
  let (parent,ret) := unqual c pre
  let ty := if has post "->" then cut (after post "->") "=" else clean ret
  if ty.isEmpty && parent.access == "" && parent.sc == c.sc && !(body && !c.cpp) then return none
  if !body && (sub p).any (fun t => (val t).startsWith "\"" || (val t).toList.head?.any Char.isDigit) then return none
  let k := if body then "f" else "p"
  let priv := !body || c.access != "" || has ret "static" || c.hidden
  let sig := val p ++ (if has (cut post ":") "const" then " const" else "")
  emit { parent.make nm k (c.src && priv) with
    signature := sig
    typeref := tr ty
    endLine := finish
    impl := if has ret "virtual" then (if has post "0" then "pure virtual" else "virtual") else "" }
  let child := parent.child (val nm) (if body then "function" else "prototype")
  params child tp true
  params child p
  return some child

private def variables (c : Ctx) (a : Ts) (finish nth : Nat) : M Nat := do
  let mut base := []
  let mut j := nth
  let td := has a "typedef"
  for ds in comma a do
    let raw := base ++ ds
    let lhs := raw.takeWhile (fun t => !["=",":","{}"].contains (val t) && !par t && !(val t).startsWith "[")
    let (parent,spec) := if c.cpp && !c.localFn && last lhs.dropLast == "::" then
        unqual c lhs.dropLast else (c,lhs.dropLast)
    let body := if parent.sc == c.sc then raw else spec ++ raw.drop (lhs.length-1)
    let some (nm,ty,b) := decl body | break
    base := b
    let k := if td then "t" else if c.localFn then "l" else if c.access != "" then "m"
      else if has a "extern" then "x" else "v"
    let file := c.localFn || (c.src && (td || k == "m" || c.hidden || has a "static"))
    emit { parent.make nm k file with
      typeref := tr ty
      endLine := if td then 0 else finish
      nth := if k == "m" then some j else none
      qual := if k == "l" then some "" else none }
    if k == "m" then j := j+1
  return j

private def statement (c : Ctx) (xs : Ts) (finish nth : Nat) : M Nat := do
  let (tp,a) := templatePart (stripAttrs xs)
  if a.isEmpty || controls.contains (hd a) then return nth
  if hd a == "using" || hd a == "namespace" then
    if has a "=" then
      let alias := hd a == "namespace"
      let nm := hd (a.drop 1)
      emit { c.make ((a.drop 1).headD default) (if alias then "A" else "t") c.src with
        typeref := if alias then "namespace:" ++ render (after a "=") else tr (after a "=") }
      params (c.child nm "typedef") tp true
    else if hd a == "using" then
      let ns := hd (a.drop 1) == "namespace"
      let k := if ns then "U" else "N"
      emit (c.make (a.getLast?.getD default) k c.src)
    return nth
  if !has a "typedef" then
    if (← functionTag c a tp false finish).isSome then return nth
  return ← variables c a finish nth

private def kindInfo (kw : String) : String × Nat :=
  match kw with
  | "enum" => ("g",3)
  | "struct" => ("s",8)
  | "union" => ("u",10)
  | "class" => ("c",16)
  | _ => ("n",17)

private def containerTag (c : Ctx) (a : Ts) (tp t : Tok) : M (Option (Ctx × Ts)) := do
  let pre := cut a ":"
  if has pre "=" || pre.any par then return none
  let r := pre.dropWhile (fun x => !keys.contains (val x))
  let kw := hd r
  if kw == "" then return none
  let mut names := r.drop 1
  if kw == "enum" && ["class","struct"].contains (hd names) then names := names.drop 1
  names := names.filter (fun x => nameOk (val x) && val x != "final")
  let (k,idx) := kindInfo kw
  let mut parent := c
  if kw == "namespace" then
    for nm in names.dropLast do
      emit { parent.make nm k c.src with endLine := stop t }
      parent := parent.child (val nm) kw
  let nm ← match names.getLast? with
    | some x => pure x
    | none => anon idx (line t)
  let bases := (after a ":").filter (fun x => !accessKeys.contains (val x) && val x != "virtual")
  emit { parent.make nm k c.src with
    endLine := stop t
    inherits := if kw == "enum" then "" else render bases
    extra := if names.isEmpty then "anonymous" else "" }
  let ac := if kw == "namespace" then "" else if kw == "class" then "private" else "public"
  let inner := parent.child (val nm) kw ac
  let inner := { inner with hidden := c.hidden || (kw == "namespace" && names.isEmpty) }
  params inner tp true
  if kw == "enum" then
    let mut j := 0
    for vs in comma (sub t) do
      if let some v := vs.head? then
        if nameOk (val v) then
          emit { inner.make v "e" c.src with
            nth := some j
            qual := some (if c.sc == "" then "" else joinScope c.sc (val v) "::") }
          j := j+1
  let rest := if kw == "namespace" then [] else cut a kw ++ [r.headD default,nm]
  return some (inner,rest)

private def scan (fuel : Nat) (ctx : Ctx) (ts : Ts) : M Unit := do
  match fuel with
  | 0 => return
  | fuel+1 =>
    let mut c := ctx
    let mut acc : Ts := []
    let mut j := 0
    for t in ts do
      let v := val t
      if v == ";" then
        j ← statement c acc.reverse (line t) j
        acc := []
      else if v == ":" && accessKeys.contains (hd acc) then
        c := { c with access := hd acc }
        acc := []
      else if v == ":" && c.localFn && acc.length == 1 && nameOk (hd acc) then
        if hd acc != "default" then
          emit { c.make (acc.headD default) "L" true with qual := some "" }
        acc := []
      else if v == "{}" then
        let (tp,a) := templatePart (stripAttrs acc.reverse)
        if let some (inner,rest) ← containerTag c a tp t then
          if inner.kind != "enum" then scan fuel inner (sub t)
          acc := rest.reverse
        else if a.isEmpty || controls.contains (hd a) || (hd a == "extern" && a.length == 2) then
          scan fuel c (sub t)
          acc := []
        else if has a ":" && nameOk (last a) then
          acc := t :: acc
        else if let some inner ← functionTag c a tp true (stop t) then
          scan fuel inner (sub t)
          acc := []
        else
          acc := t :: acc
      else if par t && c.localFn && ["for","if","while","switch","catch"].contains (hd acc) then
        let init := cut (sub t) ";"
        if has init "=" || has init ":" || hd acc == "catch" || hd acc == "for" then
          let _ ← variables c init (stop t) 0
        acc := []
      else if v == "else" || v == "do" then acc := []
      else acc := t :: acc

def parse (s : Src) : List Tag :=
  let (ts,pp) := preprocess s
  let c : Ctx := { src := !header s, cpp := s.lang == "C++" }
  let hash := (s.opt "_anonhash" s.path).toUTF8.data.foldl (fun (x : UInt32) i => x * 33 + i.toUInt32) 5381
  let out := ((scan (ts.length+1) c (group ts c.cpp)).run { hash := hex hash.toNat 8 }).2
  List.merge pp out.tags.toList (fun a b => a.line <= b.line)

end Tags.Cpp

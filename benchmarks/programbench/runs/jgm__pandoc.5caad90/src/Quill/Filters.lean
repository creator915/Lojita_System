import Quill.Types
namespace Quill.Filters
open Quill.Types

-- A closed Lua subset. Tokens for quoted strings carry a leading double quote,
-- so they can never be mistaken for delimiters or keywords.
private def lex (s : String) : List String := Id.run do
  let mut cs := s.toList
  let mut out := #[]
  for _ in [:cs.length] do
    let c :: rest := cs | break
    cs := rest
    if c.isWhitespace then continue
    let pair := String.ofList (c :: rest.take 1)
    if pair == "--" then
      cs := rest.dropWhile (· != '\n')
    else if c == '"' || c == '\'' then
      let mut t := "\""
      for _ in [:rest.length] do
        let a :: more := cs | break
        cs := more
        if a == c then break
        if a == '\\' then
          let b :: tail := cs | break
          cs := tail
          t := t.push (match b with | 'n' => '\n' | 't' => '\t' | 'r' => '\r' | _ => b)
        else t := t.push a
      out := out.push t
    else if ["==","~=","<=",">=",".."].contains pair then
      out := out.push pair
      cs := rest.drop 1
    else if c.isAlphanum || c == '_' then
      let name := rest.takeWhile fun a => a.isAlphanum || a == '_'
      out := out.push (String.ofList (c :: name))
      cs := rest.drop name.length
    else out := out.push (String.singleton c)
  return out.toList

private def inlineTags := words "Str Emph Underline Strong Strikeout Superscript Subscript SmallCaps Quoted Cite Code Space SoftBreak LineBreak Math RawInline Link Image Note Span"
private def blockTags := words "Plain Para LineBlock CodeBlock RawBlock BlockQuote OrderedList BulletList DefinitionList Header HorizontalRule Table Figure Div Null"
private def isNil : J → Bool | .null => true | _ => false
private def truth : J → Bool | .null | .bool false => false | _ => true
private def seqOf : J → List J | .arr xs => xs | .null => [] | v => [v]
private def inlines (v : J) : J := .arr <| (seqOf v).flatMap fun
  | .str s => (words s |>.map str).intersperse (tag "Space")
  | j => [j]
private def blocks (v : J) : J := .arr <| (seqOf v).map fun j =>
  if blockTags.contains j.t then j else tag "Plain" (inlines j)
private def put (xs : Meta) (k : String) (v : J) : Meta :=
  if isNil v then xs.filter (·.1 != k)
  else if xs.any (·.1 == k) then xs.map fun p => if p.1 == k then (k,v) else p
  else xs ++ [(k,v)]
private def setAt (a : J) (i : Nat) (v : J) : J :=
  .arr (if i == a.list.length then a.list ++ [v] else a.list.set i v)
private def contentIndex (t : String) : Option Nat :=
  if t == "Header" then some 2
  else if ["Span","Link","Image","Div","Quoted","Cite","OrderedList"].contains t then some 1
  else none
private def asAttr (j : J) : J :=
  match j with
  | .arr _ => j
  | _ => attr (j.get "id").s (words (j.get "class").s)
      ((j.fields.filter fun p => !["id","class"].contains p.1).map fun p => (p.1,p.2.s))

-- Field lens: keep Lua's one-based arrays and named properties separate
-- from the positional JSON representation.
private def field (j : J) (k : String) : J :=
  let a := j.arg (if j.t == "Header" then 1 else 0)
  match j with
  | .arr _ => j.idx (k.toNat?.getD 1 - 1)
  | _ =>
    if j.t == "" then j.get k else
    match k with
    | "tag" | "t" => .str j.t
    | "attr" => a
    | "identifier" => a.idx 0
    | "classes" => a.idx 1
    | "attributes" => .obj (a.kvs.map fun p => (p.1,.str p.2))
    | "level" | "format" => j.arg 0
    | "text" => if j.t == "Str" then j.c else j.arg 1
    | "target" | "src" => (j.arg 2).idx 0
    | "title" => (j.arg 2).idx 1
    | "content" | "caption" => ((contentIndex j.t).map j.arg).getD j.c
    | _ => j.get k

private def update (j : J) (k : String) (v : J) : J :=
  let i := if j.t == "Header" then 1 else 0
  let a := j.arg i
  let set := fun n x => tag j.t (setAt j.c n x)
  match j with
  | .arr _ => setAt j (k.toNat?.getD 1 - 1) v
  | _ =>
    if j.t == "" then .obj (put j.fields k v) else
    match k with
    | "attr" => set i (asAttr v)
    | "identifier" => set i (a.withId v.s)
    | "classes" => set i (setAt a 1 v)
    | "attributes" => set i (attr a.ident a.classes (v.fields.map fun p => (p.1,p.2.s)))
    | "level" | "format" => set 0 v
    | "text" => if j.t == "Str" then str v.s else set 1 v
    | "target" | "src" => set 2 (setAt (j.arg 2) 0 v)
    | "title" => set 2 (setAt (j.arg 2) 1 v)
    | "content" | "caption" =>
      let x := if ["Div","BlockQuote","Note"].contains j.t then blocks v
        else if ["BulletList","OrderedList","DefinitionList"].contains j.t then v else inlines v
      match contentIndex j.t with | some n => set n x | none => tag j.t x
    | _ => .obj (put j.fields k v)

private def assign (j : J) (v : J) : List String → J
  | [] => v
  | k :: ks => update j k (assign (field j k) v ks)

private def construct (t : String) (args : J) : J :=
  let a := args.idx 0
  let b := args.idx 1
  let c := args.idx 2
  match t with
  | "Str" => str a.s
  | "RawInline" | "RawBlock" => node t [a,b]
  | "Math" => node t [tag a.s,b]
  | "Code" | "CodeBlock" => node t [asAttr b,a]
  | "Header" => node t [a,asAttr c,inlines b]
  | "Link" | "Image" => node t [asAttr (args.idx 3),inlines a,.arr [b,.str c.s]]
  | "Div" => node t [asAttr b,blocks a]
  | "Span" => node t [asAttr b,inlines a]
  | "Quoted" => node t [tag a.s,inlines b]
  | "Space" | "SoftBreak" | "LineBreak" | "HorizontalRule" | "Null" => tag t
  | "BlockQuote" | "Note" => tag t (blocks a)
  | "Attr" => attr a.s (b.list.map J.s) (c.fields.map fun p => (p.1,p.2.s))
  | "Pandoc" => .obj [("blocks",blocks a),("meta",b)]
  | "List" => .arr (seqOf a)
  | "Inlines" => inlines a
  | "Blocks" => blocks a
  | "Meta" => a
  | "MetaString" | "MetaBool" | "MetaList" | "MetaMap" => tag t a
  | "MetaInlines" => tag t (inlines a)
  | "MetaBlocks" => tag t (blocks a)
  | "BulletList" => node t (a.list.map blocks)
  | _ => if inlineTags.contains t || ["Plain","Para"].contains t then tag t (inlines a) else .null

private def callFn (fn : String) (args : List J) (path : List String) : J :=
  let a := (J.arr args).idx 0
  let b := (J.arr args).idx 1
  let c := (J.arr args).idx 2
  match fn with
  | "upper" | "string.upper" | "pandoc.text.upper" | "text.upper" => .str a.s.toUpper
  | "lower" | "string.lower" | "pandoc.text.lower" | "text.lower" => .str a.s.toLower
  | "pandoc.utils.stringify" | "stringify" | "tostring" => .str (stringify a)
  | "tonumber" => .num (a.s.toNat?.getD 0)
  | "math.min" => .num (min a.n b.n)
  | "math.max" => .num (max a.n b.n)
  | "gsub" | "string.gsub" =>
    if b.s.startsWith "^" then
      let p := drop 1 b.s
      .str (if a.s.startsWith p then c.s ++ drop p.length a.s else a.s)
    else .str (a.s.replace b.s c.s)
  | "match" | "string.match" | "find" | "string.find" =>
    let p := if b.s.startsWith "^" then drop 1 b.s else b.s
    if (if b.s.startsWith "^" then a.s.startsWith p else a.s.contains p) then .str p else .null
  | "sub" | "string.sub" => .str (drop (b.n - 1) (take (if isNil c then a.s.length else c.n) a.s))
  | "includes" => .bool (a.list.any (·.s == b.s))
  | "clone" => a
  | "table.concat" => .str (String.intercalate b.s (a.list.map J.s))
  | "insert" | "table.insert" | "extend" | "remove" | "table.remove" =>
    let xs := a.list
    let ys := if fn.endsWith "remove" then xs.eraseIdx ((if isNil b then xs.length else b.n) - 1)
      else if fn == "extend" then xs ++ b.list
      else if isNil c then xs ++ [b] else xs.take (b.n-1) ++ [c] ++ xs.drop (b.n-1)
    node "#write" [.arr (path.map J.str),.arr ys]
  | "error" => tag "#error" a
  | _ => if fn.startsWith "pandoc." then construct (drop 7 fn) (.arr args) else .null

private def prec : String → Nat
  | "or" => 1
  | "and" => 2
  | "==" | "~=" | "<=" | ">=" | "<" | ">" => 3
  | ".." => 4
  | "+" | "-" => 5
  | "*" | "/" => 6
  | _ => 0

private def combine (op : String) (a b : J) : J :=
  let eq := match a,b with
    | .null, .null => true
    | .bool x, .bool y => x == y
    | .str x, .str y => x == y
    | .num x, .num y => x == y
    | _,_ => false
  match op with
  | "==" => .bool eq
  | "~=" => .bool (!eq)
  | "<" => .bool (a.n < b.n)
  | ">" => .bool (a.n > b.n)
  | "<=" => .bool (a.n <= b.n)
  | ">=" => .bool (a.n >= b.n)
  | "and" => if truth a then b else a
  | "or" => if truth a then a else b
  | ".." => .str (a.s ++ b.s)
  | "+" => .num (a.n + b.n)
  | "-" => .num (a.n - b.n)
  | "*" => .num (a.n * b.n)
  | _ => .num (a.n / b.n)

private abbrev Tokens := List String
private def peek (ts : Tokens) := ts.headD ""
private def skip (ts : Tokens) (s : String) := if peek ts == s then ts.drop 1 else ts

-- Pratt evaluator. Return the lvalue path as well as the result so that
-- nested list mutations can be written back without mutable references.
private def expr (env : J) : Nat → Nat → Tokens → J × Tokens × Tokens
  | 0, _, ts => (.null,[],ts)
  | fuel+1, minPrec, ts => Id.run do
    let h :: tail := ts | return (.null,[],[])
    let go := expr env fuel
    let mut rest := tail
    let mut path := []
    let mut v := J.null
    if h == "{" then
      let mut xs := #[]
      let mut kv := []
      for _ in [:fuel] do
        if rest.isEmpty || peek rest == "}" then break
        let key := if peek (rest.drop 1) == "=" then peek rest else ""
        if key != "" then rest := rest.drop 2
        let (a,_,r) := go 1 rest
        if key == "" then xs := xs.push a else kv := (key,a) :: kv
        rest := r
        if ![",",";"].contains (peek r) then break
        rest := r.drop 1
      rest := skip rest "}"
      v := if kv.isEmpty then .arr xs.toList else .obj kv.reverse
    else if h == "(" then
      let (a,p,r) := go 1 rest
      v := a
      path := p
      rest := skip r ")"
    else if h == "not" || h == "#" then
      let (a,_,r) := go 7 rest
      v := if h == "not" then .bool (!truth a) else .num (a.list.length + a.s.length)
      rest := r
    else if h.startsWith "\"" then v := .str (drop 1 h)
    else if let some n := h.toNat? then v := .num n
    else if h == "true" || h == "false" then v := .bool (h == "true")
    else if h != "nil" then
      v := env.get h
      path := [h]
    for _ in [:fuel] do
      let op := peek rest
      let more := rest.drop 1
      if op == "." then
        let key := peek more
        v := field v key
        path := path ++ [key]
        rest := more.drop 1
      else if op == "[" then
        let (key,_,r) := go 1 more
        v := field v key.s
        path := path ++ [key.s]
        rest := skip r "]"
      else if op == ":" || op == "(" || op == "{" || op.startsWith "\"" then
        let method := op == ":"
        let fn := if method then peek more else String.intercalate "." path
        if method then rest := more.drop 1
        let mut args := if method then #[v] else #[]
        let mut dest := if method then path else []
        if peek rest == "(" then
          rest := rest.drop 1
          for _ in [:fuel] do
            if rest.isEmpty || peek rest == ")" then break
            let (x,p,r) := go 1 rest
            if args.isEmpty then dest := p
            args := args.push x
            rest := r
            if peek r != "," then break
            rest := r.drop 1
          rest := skip rest ")"
        else
          let (x,_,r) := go 7 rest
          args := args.push x
          rest := r
        v := callFn fn args.toList dest
        path := []
      else if prec op >= minPrec then
        let (rhs,_,r) := go (prec op + 1) more
        v := combine op v rhs
        path := []
        rest := r
      else break
    return (v,path,rest)

private abbrev Handler := String × Tokens
private abbrev Registry := List (String × Handler)

-- Named callbacks and anonymous callbacks in returned filter tables.
private def handlers (ts : Tokens) : Registry := Id.run do
  let mut rest := ts
  let mut prev := ""
  let mut prev2 := ""
  let mut result := []
  for _ in [:ts.length] do
    let h :: more := rest | break
    rest := more
    if h != "function" then
      prev2 := prev
      prev := h
      continue
    let name := if prev == "=" then prev2 else peek rest
    if peek rest != "(" then rest := rest.drop 1
    let param := peek (rest.drop 1)
    rest := (rest.dropWhile (· != ")")).drop 1
    let mut depth := 0
    let mut body := #[]
    for t in rest do
      if t == "end" then
        if depth == 0 then break
        depth := depth - 1
      else if ["if","function","do"].contains t then depth := depth + 1
      body := body.push t
    result := (name,param,body.toList) :: result
    rest := rest.drop (body.size + 1)
  return result

private def run (base : J) (fn : Handler) (arg : J) : Except String J := do
  let mut env := update base fn.1 arg
  let mut rest := fn.2
  let mut active := true
  let mut stack : List (Bool × Bool) := []
  for _ in [:rest.length] do
    let t :: tail := rest | break
    rest := tail
    if t == "if" || t == "elseif" then
      let (p,seen) := if t == "if" then (active,false) else stack.headD (false,false)
      if t == "elseif" then stack := stack.drop 1
      let (v,_,r) := expr env 96 1 tail
      active := p && !seen && truth v
      stack := (p,seen || active) :: stack
      rest := skip r "then"
    else if t == "else" then
      let (p,seen) := stack.headD (false,false)
      active := p && !seen
    else if t == "end" then
      active := (stack.headD (true,false)).1
      stack := stack.drop 1
    else if !active || t == ";" || t == "local" then continue
    else if t == "return" then
      let (v,_,_) := expr env 96 1 tail
      if v.t == "#error" then throw v.c.s
      return if isNil v then arg else v
    else
      let (v,path,r) := expr env 96 1 (t :: tail)
      rest := r
      if peek r == "=" then
        let (rhs,_,after) := expr env 96 1 (r.drop 1)
        if rhs.t == "#error" then throw rhs.c.s
        if !path.isEmpty then env := assign env rhs path
        rest := after
      else if v.t == "#write" then
        let dst := (v.arg 0).list.map J.s
        if !dst.isEmpty then env := assign env (v.arg 1) dst
      else if v.t == "#error" then throw v.c.s
  return arg

private def applyFn (env : J) (fs : Registry) (key : String) (v : J) : Except String J :=
  match fs.lookup key with
  | some f => run env f v
  | none => .ok v

-- Walk the JSON algebra, splicing lists only at actual element positions.
-- Separate phases keep new nodes out of their own callback pass.
private def walk (env : J) (fs : Registry) (phase : String) : Nat → J → Except String J
  | 0, j => .ok j
  | fuel+1, j => do
    let go := walk env fs phase fuel
    let inlinePass := phase == "Inline" || phase == "Inlines"
    let tags := if inlinePass then inlineTags else blockTags
    match j with
    | .arr xs =>
      let mut ys := #[]
      for x in xs do
        let v ← go x
        if tags.contains x.t then
          for y in seqOf v do
            match y with
            | .str s => ys := ys.push (if inlinePass then str s else tag "Plain" (inlines y))
            | _ => if y.t != "Null" then ys := ys.push y
        else ys := ys.push v
      let v := J.arr ys.toList
      if phase.endsWith "s" && !xs.isEmpty && xs.all (fun x => tags.contains x.t) then
        applyFn env fs phase v
      else return v
    | .obj fields =>
      let v := J.obj (← fields.mapM fun (k,x) => do return (k, ← go x))
      if !phase.endsWith "s" && tags.contains j.t then
        applyFn env fs (if (fs.lookup j.t).isSome then j.t else phase) v
      else return v
    | _ => return j

private def metaValue (v : J) : J :=
  if v.t.startsWith "Meta" then v else
  match v with
  | .bool _ => tag "MetaBool" v
  | .arr xs =>
    if xs.all (fun x => inlineTags.contains x.t) then tag "MetaInlines" v
    else if xs.all (fun x => blockTags.contains x.t) then tag "MetaBlocks" v
    else node "MetaList" (xs.map fun x => if x.t.startsWith "Meta" then x else tag "MetaString" x)
  | .obj _ => if inlineTags.contains v.t then node "MetaInlines" [v] else tag "MetaMap" v
  | _ => tag "MetaString" (.str v.s)

/-- Execute common pure Lua callbacks. No interpreter, library loading or
    host access is delegated outside this module. -/
def filterDoc (o : Opt) (script : String) (d : Doc) : Except String Doc := do
  let ts := lex script
  let fs := handlers ts
  let mut env := J.obj [("FORMAT", .str o.writer)]
  let mut init := ts
  for _ in [:ts.length] do
    init := skip (skip init ";") "local"
    if peek init == "error" then
      let (e,_,_) := expr env 96 1 init
      throw e.c.s
    if peek (init.drop 1) != "=" || peek (init.drop 2) == "function" then break
    let (v,_,r) := expr env 96 1 (init.drop 2)
    env := update env (peek init) v
    init := r
  if fs.isEmpty then return d
  let mut doc := J.obj [("meta",.obj d.metadata),("blocks",.arr d.blocks)]
  for phase in ["Inline","Inlines","Block","Blocks"] do
    let tags := if phase == "Inline" then inlineTags else if phase == "Block" then blockTags else []
    if fs.any (fun f => f.1 == phase || tags.contains f.1) then
      doc ← walk env fs phase 256 doc
  if (fs.lookup "Meta").isSome || (fs.lookup "Pandoc").isSome then
    let m := J.obj ((doc.get "meta").fields.map fun (k,v) => (k, v.c))
    let md ← applyFn env fs "Meta" m
    doc ← applyFn env fs "Pandoc" (update doc "meta" md)
    doc := update doc "meta" (.obj ((doc.get "meta").fields.map fun (k,v) =>
      let old := d.get k
      (k,if ["MetaList","MetaMap","MetaBlocks","MetaInlines"].contains old.t && v.t == "" &&
          (match v with | .arr _ | .obj _ => true | _ => false)
        then tag old.t v else metaValue v)))
  return { d with metadata := (doc.get "meta").fields, blocks := (doc.get "blocks").list }

end Quill.Filters

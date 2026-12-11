import Std.Data.HashSet.Basic
import Srgn.Types
import Srgn.LangLex
import Srgn.LangModel
namespace Srgn.GtRefine

open Srgn.Types Srgn.LangModel

-- All token intervals passed to the scanners are half-open. The grid uses
-- character offsets, not UTF-8 byte offsets.
private def tokenAtOrAfter (g : Grid) (pos : Nat) : Nat := Id.run do
  let mut lo := 0
  let mut hi := g.n
  for _ in [0:g.n] do
    if lo ≥ hi then break
    let mid := (lo + hi) / 2
    if (g.t mid).start < pos then lo := mid + 1 else hi := mid
  return lo

private def prevCode (g : Grid) (past : Nat) : Nat := Id.run do
  let mut j := min past g.n
  for _ in [0:j] do
    j := j-1
    if !g.note j then return j
  return g.n

private def addTag (ts : List String) (t : String) :=
  if ts.contains t then ts else ts ++ [t]

private abbrev Key := String × Nat × Nat

private def key (tag : String) (n : Node) : Key := (tag, n.start, n.stop)

-- Place desired scopes on matching structural nodes when possible. Add only
-- those not already represented; keep all original nodes, fields and labels.
private def placeTags (ns adds : Nodes) (tagsFor : String → List String)
    (clean : Node → List String) : Nodes := Id.run do
  let mut pending : Std.HashSet Key := {}
  for n in adds do
    for t in n.tags do pending := pending.insert (key t n)
  let mut out := #[]
  for n in ns do
    let mut ts := clean n
    for t in tagsFor n.typ do
      if pending.contains (key t n) then ts := addTag ts t
    for tag in ts do pending := pending.erase (key tag n)
    out := out.push {n with tags := ts}
  for n in adds do
    let ts := n.tags.filter fun t => pending.contains (key t n)
    if !ts.isEmpty then
      out := out.push {n with tags := ts}
      for t in ts do pending := pending.erase (key t n)
  return out

private def tsFunctionTag (t : String) :=
  ["function","sync-function","async-function"].contains t


-- The grid already pairs (), [] and {}. Angles additionally group commas
-- in type annotations and type argument lists. Do not match a relational
-- '<' across a new binding/assignment in an initializer.
private def tsAnglePast (g : Grid) (i hi : Nat) (annotation binder : Bool) : Nat := Id.run do
  let mut depth := 1
  let mut p := i+1
  for _ in [p:hi] do
    if p ≥ hi then break
    let v := g.v p
    if closing v || v == ";" || (v == "=" && !annotation && !binder) then break
    if v == "<" then depth := depth+1
    if v == ">" || (annotation && v == ">=") then
      depth := depth-1
      if depth == 0 then
        let next := g.nextCode (p+1)
        if annotation || next ≥ hi || ["(","[",".","?.",",",";"].contains (g.v next) ||
            (g.t next).flavor == "template" then return p+1
        break
    p := g.after p
  return i+1

private def tsOp (v : String) :=
  ["=",":","+","-","*","/","%","**","&&","||","??","?",".","?.","|","&","^",
   "<","<=",">=","==","!=","as","satisfies","in","instanceof"].contains v

private def tsDecl? (g : Grid) (n : Node) : Option Node := Id.run do
  let a := tokenAtOrAfter g n.start
  let f := if g.v a == "async" then g.nextCode (a+1) else a
  if g.v f != "function" || !g.word (g.nextCode (f+1)) then return none
  let modifier := prevCode g f
  let async := g.v modifier == "async" && g.sameLine modifier f
  let start := if async then modifier else f
  let p := prevCode g start
  let v := g.v p
  -- A named expression is still an expression across trivia, and declarations
  -- cannot be direct children of an argument list or an array literal.
  if ["(","["].contains (g.v (g.par start)) || tsOp v || v.endsWith "=" ||
      ["(",",","[","=>","!","~","new","delete","void","typeof","case","await"].contains v ||
      (["return","throw","yield"].contains v && g.sameLine p start) then return none
  let tags := ["function", if async then "async-function" else "sync-function"]
  return some {n with start := (g.t start).start, tags}

-- Read a declarator from its binding pattern. Comments at a comma or
-- semicolon lie OUTSIDE the span; internal trivia remains in the span.
private def tsVars (g : Grid) (kw : Nat) : Nodes := Id.run do
  let hi := g.mate (g.par kw)
  let mut a := g.nextCode (kw+1)
  let mut ns := #[]
  for _ in [a:hi] do
    if a ≥ hi || !(g.word a || ["{","["].contains (g.v a)) || g.v a == "enum" then break
    let binding := g.after a - 1
    let mut z := binding
    let mut eqAt := hi
    let mut annotation := false
    let mut wantsBody := false
    let mut p := g.nextCode (z+1)
    for _ in [p:hi] do
      if p ≥ hi || closing (g.v p) || [",",";"].contains (g.v p) then break
      let v := g.v p
      if !annotation && eqAt == hi && ![":","=","!"].contains v then break
      if !g.sameLine z p && !(tsOp (g.v z) || tsOp v ||
          ["=>","new","typeof","keyof","extends"].contains (g.v z) ||
          ["(","["].contains v || (v == "{" && wantsBody) || (g.t p).flavor == "template") then break
      if v == ":" && eqAt == hi then annotation := true
      if v == "=" && eqAt == hi then eqAt := p
      if ["function","class"].contains v then wantsBody := true
      if v == "{" then wantsBody := false
      z := if v == "<" then
        tsAnglePast g p hi (annotation && eqAt == hi) (p == g.nextCode (eqAt+1)) - 1
        else g.after p - 1
      if annotation && eqAt == hi && g.v z == ">=" then eqAt := z
      p := g.nextCode (z+1)
    let rhs := g.nextCode (eqAt+1)
    let fs := [("name",g.cover a binding)] ++ (if rhs ≤ z then [("value",g.cover rhs z)] else [])
    ns := ns.push (node (g.cover a z) "variable_declarator" ["var-decl"] (g.v a) fs)
    if g.v p != "," then break
    a := g.nextCode (p+1)
  return ns

private def refineTs (g : Grid) (ns : Nodes) : Nodes := Id.run do
  let mut adds := #[]
  let mut owners := false
  for n in ns do
    if ["lexical_declaration","variable_declaration"].contains n.typ then
      let kw := tokenAtOrAfter g n.start
      if ["var","let","const"].contains (g.v kw) then
        owners := true
        adds := adds ++ tsVars g kw
    else if n.typ == "function_declaration" then
      if let some decl := tsDecl? g n then adds := adds.push decl
  return placeTags ns adds (fun
      | "variable_declarator" => ["var-decl"]
      | "function_declaration" => ["function","sync-function","async-function"]
      | _ => [])
    fun n =>
      let ts := n.tags.filter fun t => t != "var-decl" && !tsFunctionTag t
      if !owners && n.typ == "variable_declarator" then addTag ts "var-decl" else ts

private def goName (g : Grid) (i : Nat) := g.word i && !isKey "go" (g.v i)

-- End tokens after which Go inserts a semicolon at a line break.
private def semiAfter (g : Grid) (i : Nat) :=
  goName g i || ["num","str","char"].contains (g.k i) ||
  [")","]","}","++","--","return","break","continue","fallthrough"].contains (g.v i)

private def control (v : String) := ["switch","select","if","for"].contains v

private def bodyBrace (g : Grid) (kw hi : Nat) : Nat :=
  let clauses := ["select","switch"].contains (g.v kw)
  g.seek (kw+1) hi fun b =>
    g.v b == "{" && g.mate b < hi &&
    (!clauses || (let head := g.v (g.nextCode (b+1))
                  ["case","default"].contains head || (head == "}" &&
                    !(g.v (g.nextCode (g.after b)) == "{" &&
                      g.sameLine (g.mate b) (g.nextCode (g.after b))))))

-- Last token before an explicit/inserted semicolon or the enclosing closer.
-- In statement mode, skip control headers with their INTERNAL semicolons.
private def goLast (g : Grid) (lo hi : Nat) (stmt : Bool := false) : Nat := Id.run do
  let mut j := lo
  let mut last := lo
  for _ in [lo:hi] do
    j := g.nextCode j
    if j ≥ hi || closing (g.v j) || g.v j == ";" then break
    if j > lo && !g.sameLine last j && semiAfter g last then break
    let endAtom := if stmt && control (g.v j) then bodyBrace g j hi else j
    last := min (hi-1) (g.after (if endAtom < hi then endAtom else j) - 1)
    j := last+1
  return last

-- Top-level comma pieces, trimmed to their first and last code tokens.
private def commaPieces (g : Grid) (lo hi : Nat) : Array (Nat × Nat) := Id.run do
  let mut acc := #[]
  let mut p := lo
  for _ in [lo:hi] do
    p := g.nextCode p
    if p ≥ hi then break
    let sep := g.findVal p hi [","]
    if p < sep then acc := acc.push (p, prevCode g sep)
    p := sep+1
  return acc

private def goParams (g : Grid) (b : Nat) : Nodes := Id.run do
  let e := g.mate b
  if g.v b != "[" || e ≥ g.n then return #[]
  let namedFunc := g.v (prevCode g (prevCode g b)) == "func"
  let couldBeLength := !namedFunc && g.v (g.nextCode (e+1)) != "=" &&
    g.findVal (b+1) e [","] == e
  let mut ns := #[]
  let mut first := none
  for (a,z) in commaPieces g (b+1) e do
    if !goName g a then return #[]
    let t := g.nextCode (a+1)
    -- A bare identifier before a comma can share the NEXT constraint,
    -- e.g. [T, U comparable]. A lone [N] is not a parameter declaration.
    if t > z then first := some (first.getD a)
    else
      if !(g.word t || ["~","*","(","[","<-"].contains (g.v t)) then return #[]
      -- In a type definition a single call/index expression is an array bound.
      if couldBeLength && ["(","["].contains (g.v t) && g.mate t == z then return #[]
      ns := ns.push (node (g.cover (first.getD a) z) "type_parameter_declaration"
        ["type-params"] (g.v (first.getD a)) [("type",g.cover t z)])
      first := none
  return if first.isSome then #[] else ns

-- Recover both levels of the declaration. The declaration consumes the
-- parentheses; an alias starts at its name, even in a one-spec declaration.
private def goTypes (g : Grid) (kw : Nat) : Nodes := Id.run do
  let a := g.nextCode (kw+1)
  let grouped := g.v a == "("
  if !grouped && !goName g a then return #[]
  let e := if grouped then g.mate a else goLast g a g.n
  if e ≥ g.n then return #[]
  let mut ns := #[node (g.cover kw e) "type_declaration" ["type-def"]]
  let hi := if grouped then e else e+1
  let mut p := if grouped then a+1 else a
  for _ in [p:hi] do
    p := g.nextCode p
    if p ≥ hi then break
    if g.v p == ";" then p := p+1
    else
      let z := goLast g p hi
      let h := g.nextCode (p+1)
      if h != p+1 && g.v h == "[" && g.mate h ≤ z then ns := ns ++ goParams g h
      let eqAt := if g.v h == "[" then g.nextCode (g.after h) else h
      let rhs := g.nextCode (eqAt+1)
      if goName g p && g.v eqAt == "=" && rhs ≤ z then
        ns := ns.push (node (g.cover p z) "type_alias" ["type-alias"] (g.v p)
          [("name",g.sp p),("type",g.cover rhs z)])
      p := z+1
  return ns

private def switchScopes (g : Grid) (kw b : Nat) : Nodes := Id.run do
  let e := g.mate b
  let endHead := prevCode g b
  if g.v endHead == ")" then
    let op := g.mate endHead
    if g.v (prevCode g op) == "." && g.v (g.nextCode (op+1)) == "type" then return #[]
  -- The optional simple statement, before the semicolon, is NOT the tag
  -- expression. Account for inserted semicolons as well as literal ones.
  let mut p := g.nextCode (kw+1)
  let mut valLo := p
  let mut prev := kw
  for _ in [kw:b+1] do
    if !g.sameLine prev p && semiAfter g prev then valLo := p
    if p ≥ b then break
    if g.v p == ";" then valLo := g.nextCode (p+1)
    prev := g.after p - 1
    p := g.nextCode (prev+1)
  let mut ns := #[]
  if valLo < b then ns := ns.push (node (g.cover valLo endHead) "expression" ["expression"])
  p := b+1
  for _ in [p:e] do
    let c := g.findVal p e ["case"]
    if c ≥ e then break
    let colon := g.findVal (c+1) e [":","case","default"]
    if g.v colon == ":" then
      for (a,z) in commaPieces g (c+1) colon do
        ns := ns.push (node (g.cover a z) "expression" ["expression"])
      p := colon+1
    else p := colon
  return ns

private def stmtStart (g : Grid) (i : Nat) : Bool :=
  let p := prevCode g i
  ["{",";",":"].contains (g.v p) || (!g.sameLine p i && semiAfter g p)

private def labelScope (g : Grid) (i colon hi : Nat) : Node :=
  let a := g.nextCode (colon+1)
  let z := if a ≥ hi || g.v a == ";" then colon else goLast g a hi true
  node (g.cover i z) "labeled_statement" ["labeled"] (g.v i) [("label",g.sp i)]

-- Function literals have no named declaration node. Recognize their body in
-- expression position, skipping the parameter list and any result type.
private def literalBody (g : Grid) (f : Nat) : Nat := Id.run do
  if !["=",":=","go","defer","return","(",",",":","{"].contains (g.v (prevCode g f)) then return g.n
  let op := g.nextCode (f+1)
  if g.v op != "(" || g.mate op ≥ g.n then return g.n
  let hi := g.mate (g.par f)
  let mut last := g.mate op
  for _ in [last:hi] do
    let j := g.nextCode (last+1)
    if j ≥ hi || closing (g.v j) || [",",";","="].contains (g.v j) ||
        (!g.sameLine last j && semiAfter g last) then break
    if g.v j == "{" && !["struct","interface"].contains (g.v last) then
      if g.mate j < hi then return j else break
    last := g.after j - 1
  return g.n

private def goScopes (g : Grid) (ns : Nodes) : Nodes := Id.run do
  let mut adds := #[]
  let mut blocks := Array.replicate g.n false
  for n in ns do
    if n.typ == "type_declaration" then
      let i := tokenAtOrAfter g n.start
      if g.v i == "type" then adds := adds ++ goTypes g i
    else if n.typ == "type_parameter_list" then
      adds := adds ++ goParams g (tokenAtOrAfter g n.start)
    else if n.typ == "block" then
      let i := tokenAtOrAfter g n.start
      if g.v i == "{" then blocks := blocks.setIfInBounds i true
    else if ["if_statement","for_statement","select_statement","expression_switch_statement",
             "type_switch_statement"].contains n.typ then
      let i := tokenAtOrAfter g n.start
      let b := bodyBrace g i (g.mate (g.par i))
      if b < g.n && g.v b == "{" && g.mate b < g.n then
        blocks := blocks.setIfInBounds b true
        if g.v i == "switch" then adds := adds ++ switchScopes g i b
  -- Only statement braces license labels. Braces in composite literals
  -- may contain the same identifier-colon sequence, but it is a key there.
  for i in [0:g.n] do
    if g.v i == "func" then
      let b := literalBody g i
      if b < g.n then blocks := blocks.setIfInBounds b true
    if blocks[g.par i]?.getD false then
      if g.v i == "{" && (stmtStart g i || g.v (prevCode g i) == "else") then
        blocks := blocks.setIfInBounds i true
      else if g.word i then
        let c := g.nextCode (i+1)
        if g.v c == ":" && stmtStart g i && goName g i then
          adds := adds.push (labelScope g i c (g.mate (g.par i)))
  return adds

private def interfaceHead (g : Grid) (i : Nat) :=
  let b := g.par i
  g.v b == "{" && g.v (prevCode g b) == "interface" && g.word i &&
  g.v (g.nextCode (i+1)) == "("

private def goTagsFor : String → List String
  | "type_declaration" => ["type-def"]
  | "type_alias" => ["type-alias"]
  | "type_parameter_declaration" => ["type-params"]
  | "expression" => ["expression"]
  | "labeled_statement" => ["labeled"]
  | _ => []

private def refineGo (g : Grid) (ns : Nodes) : Nodes := Id.run do
  let adds := goScopes g ns
  -- Track the end of each alias RHS at its member tokens. A nearby value
  -- assignment is not suppressed, even when it is on the same source line.
  let mut aliasEnd := Array.replicate g.n 0
  let mut labels : Std.HashSet Nat := {}
  for n in adds do
    if n.typ == "labeled_statement" then labels := labels.insert n.start
    if n.typ == "type_alias" then
      if let some (_,s) := n.fields.find? (fun f => f.1 == "type") then
        let eqAt := prevCode g (tokenAtOrAfter g s.start)
        for i in [eqAt+1:tokenAtOrAfter g s.stop] do
          aliasEnd := aliasEnd.setIfInBounds i (max (aliasEnd[i]?.getD 0) s.stop)
  let notExpr := fun (n : Node) =>
    let i := tokenAtOrAfter g n.start
    (n.stop > 0 && n.stop ≤ aliasEnd[i]?.getD 0) || (n.typ == "call_expression" && interfaceHead g i)
  return placeTags ns (adds.filter fun n => n.typ != "expression" || !notExpr n) goTagsFor fun n =>
    n.tags.filter fun t =>
      !(["type-def","type-alias","type-params"].contains t ||
        (t == "labeled" && labels.contains n.start) ||
        (t == "expression" && notExpr n))

def refine (l : String) (g : Grid) (ns : Nodes) : Nodes :=
  if l == "go" then refineGo g ns
  else if l == "typescript" then refineTs g ns
  else ns

theorem refine_other {l : String} (hg : l ≠ "go") (ht : l ≠ "typescript")
    (g : Grid) (ns : Nodes) : refine l g ns = ns := by
  simp [refine, hg, ht]

end Srgn.GtRefine

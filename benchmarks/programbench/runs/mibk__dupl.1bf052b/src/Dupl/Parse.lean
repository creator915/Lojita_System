import Dupl.Types
namespace Dupl.Parse

open Dupl.Types

-- Closing-token lookup is built once for the file; balanced nested groups can
-- then be skipped without rescanning long function bodies.
private def closer (v : String) : String :=
  if v == "(" then ")" else if v == "[" then "]" else "}"

private def mkPairs (ts : Toks) : Array Nat := Id.run do
  let mut a := Array.replicate ts.size ts.size
  let mut stack : List Nat := []
  for i in [0:ts.size] do
    let v := val ts i
    if openDelim v then stack := i :: stack
    else if closeDelim v then
      if let j :: rest := stack then
        a := a.setIfInBounds j i
        stack := rest
  return a

private structure Ctx where
  src : Source
  ts : Toks
  ops : ExprOps
  pairs : Array Nat

private def Ctx.v (c : Ctx) (i : Nat) : String := val c.ts i
private def Ctx.tag (c : Ctx) (i : Nat) : String := (tok c.ts i).tag
private def Ctx.ident (c : Ctx) (i : Nat) : Bool := c.tag i == "ident"
private def Ctx.pos (c : Ctx) (i : Nat) : Nat := (c.ts[i]?.map Token.lo).getD c.src.data.size
private def Ctx.stop (c : Ctx) (i : Nat) : Nat := c.pairs[i]?.getD c.ts.size
private def Ctx.n (c : Ctx) (k : String) (l h : Nat) (ns : List Node := []) : Node :=
  node c.ts k l h ns
private def Ctx.idNode (c : Ctx) (i : Nat) : Node := c.n "Ident" i (i+1)

private structure Diag where
  pos : Nat
  desc : String
  more : Nat := 0
  deriving Inhabited
private abbrev M := Except Diag

private def Ctx.found (c : Ctx) (i : Nat) : String :=
  if i >= c.ts.size then "'EOF'"
  else if c.tag i == "semi" then "newline"
  else if c.ident i || c.tag i == "literal" then c.v i
  else "'" ++ c.v i ++ "'"
-- Like Go's token-file positions, an LF at the very end does not create
-- a source line starting *at* EOF.
private def position (src : Source) (off : Nat) : Nat × Nat := Id.run do
  let p := min off src.data.size
  if p > 0 && p == src.data.size && src.data[p-1]! == 10 then
    return (lineOf src (p-1), colOf src (p-1) + 1)
  return (lineOf src p, colOf src p)

private def Ctx.line (c : Ctx) (p : Nat) : Nat := (position c.src p).1

-- Go's parser suppresses subsequent diagnostics on the same line and
-- limits its default list of diagnostics to eleven entries.
private def collectError (c : Ctx) (prior : Option (Diag × Nat)) (d : Diag) : Option (Diag × Nat) :=
  let ln := c.line d.pos
  match prior with
  | none => some (d, ln)
  | some (first, lastLine) =>
    let added := (if lastLine == ln then 0 else 1) + d.more
    some ({ first with more := min 10 (first.more + added) }, ln)

private def Ctx.failAt (c : Ctx) (i : Nat) (s : String) : M α :=
  .error ⟨c.pos i, s, 0⟩
private def Ctx.expected (c : Ctx) (i : Nat) (s : String) : M α :=
  c.failAt i ("expected " ++ s ++ ", found " ++ c.found i)
private def Ctx.want (c : Ctx) (i : Nat) (s : String) : M α :=
  c.expected i ("'" ++ s ++ "'")

private def Ctx.strAt (c : Ctx) (i : Nat) : Bool :=
  c.tag i == "literal" && ((c.v i).startsWith "\"" || (c.v i).startsWith "`")
private def Ctx.isType (c : Ctx) (i : Nat) : Bool :=
  c.ident i || ["(","[","*","struct","interface","func","map","chan","<-"].contains (c.v i)
private def isBinary (s : String) : Bool :=
  ["||","&&","==","!=","<","<=",">",">=","+","-","|","^","*","/","%","<<",">>","&","&^"].contains s
private def isUnary (s : String) : Bool := ["+","-","!","^","*","&","<-","~"].contains s
private def isAssign (s : String) : Bool :=
  [":=","=","+=","-=","|=","^=","*=","/=","%=","<<=",">>=","&=","&^="].contains s

-- Each index reported here is at the current nesting level, with balanced
-- parentheses, brackets and braces treated as indivisible units.
private def Ctx.findTop (c : Ctx) (l h : Nat) (p : Nat → Bool) : Nat := Id.run do
  let mut i := l
  for _ in [l:h] do
    if i >= h then break
    if p i then return i
    i := if openDelim (c.v i) then min h (c.stop i + 1) else i+1
  return h

private def Ctx.groupEnd (c : Ctx) (i h : Nat) : M Nat := do
  let j := min h (c.stop i)
  let close := closer (c.v i)
  if j < h && c.v j == close then return j+1
  c.want j close

private def Ctx.commaDiag (c : Ctx) (i : Nat) (what : String) : M α :=
  c.failAt i ("missing ',' " ++ (if c.tag i == "semi" then "before newline " else "") ++ "in " ++ what)

private def Ctx.csvGroup (c : Ctx) (i h : Nat) (what : String) : M Nat := do
  let j := min h (c.stop i)
  if i+1 < j then
    let k := c.findTop (i+1) j (fun t => c.v t == ";")
    if k < j then c.commaDiag k what
    if c.v (i+1) == "," then
      if what == "parameter list" then c.want (i+1) ")"
      else c.expected (i+1) "operand"
  c.groupEnd i h

private def paramGroup (c : Ctx) (ty : Nat → Nat → M Nat) (i h : Nat) : M Nat := do
  if c.v i != "(" || i >= h then c.want i "("
  let e := min h (c.stop i)
  let mut j := i+1
  let mut named := false
  let mut unnamed := false
  let mut pending := false
  for _ in [i:e] do
    if j >= e then break
    let mut k := j
    let idStart := c.ident j
    let afterId := j+1
    let next := c.v afterId
    -- A registered type can itself be followed by [args]. In "n [N]T"
    -- the extra element type makes it a named array parameter instead.
    let namedHere := idStart && afterId < e && ((c.isType afterId && next != "[") || next == "..." ||
      (next == "[" && c.stop afterId + 1 < e && c.isType (c.stop afterId + 1)))
    if namedHere then k := k+1
    let variadic := c.v k == "..."
    if variadic then k := k+1
    if !namedHere && !variadic && !c.isType k then c.want k ")"
    let stop ← ty k e
    if namedHere then
      named := true
      pending := false
    else if idStart && stop == j+1 then pending := true
    else
      unnamed := true
      pending := false
    j := stop
    if c.v j == ")" then break
    if c.v j != "," then c.commaDiag j "parameter list"
    j := j+1
  if named && (pending || unnamed) then c.failAt (i+1) "mixed named and unnamed parameters"
  c.groupEnd i h

private def typeParamsGroup (c : Ctx) (ty : Nat → Nat → M Nat) (i h : Nat) : M Nat := do
  let endIdx ← c.csvGroup i h "parameter list"
  let e := endIdx - 1
  if i+1 == e then c.failAt e "empty type parameter list"
  let mut j := i+1
  let mut pending : Option Nat := none
  for _ in [i:e] do
    if j >= e then break
    let k := c.findTop j e (fun t => c.v t == ",")
    if !c.ident j || c.v (j+1) == "|" || c.v (j+1) == "." ||
        (c.v (j+1) == "[" && c.stop (j+1) + 1 == k) then
      c.failAt (pending.getD j) "type parameters must be named"
    if j+1 == k then pending := some (pending.getD j)
    else
      let mut t := j+1
      for _ in [j:k] do
        if c.v t == "~" then t := t+1
        t ← ty t k
        if t >= k then break
        if c.v t != "|" then c.commaDiag t "parameter list"
        t := t+1
      pending := none
    j := k+1
  if let some t := pending then c.failAt t "type parameters must be named"
  return endIdx

-- These span readers find the exact boundary of a type. The supplied
-- ExprOps builds the tree; the span readers only decide which tokens it owns.
mutual
  private def typeEnd (c : Ctx) : Nat → Nat → Nat → M Nat
  | 0, i, _ => c.expected i "type"
  | fuel+1, i, h => do
    if i >= h then c.expected i "type"
    let s := c.v i
    if c.ident i then
      let mut j := i+1
      if j < h && c.v j == "." then
        if !c.ident (j+1) then c.want (j+1) "IDENT"
        j := j+2
      if j < h && c.v j == "[" then c.csvGroup j h "type argument list" else return j
    else if s == "*" then typeEnd c fuel (i+1) h
    else if s == "chan" then typeEnd c fuel (i + (if c.v (i+1) == "<-" then 2 else 1)) h
    else if s == "<-" then
      if c.v (i+1) != "chan" then c.want (i+1) "chan"
      typeEnd c fuel (i+2) h
    else if s == "[" then
      let j ← c.groupEnd i h
      typeEnd c fuel j h
    else if s == "map" then
      if c.v (i+1) != "[" then c.want (i+1) "["
      let j ← c.groupEnd (i+1) h
      let mid ← typeEnd c fuel (i+2) (j-1)
      if mid != j-1 then c.want mid "]"
      typeEnd c fuel j h
    else if s == "struct" || s == "interface" then
      if c.v (i+1) != "{" then c.want (i+1) "{"
      c.groupEnd (i+1) h
    else if s == "func" then
      let k ← sigEnd c fuel (i+1) h
      if c.v (i+1) == "[" then c.failAt (i+1) "function type must have no type parameters"
      return k
    else if s == "(" then c.groupEnd i h
    else c.expected i "type"

  private def sigEnd (c : Ctx) : Nat → Nat → Nat → M Nat
  | 0, i, _ => c.want i "("
  | fuel+1, i, h => do
    let j ← if i < h && c.v i == "[" then typeParamsGroup c (typeEnd c fuel) i h else pure i
    let k ← paramGroup c (typeEnd c fuel) j h
    if k < h && c.v k == "(" then paramGroup c (typeEnd c fuel) k h
    else if k < h && c.isType k then typeEnd c fuel k h
    else return k
end

private def Ctx.paramsEnd (c : Ctx) (i h : Nat) : M Nat :=
  paramGroup c (typeEnd c (h-i+2)) i h

private structure ExprSpan where
  last : Nat
  shape : String := ""
  deriving Inhabited

private abbrev ReadSub := Nat → Nat → M ExprSpan

private def argsEnd (c : Ctx) (sub : ReadSub) (i h : Nat) : M Nat := do
  let e := min h (c.stop i)
  let mut j := i+1
  for _ in [i:e] do
    if j >= e then break
    let arg ← sub j e
    j := arg.last
    let expanded := c.v j == "..."
    if expanded then j := j+1
    if c.v j == ")" then break
    if c.v j != "," then c.commaDiag j "argument list"
    j := j+1
    if expanded then
      if c.v j != ")" then c.want j ")"
      break
  c.groupEnd i h

private def indexEnd (c : Ctx) (sub : ReadSub) (i h : Nat) : M Nat := do
  let e := min h (c.stop i)
  let mut j := i+1
  if c.v j != ":" then j := (← sub j e).last
  if c.v j == ":" then
    let firstColon := j
    j := j+1
    let emptyMid := c.v j == ":" || c.v j == "]"
    if !emptyMid then j := (← sub j e).last
    if c.v j == ":" then
      if emptyMid then c.failAt firstColon "middle index required in 3-index slice"
      if c.v (j+1) == "]" then c.failAt j "final index required in 3-index slice"
      j := (← sub (j+1) e).last
  else
    for _ in [i:e] do
      if j >= e || c.v j != "," then break
      j := j+1
      if c.v j == "]" then break
      j ← typeEnd c (e-j+2) j e
  if j >= h || c.v j != "]" then c.want j "]"
  return j+1

-- Handle elided types of elements (and keys) in nested composite literals.
private def compEnd (c : Ctx) (sub : ReadSub) : Nat → Nat → Nat → M Nat
  | 0, i, _ => c.expected i "operand"
  | fuel+1, i, h => do
    let e := min h (c.stop i)
    let elemEnd := fun (j : Nat) =>
      if j < e && c.v j == "{" then compEnd c sub fuel j e
      else ExprSpan.last <$> sub j e
    let mut j := i+1
    for _ in [i:e] do
      if j >= e then break
      j ← elemEnd j
      if c.v j == ":" then j ← elemEnd (j+1)
      if c.v j == "}" then break
      if c.v j != "," then c.commaDiag j "composite literal"
      j := j+1
    c.groupEnd i h

-- A primary endpoint also records whether { can start its composite literal.
-- In a control header the Go grammar forbids an unparenthesized named-type
-- literal, but still allows literals of explicit slice/map/struct/array types.
private def primaryEnd (c : Ctx) (sub : ReadSub) (l h : Nat) (header : Bool) : M ExprSpan := do
  let mut i := l
  for _ in [l:h] do
    if i >= h || !isUnary (c.v i) then break
    i := i+1
  if i >= h then c.expected i "operand"
  let s := c.v i
  let mut j := i+1
  let mut composite := false
  let mut shape := ""
  if c.ident i then composite := !header
  else if c.tag i == "literal" then pure ()
  else if s == "(" then
    let inner ← sub (i+1) (min h (c.stop i))
    if inner.last >= h || c.v inner.last != ")" then c.want inner.last ")"
    j := inner.last+1
    shape := "paren"
  else if s == "func" then
    j ← sigEnd c (h-i+1) (i+1) h
    if c.v (i+1) == "[" then c.failAt (i+1) "function type must have no type parameters"
    if j < h && c.v j == "{" then j ← c.groupEnd j h
  else if ["struct","interface","chan","map","["].contains s then
    j ← typeEnd c (h-i+1) i h
    composite := s == "[" || s == "struct" || s == "map"
  else c.expected i "operand"
  for _ in [i:h] do
    if j >= h then break
    match c.v j with
    | "." =>
      if c.ident (j+1) then
        j := j+2
        shape := ""
        composite := !header
      else if c.v (j+1) == "(" then
        let special := c.v (j+2) == "type"
        let k ← if special then pure (j+3) else typeEnd c (h-j+2) (j+2) (min h (c.stop (j+1)))
        if k >= h || c.v k != ")" then c.want k ")"
        j := k+1
        shape := if special then "typeassert" else ""
        composite := false
      else c.expected (j+1) "selector or type assertion"
    | "[" =>
      j ← indexEnd c sub j h
      shape := ""
      composite := !header
    | "(" =>
      j ← argsEnd c sub j h
      shape := "call"
      composite := false
    | "{" =>
      if !composite then break
      j ← compEnd c sub (h-j+2) j h
      shape := ""
      composite := false
    | _ => break
  return ⟨j, if i == l then shape else ""⟩

private def exprEndFuel (c : Ctx) : Nat → Nat → Nat → Bool → M ExprSpan
  | 0, l, _, _ => c.expected l "operand"
  | fuel+1, l, h, header => do
    let sub : ReadSub := fun a z => exprEndFuel c fuel a z false
    let mut sp ← primaryEnd c sub l h header
    for _ in [l:h] do
      if sp.last >= h || !isBinary (c.v sp.last) then break
      let rhs ← primaryEnd c sub (sp.last+1) h header
      sp := ⟨rhs.last, ""⟩
    return sp

private def exprEnd (c : Ctx) (l h : Nat) (header : Bool := false) : M ExprSpan :=
  exprEndFuel c (h-l+2) l h header

private structure Item where
  first : Nat
  span : ExprSpan
  deriving Inhabited

private def exprSpans (c : Ctx) (l h : Nat) (header : Bool) : M (List Item × Nat) := do
  let s ← exprEnd c l h header
  let mut items := [Item.mk l s]
  let mut j := s.last
  for _ in [l:h] do
    if j >= h || c.v j != "," then break
    let t := j+1
    let sp ← exprEnd c t h header
    items := ⟨t, sp⟩ :: items
    j := sp.last
  return (items.reverse, j)

private def Ctx.ex (c : Ctx) (b : BlockFn) (l h : Nat) : Node := c.ops.expr c.ts b l h
private def itemsToExprs (c : Ctx) (b : BlockFn) (xs : List Item) : List Node :=
  xs.map fun x => c.ex b x.first x.span.last

-- 'freeSep' means this particular statement already consumed its terminator,
-- as for an explicit empty statement (including one nested after a label).
private structure Taken where
  tree : Node
  next : Nat
  freeSep : Bool := false
  deriving Inhabited

private def sepEnd (c : Ctx) (j h : Nat) : M Nat := do
  if j < h && c.v j == ";" then return j+1
  if j >= h || c.v j == "}" || c.v j == ")" then return j
  c.want j ";"

private def hasTypeParams (c : Ctx) (l h : Nat) : Bool := Id.run do
  if l >= h || c.v l != "[" || !c.ident (l+1) then return false
  let j := min h (c.stop l)
  if c.findTop (l+1) j (fun i => c.v i == ",") < j then return true
  let k := l+2
  if k >= j then return false
  if c.ident k || ["interface","struct","chan","func","map","~","<-"].contains (c.v k) then return true
  -- P []T, P [N]T: in contrast P[N] is one index expression.
  if c.v k == "[" && c.stop k + 1 < j then return true
  if c.v k == "*" || c.v k == "(" then
    for t in [k+1:j] do
      if ["interface","struct","chan","func","map","~"].contains (c.v t) ||
          (c.v t == "[" && c.v (t-1) == "(") then return true
  return false

private def parseSpec (c : Ctx) (b : BlockFn) (d : String) (l h : Nat) : M Taken := do
  if d == "import" then
    let named := c.ident l || c.v l == "."
    let j := l + (if named then 1 else 0)
    if !c.strAt j then
      if c.tag j == "literal" || c.ident j then c.failAt j "import path must be a string"
      else c.failAt j "missing import path"
    return ⟨c.n "ImportSpec" l (j+1), j+1, false⟩
  if !c.ident l then c.want l "IDENT"
  if d == "type" then
    let mut i := l+1
    if hasTypeParams c i h then i ← typeParamsGroup c (typeEnd c (h-i+2)) i h
    if c.v i == "=" then i := i+1
    let j ← typeEnd c (h-i+1) i h
    return ⟨c.n "TypeSpec" l j [c.idNode l, c.ex b i j], j, false⟩
  let mut names := [c.idNode l]
  let mut j := l+1
  for _ in [l:h] do
    if j >= h || c.v j != "," then break
    if !c.ident (j+1) then c.want (j+1) "IDENT"
    names := c.idNode (j+1) :: names
    j := j+2
  let mut kids := names.reverse
  if c.v j != "=" && (d == "var" || (j < h && c.isType j)) then
    let e ← typeEnd c (h-j+1) j h
    kids := kids ++ [c.ex b j e]
    j := e
  if j < h && c.v j == "=" then
    let (items, e) ← exprSpans c (j+1) h false
    kids := kids ++ itemsToExprs c b items
    j := e
  return ⟨c.n "ValueSpec" l j kids, j, false⟩

private def parseGenDecl (c : Ctx) (b : BlockFn) (l h : Nat) : M Taken := do
  let d := c.v l
  if c.v (l+1) != "(" then
    let sp ← parseSpec c b d (l+1) h
    return ⟨c.n "GenDecl" l sp.next [sp.tree], sp.next, false⟩
  let closing := min h (c.stop (l+1))
  let mut ns := []
  let mut errs : Option (Diag × Nat) := none
  let mut j := l+2
  for _ in [l:h] do
    if j >= closing then break
    let piece : M (Node × Nat) := do
      let sp ← parseSpec c b d j closing
      return (sp.tree, ← sepEnd c sp.next closing)
    match piece with
    | .ok (n, next) =>
      ns := n :: ns
      j := next
    | .error er =>
      errs := collectError c errs er
      j := c.findTop j closing (fun k => c.v k == ";") + 1
  if let some (first, _) := errs then throw first
  if c.v closing != ")" then c.want closing ")"
  return ⟨c.n "GenDecl" l (closing+1) ns.reverse, closing+1, false⟩

private structure Simple where
  tree : Node
  next : Nat
  isGuard : Bool := false
  guardOp : String := ""
  opIndex : Nat := 0

private def parseSimple (c : Ctx) (b : BlockFn) (l h : Nat)
    (header allowRange : Bool) : M Simple := do
  if allowRange && c.v l == "range" then
    let sp ← exprEnd c (l+1) h true
    return { tree := c.n "RangeStmt" l sp.last [c.ex b (l+1) sp.last], next := sp.last }
  let (is, j) ← exprSpans c l h header
  let lhs := itemsToExprs c b is
  let op := c.v j
  if j < h && isAssign op then
    if allowRange && (op == ":=" || op == "=") && c.v (j+1) == "range" then
      if is.length > 2 then c.failAt (is[2]!).first "expected at most 2 expressions"
      let sp ← exprEnd c (j+2) h true
      return { tree := c.n "RangeStmt" l sp.last (lhs ++ [c.ex b (j+2) sp.last]), next := sp.last }
    let (rs, e) ← exprSpans c (j+1) h header
    let guard := is.length == 1 && rs.length == 1 && rs.head!.span.shape == "typeassert" &&
      (op == ":=" || op == "=")
    return { tree := c.n "AssignStmt" l e (itemsToExprs c b rs ++ lhs), next := e,
             isGuard := guard, guardOp := op, opIndex := j }
  if is.length != 1 then c.failAt l "expected 1 expression"
  if j < h && op == "<-" then
    let sp ← exprEnd c (j+1) h header
    return { tree := c.n "SendStmt" l sp.last (lhs ++ [c.ex b (j+1) sp.last]), next := sp.last }
  if j < h && (op == "++" || op == "--") then
    return { tree := c.n "IncDecStmt" l (j+1) lhs, next := j+1 }
  return { tree := c.n "ExprStmt" l j lhs, next := j, isGuard := is.head!.span.shape == "typeassert" }

private def parseComm (c : Ctx) (b : BlockFn) (l h : Nat) : M Taken := do
  let (is, j) ← exprSpans c l h false
  let lhs := itemsToExprs c b is
  if c.v j == "=" || c.v j == ":=" then
    if is.length > 2 then c.failAt l "expected 1 or 2 expressions"
    let r ← exprEnd c (j+1) h
    return ⟨c.n "AssignStmt" l r.last (lhs ++ [c.ex b (j+1) r.last]), r.last, false⟩
  if is.length != 1 then c.failAt l "expected 1 expression"
  if c.v j == "<-" then
    let r ← exprEnd c (j+1) h
    return ⟨c.n "SendStmt" l r.last (lhs ++ [c.ex b (j+1) r.last]), r.last, false⟩
  return ⟨c.n "ExprStmt" l j lhs, j, false⟩

private def condition (c : Ctx) (s : Simple) (start : Nat) (desc : String) : M Node :=
  if s.tree.kind == "ExprStmt" then pure s.tree.kids.head!
  else
    let what := if s.tree.kind == "AssignStmt" then "assignment" else "simple statement"
    c.failAt start ("expected " ++ desc ++ ", found " ++ what ++ " (missing parentheses around composite literal?)")

private inductive BodyKind | normal | cases | comms deriving BEq, Inhabited
private structure Header where
  kind : String
  kids : List Node
  brace : Nat
  mode : BodyKind := .normal

private def switchTag (c : Ctx) (q : Simple) (l : Nat) (ns : List Node) : M Header := do
  if q.isGuard then
    if q.guardOp == "=" then c.want q.opIndex ":="
    return ⟨"TypeSwitchStmt", ns ++ [q.tree], q.next, .cases⟩
  let ex ← condition c q l "switch expression"
  return ⟨"SwitchStmt", ns ++ [ex], q.next, .cases⟩

private def controlHeader (c : Ctx) (b : BlockFn) (l h : Nat) : M Header := do
  let kw := c.v l
  let s := l+1
  if kw == "select" then return ⟨"SelectStmt", [], s, .comms⟩
  if c.v s == "{" then
    if kw == "if" then c.failAt s "missing condition in if statement"
    if kw == "for" then return ⟨"ForStmt", [], s, .normal⟩
    return ⟨"SwitchStmt", [], s, .cases⟩
  if kw == "if" && c.v s == "var" then c.failAt (s+1) "var declaration not allowed in if initializer"
  let q₁ ← if c.v s == ";" then pure none else some <$> parseSimple c b s h true (kw == "for")
  let j := q₁.elim s Simple.next
  if let some q := q₁ then
    if kw == "for" && q.tree.kind == "RangeStmt" then return ⟨"RangeStmt", q.tree.kids, j, .normal⟩
    if c.v j == "{" then
      if kw == "switch" then return ← switchTag c q s []
      let ex ← condition c q s (if kw == "for" then "boolean or range expression" else "boolean expression")
      return ⟨if kw == "for" then "ForStmt" else "IfStmt", [ex], j, .normal⟩
  if c.v j != ";" then c.want j ";"
  let init := (q₁.map Simple.tree).toList
  let k := j+1
  if kw == "switch" then
    if c.v k == "{" then return ⟨"SwitchStmt", init, k, .cases⟩
    let q ← parseSimple c b k h true false
    return ← switchTag c q k init
  if kw == "if" then
    if c.v k == "{" then
      if c.tag j == "semi" then c.failAt j "unexpected newline, expecting { after if clause"
      else c.failAt j "missing condition in if statement"
    let q ← parseSimple c b k h true false
    let ex ← condition c q k "boolean expression"
    return ⟨"IfStmt", init ++ [ex], q.next, .normal⟩
  let mut ns := init
  let mut i := k
  if c.v i != ";" then
    let q ← parseSimple c b i h true false
    let ex ← condition c q i "boolean or range expression"
    ns := ns ++ [ex]
    i := q.next
  if c.v i != ";" then c.want i ";"
  i := i+1
  if c.v i != "{" then
    let q ← parseSimple c b i h true false
    ns := ns ++ [q.tree]
    i := q.next
  return ⟨"ForStmt", ns, i, .normal⟩

private abbrev StmtFn := Nat → Nat → M Taken
private abbrev BodyFn := BodyKind → Nat → Nat → M Taken

private def stmtStep (c : Ctx) (b : BlockFn) (sub : StmtFn) (body : BodyFn)
    (l h : Nat) : M Taken := do
  if l >= h then c.expected l "statement"
  let s := c.v l
  if s == ";" then
    return ⟨c.n "EmptyStmt" l (l+1), l+1, true⟩
  if c.ident l && c.v (l+1) == ":" then
    let j := l+2
    let child ← if c.v j == "}" then
        pure (Taken.mk ⟨"EmptyStmt", c.pos j, c.pos j, []⟩ j true)
      else sub j h
    return ⟨⟨"LabeledStmt", c.pos l, child.tree.hi, [c.idNode l, child.tree]⟩, child.next, child.freeSep⟩
  if s == "{" then return ← body .normal l h
  if ["var","const","type"].contains s then
    let decl ← parseGenDecl c b l h
    return ⟨c.n "DeclStmt" l decl.next [decl.tree], decl.next, false⟩
  if ["if","for","switch","select"].contains s then
    let hd ← controlHeader c b l h
    let block ← body hd.mode hd.brace h
    let mut ns := hd.kids ++ [block.tree]
    let mut j := block.next
    if s == "if" && j < h && c.v j == "else" then
      let eb ← if c.v (j+1) == "if" then sub (j+1) h
        else if c.v (j+1) == "{" then body .normal (j+1) h
        else c.expected (j+1) "if statement or block"
      ns := ns ++ [eb.tree]
      j := eb.next
    return ⟨c.n hd.kind l j ns, j, false⟩
  if ["break","continue","goto","fallthrough"].contains s then
    if s != "fallthrough" && l+1 < h && c.ident (l+1) then
      return ⟨c.n "BranchStmt" l (l+2) [c.idNode (l+1)], l+2, false⟩
    return ⟨c.n "BranchStmt" l (l+1), l+1, false⟩
  if s == "return" then
    if c.v (l+1) == ";" || c.v (l+1) == "}" then
      return ⟨c.n "ReturnStmt" l (l+1), l+1, false⟩
    let (items, j) ← exprSpans c (l+1) h false
    return ⟨c.n "ReturnStmt" l j (itemsToExprs c b items), j, false⟩
  if s == "go" || s == "defer" then
    let sp ← exprEnd c (l+1) h
    if sp.shape == "paren" then c.failAt (l+1) ("expression in " ++ s ++ " must not be parenthesized")
    if sp.shape != "call" then
      throw (Diag.mk (tok c.ts (sp.last-1)).hi ("expression in " ++ s ++ " must be function call") 0)
    return ⟨c.n (if s == "go" then "GoStmt" else "DeferStmt") l sp.last [c.ex b (l+1) sp.last], sp.last, false⟩
  if !(c.isType l || c.tag l == "literal" || isUnary s) then c.expected l "statement"
  let q ← parseSimple c b l h false false
  if c.v q.next == ":" then c.failAt q.next "illegal label declaration"
  return ⟨q.tree, q.next, false⟩

private def recoverInBlock (c : Ctx) (d : Diag) : Diag := Id.run do
  if d.more != 0 then return d
  if !((d.desc.startsWith "expected ';', found " || d.desc.startsWith "expected statement, found " ||
      d.desc == "expected '{', found newline" || d.desc == "expected operand, found ')'")) then return d
  -- With no following statement-start synchronization token the parser can
  -- skip the closing brace too, yielding a second diagnostic at EOF.
  if c.line c.src.data.size <= c.line d.pos then return d
  for t in c.ts do
    if t.lo > d.pos && ["break","const","continue","defer","fallthrough","for","go","goto",
        "if","return","select","switch","type","var"].contains t.val then return d
  return { d with more := 1 }

private def stmtSeq (c : Ctx) (sub : StmtFn) (l h : Nat) : M (List Node × Nat) := do
  let mut ns := []
  let mut j := l
  for _ in [l:h] do
    if j >= h || ["case","default","}"].contains (c.v j) then break
    let raw : M (Node × Nat) := do
      let st ← sub j h
      return (st.tree, ← if st.freeSep then pure st.next else sepEnd c st.next h)
    match raw with
    | .ok (n, k) =>
      ns := n :: ns
      j := k
    | .error er => throw (recoverInBlock c er)
  return (ns.reverse, j)

private def blockStep (c : Ctx) (b : BlockFn) (sub : StmtFn) (mode : BodyKind)
    (l h : Nat) : M Taken := do
  if c.v l != "{" || l >= h then c.want l "{"
  let e := min h (c.stop l)
  let mut j := l+1
  let mut ns := []
  if mode == .normal then
    let (body, k) ← stmtSeq c sub j e
    ns := body
    j := k
  else
    for _ in [l:e] do
      let s := c.v j
      if j >= e || (s != "case" && s != "default") then break
      let start := j
      j := j+1
      let mut tests := []
      if s == "case" then
        if mode == .comms then
          let st ← parseComm c b j e
          tests := [st.tree]
          j := st.next
        else
          let (items, k) ← exprSpans c j e false
          tests := itemsToExprs c b items
          j := k
      if c.v j != ":" then c.want j ":"
      let colon := j
      let (body, k) ← stmtSeq c sub (colon+1) e
      let kind := if mode == .comms then "CommClause" else "CaseClause"
      let lastByte := (body.getLast?.map Node.hi).getD (tok c.ts colon).hi
      ns := Node.mk kind (c.pos start) lastByte (tests ++ body) :: ns
      j := k
    ns := ns.reverse
  if j >= h || c.v j != "}" then c.want j "}"
  return ⟨c.n "BlockStmt" l (j+1) ns, j+1, false⟩

private inductive Job where
  | stmt (l h : Nat)
  | block (mode : BodyKind) (l h : Nat)

-- ExprOps has a pure block callback. Preserve a diagnostic in an internal
-- error node until it exits that interface; it is never exposed as a parse.
private def errorNode (d : Diag) : Node :=
  ⟨"@parse-error", d.pos, d.pos, [⟨d.desc, d.more, d.more, []⟩]⟩

private def runJob (c : Ctx) : Nat → Job → M Taken
  | 0, .stmt i _ | 0, .block _ i _ => c.failAt i "exceeded nesting depth"
  | fuel+1, job =>
    let sub : StmtFn := fun l h => runJob c fuel (.stmt l h)
    let body : BodyFn := fun mode l h => runJob c fuel (.block mode l h)
    let b : BlockFn := fun l h =>
      match body .normal l h with
      | .ok st => st.tree
      | .error e => errorNode e
    match job with
    | .stmt l h => stmtStep c b sub body l h
    | .block mode l h => blockStep c b sub mode l h

private def topBody (c : Ctx) : BodyFn :=
  fun mode l h => runJob c (h-l+3) (.block mode l h)

private def parseFunc (c : Ctx) (b : BlockFn) (l h : Nat) : M Taken := do
  let mut j := l+1
  let mut kids := []
  if c.v j == "(" then
    let e ← c.paramsEnd j h
    kids := [c.ops.fields c.ts b j e]
    j := e
  if !c.ident j then c.want j "IDENT"
  kids := kids ++ [c.idNode j]
  let start := j+1
  let k ← sigEnd c (h-start+2) start h
  if c.v (l+1) == "(" && c.v start == "[" then c.failAt start "method must have no type parameters"
  let ty := c.ops.funcType c.ts b start k
  kids := kids ++ [{ ty with lo := c.pos l }]
  j := k
  if j < h && c.v j == "{" then
    let body ← topBody c .normal j h
    kids := kids ++ [body.tree]
    j := body.next
  else if c.v j == ";" && c.v (j+1) == "{" then
    c.failAt (j+1) "unexpected semicolon or newline before {"
  return ⟨c.n "FuncDecl" l j kids, j, false⟩

private def firstNestedError : Nat → List Node → Option Diag
  | 0, _ | _, [] => none
  | fuel+1, n::rest =>
    if n.kind == "@parse-error" then
      let msg := n.kids.head!
      some ⟨n.lo, msg.kind, msg.lo⟩
    else firstNestedError fuel (n.kids ++ rest)

private def packageClause (c : Ctx) : M Nat := do
  let hasKw := c.v 0 == "package"
  if !hasKw || !c.ident 1 then
    let start := if hasKw then 1 else 0
    let desc := "expected '" ++ (if hasKw then "IDENT" else "package") ++ "', found " ++ c.found start
    let l0 := (position c.src (c.pos start)).1
    let l1 := if !c.ident 1 then (position c.src (c.pos 1)).1 else l0
    let l2 := if [";",")","}"].contains (c.v 2) then l1 else (position c.src (c.pos 2)).1
    let extra := (if l1 > l0 then 1 else 0) + (if l2 > l1 then 1 else 0)
    throw (Diag.mk (c.pos start) desc extra)
  if c.v 2 == ";" then return 3
  if c.v 2 == ")" || c.v 2 == "}" then return 2
  c.want 2 ";"

private def signatureRecovery (c : Ctx) (d : Diag) : Diag := Id.run do
  if d.more != 0 || d.desc != "expected ')', found '{'" then return d
  -- Recover towards the parameter-list closer. Distinct token lines, not
  -- intervening blank lines, can contribute new errors.
  let mut prev := d.pos
  let mut extra := 0
  for i in [0:c.ts.size+1] do
    let p := c.pos i
    if p <= d.pos then continue
    if c.v i == ")" then break
    let pos := if p == c.src.data.size && p > 0 && c.src.data[p-1]! == 10 then p-1 else p
    let mut changed := false
    for k in [prev:pos] do
      if c.src.data[k]! == 10 then
        changed := true
        break
    prev := pos
    if changed then
      extra := extra+1
      if extra >= 10 then break
  return { d with more := extra }

private def fileTree (c : Ctx) : M Node := do
  let h := c.ts.size
  let mut j ← packageClause c
  let mut lastByte := (tok c.ts 1).hi
  let mut ns := []
  let mut allowsImport := true
  let mut errs : Option (Diag × Nat) := none
  let b : BlockFn := fun l e =>
    match topBody c .normal l e with
    | .ok st => st.tree
    | .error er => errorNode er
  for _ in [j:h] do
    if j >= h then break
    let s := c.v j
    let raw : M (Taken × Nat) := do
      let st ← if s == "func" then parseFunc c b j h
        else if ["import","type","var","const"].contains s then
          if s == "import" && !allowsImport then c.failAt j "imports must appear before other declarations"
          else parseGenDecl c b j h
        else c.expected j "declaration"
      if s != "import" then
        if let some bad := firstNestedError ((st.next-j+1)*16) [st.tree] then throw bad
      return (st, ← sepEnd c st.next h)
    match raw with
    | .ok (st, k) =>
      lastByte := st.tree.hi
      if s != "import" then
        ns := st.tree :: ns
        allowsImport := false
      j := k
    | .error d =>
      errs := collectError c errs (signatureRecovery c d)
      if (errs.map (fun x => x.1.more)).getD 0 >= 10 then break
      let unknown := d.desc.startsWith "expected declaration, found "
      j := c.findTop (j+1) h (fun k =>
        (c.v k == "func" && !unknown) || ["var","import","const","type"].contains (c.v k))
  if let some (d, _) := errs then throw d
  return ⟨"File", c.pos 0, lastByte, ns.reverse⟩

def parse (ops : ExprOps) (src : Source) (ts : Toks) : Except String Node :=
  match fileTree ⟨src, ts, ops, mkPairs ts⟩ with
  | .ok n => .ok n
  | .error d =>
    let (line, col) := position src d.pos
    let suffix := if d.more == 0 then "" else " (and " ++ toString d.more ++ " more errors)"
    .error (src.path ++ ":" ++ toString line ++ ":" ++ toString col ++ ": " ++ d.desc ++ suffix)

def parseIssue (ops : ExprOps) (src : Source) (ts : Toks) : Option (Nat × String × Nat) :=
  match fileTree ⟨src, ts, ops, mkPairs ts⟩ with
  | .ok _ => none
  | .error d => some (d.pos, d.desc, d.more)

end Dupl.Parse

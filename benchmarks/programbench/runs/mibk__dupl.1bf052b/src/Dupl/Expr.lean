import Dupl.Types
namespace Dupl.Expr

open Dupl.Types

-- In addition to byte spans on the tree, keep a token cursor. A type parser
-- stops at the end of the type: it must not eat a call, literal or func body.
private structure Parsed where
  tree : Node
  stop : Nat

private inductive FieldsKind where
  | params | members | methods
  deriving BEq

private inductive Form where
  | binary (minPrec : Nat)
  | prefixed
  | typeOnly
  | fieldList (flavor : FieldsKind)
  | signature

private abbrev Reader := Form → Nat → Nat → Parsed

private def mkP (ts : Toks) (k : String) (l h : Nat) (kids : List Node := []) : Parsed :=
  ⟨node ts k l h kids, h⟩

private def identAt (ts : Toks) (i : Nat) : Node := node ts "Ident" i (i+1)
private def isIdent (ts : Toks) (i : Nat) : Bool := (tok ts i).tag == "ident"

private def bad (ts : Toks) (i h : Nat) : Parsed :=
  if i < h then mkP ts "BadExpr" i (i+1)
  else
    let off := if i < ts.size then (tok ts i).lo else (tok ts (i-1)).hi
    ⟨⟨"BadExpr", off, off, []⟩, i⟩

private def sees (ts : Toks) (i h : Nat) (v : String) : Bool :=
  i < h && val ts i == v

private def eat (ts : Toks) (i h : Nat) (v : String) : Nat :=
  if sees ts i h v then i+1 else i

private def startsType (ts : Toks) (i h : Nat) : Bool :=
  i < h && (isIdent ts i || match val ts i with
    | "(" | "[" | "*" | "struct" | "interface" | "map" | "func" | "chan" | "<-" => true
    | _ => false)

private def prec : String → Nat
  | "||" => 1
  | "&&" => 2
  | "==" | "!=" | "<" | "<=" | ">" | ">=" => 3
  | "+" | "-" | "|" | "^" => 4
  | "*" | "/" | "%" | "<<" | ">>" | "&" | "&^" => 5
  | _ => 0

private def isUnary : String → Bool
  | "+" | "-" | "^" | "!" | "&" | "*" | "<-" | "~" => true
  | _ => false

private inductive ItemsKind where
  | args | elements | indices
  deriving BEq

-- Read comma items up to and including the closing token. The expression
-- parser leaves commas and colons at its cursor; inner delimiters have
-- already been consumed. A call's trailing ... is punctuation, not an arg.
private def commaItems (ts : Toks) (readP : Reader) (k : ItemsKind)
    (closing : String) (l h : Nat) : List Node × Nat := Id.run do
  let mut pos := l
  let mut items := []
  for _ in [l:h] do
    if pos >= h || val ts pos == closing then break
    let first := readP (.binary 1) pos h
    let item := if k == .elements && sees ts first.stop h ":" then
        let v := readP (.binary 1) (first.stop+1) h
        mkP ts "KeyValueExpr" pos v.stop [first.tree, v.tree]
      else first
    items := item.tree :: items
    pos := if k == .args then eat ts item.stop h "..." else item.stop
    if !sees ts pos h "," then break
    pos := pos+1
  return (items.reverse, eat ts pos h closing)

private def optBound (ts : Toks) (readP : Reader) (i h : Nat) : Option Node × Nat :=
  if i >= h || val ts i == ":" || val ts i == "]" || val ts i == "," then (none, i)
  else
    let x := readP (.binary 1) i h
    (some x.tree, x.stop)

-- The same suffix is used on operands and on generic type names.
private def bracket (ts : Toks) (readP : Reader) (l h : Nat) (base : Parsed) : Parsed :=
  let (a, p) := optBound ts readP (base.stop+1) h
  if sees ts p h ":" then
    let (b, q) := optBound ts readP (p+1) h
    let (c, r) := if sees ts q h ":" then optBound ts readP (q+1) h else (none, q)
    mkP ts "SliceExpr" l (eat ts r h "]") (base.tree :: (a.toList ++ b.toList ++ c.toList))
  else
    let (rest, q) := if sees ts p h "," then commaItems ts readP .indices "]" (p+1) h
                     else ([], eat ts p h "]")
    let args := a.toList ++ rest
    let k := match args with | _ :: _ :: _ => "IndexListExpr" | _ => "IndexExpr"
    mkP ts k l q (if k == "IndexListExpr" then [] else base.tree :: args)

private def composite (ts : Toks) (readP : Reader) (ty : Option Node) (l brace h : Nat) : Parsed :=
  let (elts, q) := commaItems ts readP .elements "}" (brace+1) h
  mkP ts "CompositeLit" l q (ty.toList ++ elts)

private def literalType : String → Bool
  | "Ident" | "SelectorExpr" | "IndexExpr" | "IndexListExpr"
  | "ArrayType" | "StructType" | "MapType" => true
  | _ => false

private def postfixes (ts : Toks) (readP : Reader) (l h : Nat) (first : Parsed) : Parsed := Id.run do
  let mut x := first
  for _ in [first.stop:h] do
    let p := x.stop
    if p >= h then break
    match val ts p with
    | "." =>
      if sees ts (p+1) h "(" then
        let (kids, q) := if sees ts (p+2) h "type" then ([x.tree], p+3)
          else
            let ty := readP .typeOnly (p+2) h
            ([x.tree, ty.tree], ty.stop)
        x := mkP ts "TypeAssertExpr" l (eat ts q h ")") kids
      else if p+1 < h && isIdent ts (p+1) then
        x := mkP ts "SelectorExpr" l (p+2) [x.tree, identAt ts (p+1)]
      else break
    | "[" => x := bracket ts readP l h x
    | "(" =>
      let (args, q) := commaItems ts readP .args ")" (p+1) h
      x := mkP ts "CallExpr" l q (x.tree :: args)
    | "{" =>
      if !literalType x.tree.kind then break
      x := composite ts readP (some x.tree) l p h
    | _ => break
  return x

private def operand (ts : Toks) (block : BlockFn) (readP : Reader) (l h : Nat) : Parsed :=
  let t := tok ts l
  if t.tag == "ident" then ⟨identAt ts l, l+1⟩
  else if t.tag == "literal" then mkP ts "BasicLit" l (l+1)
  else match t.val with
    | "(" =>
      let inner := readP (.binary 1) (l+1) h
      mkP ts "ParenExpr" l (eat ts inner.stop h ")") [inner.tree]
    | "{" => composite ts readP none l l h
    | "func" =>
      let sig := readP .signature l h
      if sees ts sig.stop h "{" then
        let q := min h (mate ts sig.stop h + 1)
        mkP ts "FuncLit" l q [sig.tree, block sig.stop q]
      else sig
    | "[" | "map" | "struct" | "interface" | "chan" | "..." => readP .typeOnly l h
    | _ => bad ts l h

-- In expression context <-chan T(c) is a receive from a conversion.
-- Only after parsing the operand can we tell that it is a bare channel
-- type. For <-chan <-chan T, moving the first arrow onto the outer chan
-- also moves the second arrow onto the inner chan (and so on).
private def receiveSpans (ts : Toks) (h : Nat) : Nat → Nat → Node → Node
  | 0, i, x => { x with lo := (tok ts i).lo }
  | n+1, i, x =>
    let ks := match x.kids with
      | [elt] =>
        if sees ts (i+2) h "<-" && sees ts (i+3) h "chan" && elt.kind == "ChanType" then
          [receiveSpans ts h n (i+2) elt]
        else x.kids
      | _ => x.kids
    { x with lo := (tok ts i).lo, kids := ks }

private def unary (ts : Toks) (block : BlockFn) (readP : Reader) (l h : Nat) : Parsed :=
  let op := val ts l
  if isUnary op then
    let x := readP .prefixed (l+1) h
    if op == "<-" && x.tree.kind == "ChanType" then
      ⟨receiveSpans ts x.stop (x.stop-l) l x.tree, x.stop⟩
    else mkP ts (if op == "*" then "StarExpr" else "UnaryExpr") l x.stop [x.tree]
  else postfixes ts readP l h (operand ts block readP l h)

private def binary (ts : Toks) (readP : Reader) (minPrec l h : Nat) : Parsed := Id.run do
  let first := readP .prefixed l h
  let mut x := first
  for _ in [first.stop:h] do
    if x.stop >= h then break
    let n := prec (val ts x.stop)
    if n == 0 || n < minPrec then break
    let y := readP (.binary (n+1)) (x.stop+1) h
    x := mkP ts "BinaryExpr" l y.stop [x.tree, y.tree]
  return x

private def typeName (ts : Toks) (readP : Reader) (l h : Nat) : Parsed :=
  let idn := identAt ts l
  let base := if sees ts (l+1) h "." && l+2 < h && isIdent ts (l+2) then
      mkP ts "SelectorExpr" l (l+3) [idn, identAt ts (l+2)]
    else ⟨idn, l+1⟩
  if sees ts base.stop h "[" then bracket ts readP l h base else base

private def goType (ts : Toks) (readP : Reader) (l h : Nat) : Parsed :=
  if isIdent ts l then typeName ts readP l h
  else match val ts l with
    | "*" =>
      let a := readP .typeOnly (l+1) h
      mkP ts "StarExpr" l a.stop [a.tree]
    | "(" =>
      let a := readP .typeOnly (l+1) h
      mkP ts "ParenExpr" l (eat ts a.stop h ")") [a.tree]
    | "..." =>
      if startsType ts (l+1) h then
        let a := readP .typeOnly (l+1) h
        mkP ts "Ellipsis" l a.stop [a.tree]
      else mkP ts "Ellipsis" l (l+1)
    | "[" =>
      let (lens, q) := if sees ts (l+1) h "]" then ([], l+1)
        else
          let n := readP (.binary 1) (l+1) h
          ([n.tree], n.stop)
      let elt := readP .typeOnly (eat ts q h "]") h
      mkP ts "ArrayType" l elt.stop (lens ++ [elt.tree])
    | "map" =>
      let key := readP .typeOnly (eat ts (l+1) h "[") h
      let elt := readP .typeOnly (eat ts key.stop h "]") h
      mkP ts "MapType" l elt.stop [key.tree, elt.tree]
    | "chan" =>
      let elt := readP .typeOnly (eat ts (l+1) h "<-") h
      mkP ts "ChanType" l elt.stop [elt.tree]
    | "<-" =>
      if sees ts (l+1) h "chan" then
        let elt := readP .typeOnly (l+2) h
        mkP ts "ChanType" l elt.stop [elt.tree]
      else bad ts l h
    | "struct" =>
      let fs := readP (.fieldList .members) (l+1) h
      mkP ts "StructType" l fs.stop [fs.tree]
    | "interface" =>
      let fs := readP (.fieldList .methods) (l+1) h
      mkP ts "InterfaceType" l fs.stop [fs.tree]
    | "func" => readP .signature l h
    | _ => bad ts l h

-- Find whole field declarations. Commas divide parameters, but stay inside
-- struct declarations (a, b int). Semicolons never divide nested members.
private def fieldChunks (ts : Toks) (fk : FieldsKind) (l h : Nat) :
    List (Nat × Nat) × Nat := Id.run do
  let mut depth := 0
  let mut start := l+1
  let mut rev := []
  for i in [l+1:h] do
    let t := tok ts i
    if closeDelim t.val then
      if depth == 0 then
        if start < i then rev := (start, i) :: rev
        return (rev.reverse, i+1)
      depth := depth-1
    else if openDelim t.val then depth := depth+1
    else if depth == 0 && (t.val == ";" || t.tag == "semi" || (fk == .params && t.val == ",")) then
      if start < i then rev := (start, i) :: rev
      start := i+1
  if start < h then rev := (start, h) :: rev
  return (rev.reverse, h)

-- Distinguish an unnamed instantiation T[A] from a name followed by an
-- array type x [A]E. The square-bracket contents can themselves be nested.
private def hasName (ts : Toks) (a b : Nat) : Bool :=
  if !isIdent ts a || a+1 >= b then false
  else if val ts (a+1) == "[" then mate ts (a+1) b + 1 < b
  else startsType ts (a+1) b || val ts (a+1) == "..." || val ts (a+1) == "~"

private def singleField (ts : Toks) (i : Nat) : Node :=
  node ts "Field" i (i+1) [identAt ts i]

private def paramFields (ts : Toks) (readP : Reader) (chunks : List (Nat × Nat)) :
    List Node := Id.run do
  let mut pending : List Nat := []
  let mut rev := []
  for (a, b) in chunks do
    if b == a+1 && isIdent ts a then
      pending := a :: pending
    else if hasName ts a b then
      let names := pending.reverse
      let ty := readP (.binary 1) (a+1) b
      let kids := names.map (identAt ts) ++ [identAt ts a, ty.tree]
      rev := node ts "Field" (names.head?.getD a) b kids :: rev
      pending := []
    else
      rev := pending.map (singleField ts) ++ rev
      pending := []
      let ty := readP (.binary 1) a b
      rev := node ts "Field" a b [ty.tree] :: rev
  return (pending.map (singleField ts) ++ rev).reverse

private def structField (ts : Toks) (readP : Reader) (a b : Nat) : Node := Id.run do
  let t := tok ts (b-1)
  let tagged := a+1 < b && t.tag == "literal" && (t.val.startsWith "\"" || t.val.startsWith "`")
  let z := if tagged then b-1 else b
  let mut p := a
  let mut names := []
  for _ in [a:z] do
    if isIdent ts p && sees ts (p+1) z "," then
      names := identAt ts p :: names
      p := p+2
    else break
  if hasName ts p z then
    names := identAt ts p :: names
    p := p+1
  let ty := readP (.binary 1) p z
  return node ts "Field" a b (names.reverse ++ [ty.tree])

private def interfaceField (ts : Toks) (readP : Reader) (a b : Nat) : Node :=
  if isIdent ts a && sees ts (a+1) b "(" then
    let methodTy := readP .signature (a+1) b
    node ts "Field" a b [identAt ts a, methodTy.tree]
  else
    let ty := readP (.binary 1) a b
    node ts "Field" a b [ty.tree]

private def fieldsP (ts : Toks) (readP : Reader) (fk : FieldsKind) (l h : Nat) : Parsed :=
  let (chunks, q) := fieldChunks ts fk l h
  let kids := match fk with
    | .params => paramFields ts readP chunks
    | .members => chunks.map (fun (a, b) => structField ts readP a b)
    | .methods => chunks.map (fun (a, b) => interfaceField ts readP a b)
  mkP ts "FieldList" l q kids

private def signature (ts : Toks) (readP : Reader) (l h : Nat) : Parsed := Id.run do
  let mut p := eat ts l h "func"
  let mut rev := []
  if sees ts p h "[" then
    let tp := readP (.fieldList .params) p h
    p := tp.stop
  if !sees ts p h "(" then return bad ts l h
  let params := readP (.fieldList .params) p h
  rev := params.tree :: rev
  p := params.stop
  if sees ts p h "(" then
    let results := readP (.fieldList .params) p h
    rev := results.tree :: rev
    p := results.stop
  else if startsType ts p h then
    let ty := readP .typeOnly p h
    let f := node ts "Field" p ty.stop [ty.tree]
    rev := node ts "FieldList" p ty.stop [f] :: rev
    p := ty.stop
  return mkP ts "FuncType" l p rev.reverse

-- Fuel bounds syntactic nesting, not the number of siblings. Operator chains,
-- primary-expression suffixes, arguments and fields iterate at their own level.
private def parse (ts : Toks) (block : BlockFn) (fuel : Nat) (form : Form)
    (l h : Nat) : Parsed :=
  match fuel with
  | 0 => bad ts l h
  | n+1 =>
    if l >= h then bad ts l h
    else
      let sub : Reader := fun f a b => parse ts block n f a b
      match form with
      | .binary m => binary ts sub m l h
      | .prefixed => unary ts block sub l h
      | .typeOnly => goType ts sub l h
      | .fieldList k => fieldsP ts sub k l h
      | .signature => signature ts sub l h

private def run (f : Form) (ts : Toks) (block : BlockFn) (l h : Nat) : Node :=
  let z := min h ts.size
  (parse ts block (6 * (z-l) + 8) f (min l z) z).tree

def ops : ExprOps where
  expr := run (.binary 1)
  fields := fun ts block l h =>
    run (.fieldList (if val ts l == "{" then .members else .params)) ts block l h
  funcType := run .signature

end Dupl.Expr

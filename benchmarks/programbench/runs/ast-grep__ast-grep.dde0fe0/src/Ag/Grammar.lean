import Std
import Ag.Syntax
import Ag.Markup
namespace Ag.Grammar
open Ag.Syntax

abbrev Build := String → List N → N

def maybeNode (r : Build) (mode : String) (xs : List N) : List N :=
  if xs.isEmpty then [] else [r mode xs]

def edgeParts (n : N) : List N × List N × List N :=
  match n.cs with
  | [] => ([],[],[])
  | h::t =>
    let cl := if h.v == "<" then ">" else closeOf h.v
    if (t.getLastD default).v == cl then ([h],t.dropLast,[t.getLastD default])
    else ([h],t,[])

def inner (n : N) : List N := (edgeParts n).2.1

def wrap (k : String) (g : N) (inside : List N) : N :=
  let (op,_,cl) := edgeParts g
  node k (op ++ inside ++ cl)

def upto (p : N → Bool) (xs : List N) : List N × List N :=
  xs.span (fun x => !p x)

def pieces (p : N → Bool) (f : List N → List N) (xs : List N) : List N :=
  let (out,cur) := xs.foldl (fun (acc : List N × List N) n =>
    if p n then (n :: ((f acc.2.reverse).reverse ++ acc.1), []) else
      (acc.1, n::acc.2)) ([],[])
  out.reverse ++ f cur.reverse

def sep (r : Build) (mode : String) (xs : List N) (s := ",") : List N :=
  pieces (·.v == s) (maybeNode r mode) xs

def argsKind (l : String) :=
  if isJs l || l == "rs" || l == "lua" then "arguments" else if l == "rb" then "argument_list" else "argument_list"

def paramsKind (l : String) :=
  if isJs l || l == "java" then "formal_parameters"
  else if l == "rb" then "method_parameters"
  else if ["go","c","cpp","cs"].contains l then "parameter_list" else "parameters"

def blockKind (l : String) :=
  if isJs l || l == "php" then "statement_block"
  else if ["c","cpp"].contains l then "compound_statement" else "block"

def callKind (l : String) :=
  if ["py","rb"].contains l then "call" else if l == "java" then "method_invocation"
  else if l == "cs" then "invocation_expression" else if l == "lua" then "function_call" else "call_expression"

def styLeaf (l : String) (n : N) : N :=
  if n.k != "identifier" then n
  else if l == "rb" then
    if ["true","false","nil","self"].contains n.v then n.asKind n.v
    else if (n.v.toList.headD ' ').isUpper then n.asKind "constant"
    else if n.v.startsWith "$" then n.asKind "global_variable" else n
  else if l == "py" then
    if ["False","True","None"].contains n.v then n.asKind n.v.toLower else n
  else if ["true","false"].contains n.v then
    if l == "rs" then n.asKind "boolean_literal"
    else n.asKind n.v
  else if ["this","super","null","undefined","self","nil"].contains n.v && l != "json" then
    n.asKind (if l == "java" && n.v == "null" then "null_literal" else n.v)
  else if l == "json" && n.v == "null" then n.asKind "null" else n

def propName (l : String) (n : N) : N := if n.k != "identifier" then n
  else if isJs l then n.asKind "property_identifier"
  else if ["rs","c","cpp","go"].contains l then n.asKind "field_identifier" else n

def primitive (l : String) (s : String) :=
  if isTypedJs l then ["number","string","boolean","any","never","unknown","void","symbol","object","bigint","undefined"].contains s
  else if l == "rs" then ["i8","i16","i32","i64","i128","isize","u8","u16","u32","u64","u128","usize","f32","f64","bool","char","str"].contains s
  else ["int","long","short","char","float","double","boolean","byte","void","bool","unsigned","signed","wchar_t"].contains s

def typeAtom (l : String) (n : N) : N :=
  if n.k != "identifier" then n
  else if primitive l n.v then
    if l == "java" then
       if n.v == "void" then n.asKind "void_type" else if n.v == "boolean" then n.asKind "boolean_type"
       else node (if ["float","double"].contains n.v then "floating_point_type" else "integral_type") [n.anon]
    else if isTypedJs l then node "predefined_type" [n.anon]
    else n.asKind "primitive_type"
  else n.asKind "type_identifier"

def parseType (r : Build) (l : String) (xs : List N) : N :=
  let h := xs.headD default
  let (a,b) := upto (fun n => ["|","&"].contains n.v) xs
  if l == "py" then node "type" (maybeNode r "expr" xs)
  else if xs.length == 1 then
    if h.group "{" then wrap "object_type" h (pieces (fun n => [";",","].contains n.v) (maybeNode r "typeProp") (inner h))
    else typeAtom l h
  else if !b.isEmpty then node (if b.head!.v == "|" then "union_type" else "intersection_type")
          (maybeNode r "type" a ++ [b.head!] ++ maybeNode r "type" b.tail!)
  else if (xs.getLastD default).group "[" then node "array_type"
          (maybeNode r "type" xs.dropLast ++ (xs.getLastD default).cs)
  else if xs[1]?.any (·.v == "<") && (xs.getLastD default).v == ">" then
    let g := node "@<" (xs.drop 1)
    node "generic_type" [typeAtom l h,wrap "type_arguments" g (sep r "type" (inner g))]
  else if xs[1]?.any (·.group "<") then
    let g := xs[1]!
    node "generic_type" [typeAtom l h,wrap "type_arguments" g (sep r "type" (inner g))]
  else node "type_expression" (xs.map (typeAtom l))

def typeAnn (r : Build) (xs : List N) : List N :=
  match xs with
  | [] => []
  | h::t => [node "type_annotation" ([h] ++ maybeNode r "type" t)]

def parseProp (r : Build) (l mode : String) (xs : List N) : N :=
  let (key,tail) := upto (·.v == ":") xs
  let keyNode := if key.length == 1 then
      propName l (r "expr" key) else r "expr" key
  match tail with
  | c::val =>
    if mode == "typeProp" then node "property_signature" ([keyNode] ++ typeAnn r tail)
    else node (if mode == "patProp" then "pair_pattern" else "pair")
      ([keyNode,c] ++ maybeNode r (if mode == "patProp" then "binding" else "expr") val)
  | [] =>
    if xs.length == 1 && (xs.headD default).k == "identifier" && isJs l then
      (xs.headD default).asKind (if mode == "patProp" then "shorthand_property_identifier_pattern" else "shorthand_property_identifier")
    else if xs.any (·.group "(") && (xs.getLastD default).group "{" then r "method" xs
    else r "expr" xs

def parseParam (r : Build) (l : String) (xs : List N) : N :=
  let (lhs,rhs) := upto (·.v == "=") xs
  let (ids,ty) := upto (·.v == ":") lhs
  let h := ids.headD default
  let (ids,opt) := if (ids.getLastD default).v == "?" then (ids.dropLast,ids.getLast?.toList) else (ids,[])
  let initV := rhs.take 1 ++ maybeNode r "expr" (rhs.drop 1)
  if l == "py" then
    if ty.isEmpty && rhs.isEmpty then
      if ["*","**"].contains h.v && ids.length > 1 then
        node (if h.v == "*" then "list_splat_pattern" else "dictionary_splat_pattern")
          ([h] ++ maybeNode r "expr" (ids.drop 1))
      else r "expr" ids
    else node (if ty.isEmpty then "default_parameter" else if rhs.isEmpty then "typed_parameter" else "typed_default_parameter")
           (maybeNode r "param" ids ++ ty.take 1 ++ maybeNode r "type" (ty.drop 1) ++ initV)
  else if isTypedJs l then node (if opt.isEmpty then "required_parameter" else "optional_parameter")
         (maybeNode r "binding" ids ++ opt ++ typeAnn r ty ++ initV)
  else if l == "rs" && !ty.isEmpty then node "parameter" (maybeNode r "binding" ids ++ ty.take 1 ++ maybeNode r "type" (ty.drop 1))
  else if l == "go" && ids.length > 1 then node "parameter_declaration" ([h] ++ maybeNode r "type" (ids.drop 1))
  else if ["c","cpp"].contains l && ids.length == 1 then
    node "parameter_declaration" [typeAtom l h]
  else if ["c","cpp"].contains l && ids.length > 1 && ["*","&"].contains (ids[1]!).v then
    node "parameter_declaration" [typeAtom l h,r "binding" (ids.drop 1)]
  else if ["java","c","cpp"].contains l && ids.length > 1 then node
    (if l == "java" then "formal_parameter" else "parameter_declaration")
    (maybeNode r "type" ids.dropLast ++ ids.getLast?.toList)
  else if rhs.isEmpty then r "binding" xs
  else node (if l == "rb" then "optional_parameter" else "assignment_pattern") (maybeNode r "binding" lhs ++ initV)

def params (r : Build) (l : String) (g : N) : N :=
  wrap (paramsKind l) g (sep r "param" (inner g))

def binding (r : Build) (l : String) (xs : List N) : N :=
  let h := xs.headD default
  if xs.length == 1 && h.group "{" && isJs l then
    wrap "object_pattern" h (sep r "patProp" (inner h))
  else if l == "py" && xs.length == 1 && (h.group "[" || h.group "(") then
    wrap (if h.group "[" then "list_pattern" else "tuple_pattern") h (sep r "binding" (inner h))
  else if l == "py" && xs.any (·.v == ",") then node "pattern_list" (sep r "binding" xs)
  else if xs.length == 1 && h.group "[" && isJs l then
    wrap "array_pattern" h (sep r "binding" (inner h))
  else if xs.length >= 2 && ["c","cpp"].contains l && ["*","&"].contains h.v then
    node (if h.v == "*" then "pointer_declarator" else "reference_declarator")
      ([h] ++ maybeNode r "binding" (xs.drop 1))
  else if h.v == "..." then node "rest_pattern" ([h] ++ maybeNode r "binding" (xs.drop 1))
  else r "expr" xs

def vars (r : Build) (l : String) (xs : List N) : N :=
  let (lhs,rhs) := upto (·.v == "=") xs
  let (idp,ty) := upto (·.v == ":") lhs
  let vals := rhs.take 1 ++ maybeNode r "expr" (rhs.drop 1)
  if ["c","cpp"].contains l && rhs.isEmpty then r "binding" idp else
  node (if l == "go" then "var_spec" else if ["c","cpp"].contains l && !rhs.isEmpty then "init_declarator" else "variable_declarator")
    (maybeNode r "binding" idp ++ typeAnn r ty ++ vals)

def isAssign (s : String) := ["=","+=","-=","*=","/=","%=","&&=","||=","??=","**=","&=","|=","^=",">>=","<<=",">>>=",":="].contains s

def pyCmp (s : String) := [">","<",">=","<=","==","!=","is","is not","in","not in","<>"].contains s

def pyOperators : List N → List N
  | a::b::t => if a.v == "not" && b.v == "in" || a.v == "is" && b.v == "not" then
      let op := a.v ++ " " ++ b.v
      .mk { k := op, v := op, named := false, a := a.a, b := b.b } [a.anon,b.anon] :: pyOperators t
    else a :: pyOperators (b::t)
  | xs => xs

def precedence (l s : String) : Nat :=
  if isAssign s then 1
  else if s == "=>" || s == "->" && ["java","kt"].contains l then 2
  else if s == "?" || l == "py" && s == "if" then 3
  else if ["||","??","or"].contains s then 4
  else if ["&&","and"].contains s then 5
  else if l == "py" && pyCmp s then 6
  else if l == "py" && s == "|" then 7
  else if l == "py" && s == "^" then 8
  else if l == "py" && s == "&" then 9
  else if s == "|" then 6 else if s == "^" then 7 else if s == "&" then 8
  else if ["===","==","!=","!==","<>","=~","!~"].contains s then 9
  else if ["<",">","<=",">=","instanceof","in","is","as","of","satisfies"].contains s then 10
  else if ["<<",">>",">>>","..","..="].contains s then 11
  else if ["+","-"].contains s then 12
  else if ["*","/","%","//","@"].contains s then 13
  else if s == "**" then 14 else 0

def isEnd (n : N) := (n.named || ["++","--",")","]","}"].contains n.v) &&
  !["await","yield","return","new","typeof","void","delete","not","and","or","in","is","instanceof","throw"].contains n.v

def opIndex (l : String) (xs : List N) : Option Nat := Id.run do
  let mut idx := 0
  let mut pv := false
  let mut best := 100
  let mut hit := none
  for n in xs do
    let p := precedence l n.v
    if pv && p > 0 && (p < best || p == best && p >= 4 && n.v != "**") then
      best := p
      hit := some idx
    pv := isEnd n
    idx := idx + 1
  return hit

def binary (r : Build) (l : String) (xs : List N) (i : Nat) : N :=
  let left := xs.take i
  let op := xs[i]!
  let right := xs.drop (i+1)
  let s := op.v
  if s == "=>" || s == "->" && l == "java" then
    let (mods,a) := if (left.headD default).v == "async" then (left.take 1,left.drop 1) else ([],left)
    let lh := if (a.headD default).group "(" then [params r l a.head!] ++ typeAnn r (a.drop 1)
              else maybeNode r "binding" a
    let rh := if right.length == 1 && right.head!.group "{" then [r "block" right] else maybeNode r "expr" right
    node (if s == "=>" then "arrow_function" else "lambda_expression") (mods.map N.anon ++ lh ++ [op] ++ rh)
  else if s == "?" || (s == "if" && l == "py") then
    let (a,b) := upto (·.v == (if s == "if" then "else" else ":")) right
    node (if l == "py" || ["java","c","cpp"].contains l then "conditional_expression" else "ternary_expression")
      (maybeNode r "expr" left ++ [op.anon] ++ maybeNode r "expr" a ++ (b.take 1).map N.anon ++ maybeNode r "expr" (b.drop 1))
  else
    let assign := isAssign s
    let cmp := l == "py" && pyCmp s
    let k := if assign then
        if l == "py" then (if s == "=" then "assignment" else if s == ":=" then "named_expression" else "augmented_assignment")
        else if l == "rb" then (if s == "=" then "assignment" else "operator_assignment")
        else if isJs l && s != "=" then "augmented_assignment_expression"
        else if l == "rs" && s != "=" then "compound_assignment_expr" else "assignment_expression"
      else if isTypedJs l && ["as","satisfies"].contains s then s ++ "_expression"
      else if l == "py" then (if cmp then "comparison_operator" else if ["and","or"].contains s then "boolean_operator" else "binary_operator")
      else if l == "rb" then "binary" else "binary_expression"
    let (ids,ann) := if l == "py" && assign then upto (·.v == ":") left else (left,[])
    let lhs := maybeNode r (if assign then "binding" else "expr") ids ++ ann.take 1 ++ maybeNode r "type" (ann.drop 1)
    let lhs := if cmp then lhs.flatMap (fun n => if n.k == k then n.cs else [n]) else lhs
    node k (lhs ++ [op.anon] ++
      maybeNode r (if isTypedJs l && ["as","satisfies"].contains s then "type" else "expr") right)

def attrKind (l : String) := if isJs l then "member_expression" else if l == "rb" then "call" else if l == "py" then "attribute"
  else if l == "go" then "selector_expression" else if l == "java" then "field_access"
  else if l == "cs" then "member_access_expression" else "field_expression"

def optDot (n : N) := if n.v == "?." then n.asKind "optional_chain" else n

def call (r : Build) (l : String) (left : List N) (g : N) : N :=
  let arg := wrap (argsKind l) g (sep r "arg" (inner g))
  let z := left.getLastD default
  let (before,middle) := if z.v == "?." then (left.dropLast,[optDot z])
    else if z.group "<" then (left.dropLast,[wrap "type_arguments" z (sep r "type" (inner z))])
    else (left,[])
  let callee := r "expr" before
  if l == "rs" && z.v == "!" then node "macro_invocation"
    (maybeNode r "expr" left.dropLast ++ [z,wrap "token_tree" g ((inner g).map (fun n => r "token" [n]))])
  else if l == "rb" && callee.k == "call" then node "call" (callee.cs ++ [arg])
  else if l == "java" && callee.k == "field_access" then node "method_invocation" (callee.cs ++ [arg])
  else if before.head?.any (·.v == "new") && !before.any (·.group "(") then node
    (if l == "java" then "object_creation_expression" else "new_expression")
    ([before.head!.anon] ++ maybeNode r (if l == "java" then "type" else "expr") (before.drop 1) ++ middle ++ [arg])
  else node (callKind l) ([callee] ++ middle ++ [arg])

def comprehension (r : Build) (xs : List N) : List N :=
  let (body,tl) := upto (·.v == "for") xs
  let (left,rest) := upto (·.v == "in") (tl.drop 1)
  let (val,cond) := upto (·.v == "if") (rest.drop 1)
  maybeNode r "expr" body ++ [node "for_in_clause" ((tl.take 1).map N.anon ++ maybeNode r "expr" left ++
     (rest.take 1).map N.anon ++ maybeNode r "expr" val)] ++
     (if cond.isEmpty then [] else [node "if_clause" ([cond.head!.anon] ++ maybeNode r "expr" (cond.drop 1))])

def lowerJsx (fuel : Nat) (r : Build) (l : String) (n : N) : N :=
  match fuel with
  | 0 => n
  | d+1 =>
    if n.k == "jsx_expression" then
      .mk n.d (n.cs.flatMap (fun c => if c.k == "@jsxInner" then
        let ts := groupTokens (Ag.Markup.codeLex l c.v c.a)
        if ts.all (fun x => x.k.endsWith "comment") then ts else maybeNode r "expr" ts
        else [c]))
    else .mk n.d (n.cs.map (lowerJsx d r l))

def single (r : Build) (l : String) (n : N) : N :=
  let ins := inner n
  if n.k.startsWith "jsx_" then lowerJsx (n.b.byte - n.a.byte + 2) r l n
  else if n.group "(" then
    if l == "py" && ins.any (·.v == "for") then wrap "generator_expression" n (comprehension r ins)
    else if ["py","rs"].contains l && (ins.isEmpty || ins.any (·.v == ",")) then wrap
      (if l == "py" then "tuple" else if ins.isEmpty then "unit_expression" else "tuple_expression") n (sep r "expr" ins)
    else wrap "parenthesized_expression" n (maybeNode r "expr" ins)
  else if n.group "[" then
    if l == "py" && ins.any (·.v == "for") then wrap "list_comprehension" n (comprehension r ins)
    else wrap (if l == "py" then "list" else if l == "rs" then "array_expression" else "array") n (sep r "expr" ins)
  else if n.group "{" then
    wrap (if l == "py" then (if ins.isEmpty || ins.any (·.v == ":") then "dictionary" else "set")
          else "object") n (sep r "prop" ins)
  else if ["template_string","string"].contains n.k && !n.cs.isEmpty then
    .mk n.d (n.cs.map (fun c =>
      if ["template_substitution","interpolation"].contains c.k then
        .mk c.d (c.cs.flatMap (fun f => if f.k == "@embed" then maybeNode r "expr" (raw l f.v f.a) else [f]))
      else c))
  else styLeaf l n

def parseArg (r : Build) (l : String) (xs : List N) : N :=
  let (left,right) := upto (·.v == "=") xs
  if l == "py" && !left.isEmpty && !right.isEmpty then node "keyword_argument"
    (maybeNode r "expr" left ++ right.take 1 ++ maybeNode r "expr" (right.drop 1))
  else if l == "py" && xs.any (·.v == "for") then node "generator_expression" (comprehension r xs)
  else r "expr" xs

def protectAngles (xs : List N) : List N :=
  if !xs.any (·.v == "<") then xs else
    let (out,pending) := xs.foldl (fun (st : List N × List N) n =>
      if st.2.isEmpty && n.v == "<" then (st.1,[n])
      else if !st.2.isEmpty then
        if n.v == ">" then (node "@<" (n::st.2).reverse :: st.1,[])
        else if n.v == "<" then (st.2 ++ st.1,[n]) else (st.1,n::st.2)
      else (n::st.1,[])) ([],[])
    let tmp := (pending ++ out).reverse
    let (_,result) := tmp.foldr (fun n (st : N × List N) =>
      if n.group "<" && !st.1.group "(" then (n,n.cs ++ st.2) else (n,n::st.2)) (default,[])
    result

def untilGap (a : N) : List N → List N × List N
  | [] => ([],[])
  | x::xs => if x.a.byte > a.b.byte then ([],x::xs) else
      let (same,rem) := untilGap x xs
      (x::same,rem)

def rbSend (r : Build) (xs : List N) : Option N := do
  let h ← xs.head?
  let (tailId,arg) := untilGap h (xs.drop 1)
  let a ← arg.head?
  if h.k != "identifier" || !tailId.all (fun w => w.k == "identifier" || w.v == ".") ||
      precedence "rb" a.v != 0 || ["if","unless","do","while","."].contains a.v then none
  else
    let callee := r "expr" (h::tailId)
    let args := node "argument_list" (sep r "expr" arg)
    some (node "call" ((if callee.k == "call" then callee.cs else [callee]) ++ [args]))

def parseExpr (r : Build) (l : String) (xs₀ : List N) : N :=
  let xs := if l == "py" then pyOperators xs₀ else if isTypedJs l || ["cpp","rs","java"].contains l then protectAngles xs₀ else xs₀
  let h := xs.headD default
  let z := xs.getLastD default
  let t := xs.drop 1
  if xs.length <= 1 then single r l h
  else if h.v == "lambda" && l == "py" then
    let (ps,tl) := upto (·.v == ":") t
    node "lambda" ([h.anon] ++ (if ps.isEmpty then [] else [node "lambda_parameters" (sep r "param" ps)]) ++
      tl.take 1 ++ maybeNode r "expr" (tl.drop 1))
  else if h.v == "function" || h.v == "async" && t.head?.any (·.v == "function") then r "funExpr" xs
  else if let some msg := (if l == "rb" then rbSend r xs else none) then msg
  else if xs.any (·.v == ",") && !(l == "py" && xs.any (·.v == "=")) then
    node (if l == "py" then "expression_list" else "sequence_expression") (sep r "expr" xs)
  else if let some i := opIndex l xs then
    if l == "py" && h.v == "not" && precedence l xs[i]!.v >= 6 then
      node "not_operator" ([h.anon] ++ maybeNode r "expr" t)
    else binary r l xs i
  else if ["await","yield","!","~","-","+","not","typeof","delete","void","...","++","--"].contains h.v ||
      ["py","rs","go","c","cpp"].contains l && ["&","*","**"].contains h.v then
    let k := if h.v == "..." then "spread_element"
      else if h.v == "await" && l == "py" then "await"
      else if ["await","yield"].contains h.v then h.v ++ "_expression"
      else if ["--","++"].contains h.v then "update_expression"
      else if l == "py" then (if h.v == "not" then "not_operator" else if h.v == "*" then "list_splat"
                              else if h.v == "**" then "dictionary_splat" else "unary_operator")
      else if l == "rs" && h.v == "&" then "reference_expression" else "unary_expression"
    node k ([h.anon] ++ maybeNode r "expr" t)
  else if ["++","--"].contains z.v then node "update_expression" [r "expr" xs.dropLast,z]
  else if z.group "(" then call r l xs.dropLast z
  else if z.k == "template_string" && isJs l then node "call_expression" [r "expr" xs.dropLast,r "expr" [z]]
  else if z.group "[" then
    let left := xs.dropLast
    let prev := left.getLastD default
    let lft := if prev.v == "?." then maybeNode r "expr" left.dropLast ++ [optDot prev]
               else maybeNode r "expr" left
    let (op,ins,cl) := edgeParts z
    let subs := if l == "py" && ins.any (·.v == ":") then [node "slice" (sep r "expr" ins ":")]
                else maybeNode r "expr" ins
    node (if l == "py" then "subscript" else if ["rs","go"].contains l then "index_expression"
          else if l == "java" then "array_access" else "subscript_expression") (lft ++ op ++ subs ++ cl)
  else if xs.length >= 3 && [".","?.","->","::"].contains ((xs.dropLast.getLastD default).v) then
    let op := xs.dropLast.getLastD default
    node (if op.v == "::" then "scoped_identifier" else attrKind l)
      [r "expr" xs.dropLast.dropLast, optDot op, propName l z]
  else if h.v == "new" then node "new_expression" ([h.anon] ++ maybeNode r "expr" t)
  else node "expression" (xs.map (single r l))

end Ag.Grammar

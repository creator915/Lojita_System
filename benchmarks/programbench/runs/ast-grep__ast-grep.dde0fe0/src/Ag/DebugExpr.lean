import Std
import Ag.DebugTree
namespace Ag.DebugExpr
open Ag.DebugTree

private def numberKind (c : Ctx) (s : String) : String :=
  let frac := s.contains '.' || s.contains 'e' || s.contains 'E'
  if c.py then (if frac then "float" else "integer")
  else if c.cc then "number_literal"
  else if c.lang == "java" then (if frac then "decimal_floating_point_literal" else "decimal_integer_literal")
  else if c.lang == "go" then (if frac then "float_literal" else "int_literal")
  else if c.lang == "rust" then (if frac then "float_literal" else "integer_literal")
  else "number"

private def strPart (k : String) (l h : Nat) (named := true) : N := .mk k l h named "" []

private def stringNode (c : Ctx) (g : G) : N :=
  let quote := String.ofList (g.s.toList.take 1)
  let closed := g.s.endsWith quote && g.s.length > 1
  let endInner := g.hi - (if closed then 1 else 0)
  let python := c.py
  let kind := if c.js && quote == "`" then "template_string"
              else if c.lang == "go" then (if quote == "`" then "raw_string_literal" else "interpreted_string_literal")
              else if c.cc || ["rust","java","cs"].contains c.lang then "string_literal"
              else "string"
  let content := if c.lang == "go" then (if quote == "`" then "raw_string_literal_content" else "interpreted_string_literal_content")
                 else if c.js then "string_fragment" else "string_content"
  let first := strPart (if python then "string_start" else quote) g.lo (g.lo+1) python
  let mid := if endInner > g.lo+1 then [strPart content (g.lo+1) endInner] else []
  let last := if closed then [strPart (if python then "string_end" else quote) endInner g.hi python] else []
  node (if closed then kind else "ERROR") ([first] ++ mid ++ last)

def scalar (c : Ctx) (g : G) : N :=
  let s := g.s
  if isComment c s then idn g (if c.lang == "rust" then (if s.startsWith "//" then "line_comment" else "block_comment") else "comment")
  else if isNum s then idn g (numberKind c s)
  else if isQuote s then stringNode c g
  else if c.py && s == "..." then idn g "ellipsis"
  else if c.py && ["True","False","None"].contains s then idn g s.toLower
  else if s == "null" && c.lang == "java" then idn g "null_literal"
  else if (c.js || ["json","java","go","rust","cpp"].contains c.lang) &&
      (["true","false","null","this","super","undefined","nil"].contains s) then
    if c.lang == "rust" && ["true","false"].contains s then node "boolean_literal" [anon g]
    else idn g s
  else if isId s then
    idn g (if c.lang == "rust" && c.raw && s.startsWith "$" then "metavariable"
           else if c.lang == "ruby" && c.raw && s.startsWith "$" then "global_variable"
           else if ["kotlin","swift"].contains c.lang then "simple_identifier" else "identifier")
  else anon g

def errorParts (c : Ctx) (p : Parser) (gs : List G) : List N :=
  gs.flatMap (fun g =>
    if g.group && !g.closed then anon g :: (g.inside.map (fun t => if t.group then p "expr" [t] else scalar c t))
    else if g.group then [p "expr" [g]]
    else if ["const","var","function","if","let","while","return","def","for","class","new"].contains g.s
      then [anon g] else [scalar c g])

def typeNode (c : Ctx) (p : Parser) (gs : List G) : N :=
  let h := (gs.headD default)
  if gs.isEmpty then skipN else
  if c.py then node "type" [p "expr" gs]
  else if hasS gs "|" || hasS gs "&" then
    let isUnion := hasS gs "|"
    let mark := if isUnion then "|" else "&"
    let i := gs.length - (gs.reverse.findIdx (strIs mark)) - 1
    node (if isUnion then "union_type" else "intersection_type")
      [p "type" (gs.take i), anon (gs.getD (i) default), p "type" (gs.drop (i+1))]
  else if gs.length > 1 && lastS gs == "[" then
    node "array_type" ([p "type" gs.dropLast] ++ ungrouped (gs.getLastD default) [])
  else if gs.length > 1 && ((gs.getD (1) default)).s == "<" && lastS gs == ">" then
    let args := separated (p "type") [","] (gs.drop 2).dropLast
    node "generic_type" [(idn h "type_identifier").asF "name",
      (node "type_arguments" ([anon (gs.getD (1) default)] ++ args ++ [anon (gs.getLastD default)])).asF "type_arguments"]
  else if h.s == "{" then wrap "object_type" h (separated (p "signature") [";",","] h.inside)
  else if c.ts && (isQuote h.s || isNum h.s || ["true","false","null","undefined"].contains h.s) then node "literal_type" [scalar c h]
  else if c.lang == "rust" && ["bool","str","i8","i16","i32","i64","i128","isize","u8","u16","u32","u64","u128","usize","f32","f64","char"].contains h.s then idn h "primitive_type"
  else if c.lang == "java" && h.s == "void" then idn h "void_type"
  else if c.lang == "java" && h.s == "boolean" then idn h "boolean_type"
  else if c.ts && ["any","string","number","boolean","void","unknown","never","symbol","object","bigint","intrinsic"].contains h.s then
    node "predefined_type" [anon h]
  else if c.cc then idn h (if ["int","char","void","bool","float","double","long","short"].contains h.s then "primitive_type" else "type_identifier")
  else if c.lang == "java" && ["int","byte","short","long","char","float","double"].contains h.s then
    node (if ["float","double"].contains h.s then "floating_point_type" else "integral_type") [anon h]
  else idn h "type_identifier"

def annot (p : Parser) (gs : List G) : N :=
  if gs.isEmpty then skipN else node "type_annotation" [anon (gs.headD default), onSub p "type" (gs.drop 1)]

def pairNode (c : Ctx) (p : Parser) (bindP : Bool) (gs : List G) : N :=
  let (key,vt) := splitAtS gs ":"
  let keyNode :=
    if c.js && key.length == 1 && isId (headS key) then idn (key.headD default) "property_identifier"
    else p "expr" key
  if vt.isEmpty then
    if c.js && gs.length == 1 && isId (headS gs) then
      idn (gs.headD default) (if bindP then "shorthand_property_identifier_pattern" else "shorthand_property_identifier")
    else p (if bindP then "bind" else "expr") gs
  else
    node (if bindP then "pair_pattern" else "pair")
      [keyNode.asF "key",anon (vt.headD default),onSub p (if bindP then "bind" else "expr") (vt.drop 1) "value"]

def bindNode (c : Ctx) (p : Parser) (gs : List G) : N :=
  if gs.isEmpty then skipN else
  let h := (gs.headD default)
  if h.s == "{" then wrap "object_pattern" h (separated (pairNode c p true) [","] h.inside)
  else if h.s == "[" then wrap "array_pattern" h (separated (p "bind") [","] h.inside)
  else if h.s == "..." then node "rest_pattern" [anon h,p "bind" (gs.drop 1)]
  else if hasS gs "=" then
    let (a,b) := splitAtS gs "="
    node "assignment_pattern" [(p "bind" a).asF "left",anon (b.headD default), onSub p "expr" (b.drop 1) "right"]
  else p "expr" gs

def param (c : Ctx) (p : Parser) (gs : List G) : N :=
  let (left,dflt) := splitAtS gs "="
  let (base,ty) := splitAtS left ":"
  let optional := lastS base == "?"
  let base' := if optional then base.dropLast else base
  if c.ts then
    node (if optional then "optional_parameter" else "required_parameter")
      ([onSub p "bind" base' "pattern"] ++ (if optional then [anon (base.getLastD default)] else []) ++
      [(annot p ty).asF "type"] ++
      (if dflt.isEmpty then [] else [anon (dflt.headD default),onSub p "expr" (dflt.drop 1) "value"]))
  else if c.py then
    let n := if ["*","**"].contains (headS base') then
        node (if headS base' == "*" then "list_splat_pattern" else "dictionary_splat_pattern")
        [anon (base'.headD default),onSub p "bind" (base'.drop 1)]
      else onSub p "bind" base'
    if !ty.isEmpty then
      node (if dflt.isEmpty then "typed_parameter" else "typed_default_parameter")
        ([(if dflt.isEmpty then n else n.asF "name"), anon (ty.headD default), onSub p "type" (ty.drop 1) "type"] ++
          (if dflt.isEmpty then [] else [anon (dflt.headD default),onSub p "expr" (dflt.drop 1) "value"]))
    else if !dflt.isEmpty then node "default_parameter" [n.asF "name", anon (dflt.headD default),onSub p "expr" (dflt.drop 1) "value"]
    else n
  else if c.lang == "rust" && !ty.isEmpty then
    node "parameter" [onSub p "bind" base' "pattern",anon (ty.headD default), onSub p "type" (ty.drop 1) "type"]
  else if c.lang == "go" && !gs.isEmpty then
    node "parameter_declaration" ([if gs.length < 2 then skipN else (idn (gs.headD default)).asF "name", (p "type" [(gs.getLastD default)]).asF "type"])
  else if (c.cc || c.lang == "java") && !gs.isEmpty then
    let namedP := gs.length > 1
    let k := if c.cc then "parameter_declaration" else if namedP then "formal_parameter" else "ERROR"
    node k [(p "type" [(gs.headD default)]).asF (if k == "ERROR" then "" else "type"), if namedP then (idn (gs.getLastD default)).asF (if c.cc then "declarator" else "name") else skipN]
  else p "bind" gs

def params (c : Ctx) (p : Parser) (g : G) :=
  wrap (if c.py || c.lang == "rust" then "parameters" else if c.lang == "go" || c.cc then "parameter_list" else "formal_parameters") g
    (separated (param c p) [","] g.inside)

def argument (c : Ctx) (p : Parser) (gs : List G) : N :=
  if c.py && hasS gs "=" then
    let (l,v) := splitAtS gs "="
    node "keyword_argument" [onSub p "expr" l "name", anon (v.headD default),onSub p "expr" (v.drop 1) "value"]
  else if c.py && ["*","**"].contains (headS gs) then
    node (if headS gs == "*" then "list_splat" else "dictionary_splat") [anon (gs.headD default),onSub p "expr" (gs.drop 1)]
  else if c.lang == "cs" then node "argument" [p "expr" gs]
  else if ["kotlin","swift"].contains c.lang then node "value_argument" [(p "expr" gs).asF (if c.lang == "swift" then "value" else "")]
  else if c.js && gs.length == 1 && headS gs == "..." then node "ERROR" [anon (gs.headD default)]
  else p "expr" gs

def arguments (c : Ctx) (p : Parser) (g : G) :=
  wrap (if c.js || ["rust","lua"].contains c.lang then "arguments" else if ["kotlin","swift"].contains c.lang then "value_arguments" else "argument_list") g
    (separated (argument c p) [","] g.inside)

def groupExpr (c : Ctx) (p : Parser) (g : G) : N :=
  let ns := g.inside
  if g.s == "(" then
    if c.py && (ns.isEmpty || hasS ns ",") then wrap "tuple" g (separated (p "expr") [","] ns)
    else wrap "parenthesized_expression" g [onSub p "expr" ns]
  else if g.s == "[" && c.py && hasS ns "for" then
    let (body,fr) := splitAtS ns "for"
    let (left,ir) := splitAtS (fr.drop 1) "in"
    let (right,condR) := splitAtS (ir.drop 1) "if"
    wrap "list_comprehension" g
      [onSub p "expr" body "body",
       node "for_in_clause" [anon (fr.headD default),onSub p "bind" left "left",anon (ir.headD default),onSub p "expr" right "right"],
       if condR.isEmpty then skipN else node "if_clause" [anon (condR.headD default),onSub p "expr" (condR.drop 1)]]
  else if g.s == "[" then
    wrap (if c.py then "list" else if c.lang == "rust" then "array_expression" else "array") g (separated (p "expr") [","] ns)
  else if c.py && !ns.isEmpty && !hasS ns ":" then wrap "set" g (separated (p "expr") [","] ns)
  else wrap (if c.py then "dictionary" else "object") g (separated (pairNode c p false) [","] ns)

def makeMember (c : Ctx) (a : N) (op name : G) : N :=
  let optional := op.s == "?."
  let o := if optional then (if c.ts then node "optional_chain" [anon op] else idn op "optional_chain").asF "optional_chain" else anon op
  if c.py then node "attribute" [a.asF "object",o,(idn name).asF "attribute"]
  else if c.lang == "go" then node "selector_expression" [a.asF "operand",o,(idn name "field_identifier").asF "field"]
  else if c.lang == "rust" then node "field_expression" [a.asF "value",o,(idn name "field_identifier").asF "field"]
  else if c.lang == "java" then node "field_access" [a.asF "object",o,(idn name).asF "field"]
  else if c.lang == "cs" then node "member_access_expression" [a.asF "expression",o,(idn name).asF "name"]
  else if c.lang == "ruby" then node "call" [a.asF "receiver",o.asF "operator",(idn name).asF "method"]
  else if c.lang == "kotlin" then node "navigation_expression" [a,node "navigation_suffix" [o,idn name "simple_identifier"]]
  else if c.lang == "swift" then node "navigation_expression" [a.asF "target",(node "navigation_suffix" [o,(idn name "simple_identifier").asF "suffix"]).asF "suffix"]
  else if c.lang == "lua" then node (if op.s == ":" then "method_index_expression" else "dot_index_expression") [a.asF "table",o,(idn name).asF (if op.s == ":" then "method" else "field")]
  else if c.lang == "cpp" && op.s == "::" then node "qualified_identifier" [(a.asK "namespace_identifier").asF "scope",o,(idn name).asF "name"]
  else if c.cc then node "field_expression" [a.asF "argument",o.asF "operator",(idn name "field_identifier").asF "field"]
  else node "member_expression" [a.asF "object",o,(idn name "property_identifier").asF "property"]

def makeCall (c : Ctx) (p : Parser) (base : List G) (g : G) : N :=
  let args := arguments c p g
  let a := p "expr" base
  if c.lang == "java" then
    let ns := if a.k == "field_access" then a.ns.dropLast ++ [(a.ns.getLastD default).asF "name"] else [a.asF "name"]
    node "method_invocation" (ns ++ [args.asF "arguments"])
  else if c.lang == "ruby" then
    node "call" ((if a.k == "call" then a.ns else [a.asF "method"]) ++ [args.asF "arguments"])
  else if ["kotlin","swift"].contains c.lang then node "call_expression" [a,node "call_suffix" [args]]
  else if c.lang == "lua" then node "function_call" [a.asF "name",args.asF "arguments"]
  else if c.lang == "cs" then node "invocation_expression" [a.asF "function",args.asF "arguments"]
  else if c.lang == "go" && !c.inBody && base.length == 3 && ((base.getD (1) default)).s == "." && !g.inside.isEmpty && !hasS g.inside "," then
    node "type_conversion_expression"
      ([(node "qualified_type" [(idn (base.headD default) "package_identifier").asF "package",anon (base.getD (1) default),
        (idn (base.getLastD default) "type_identifier").asF "name"]).asF "type"] ++
        ungrouped g [onSub p "expr" g.inside "operand"])
  else node (if c.py then "call" else "call_expression") [a.asF "function",args.asF "arguments"]

private def precedence (c : Ctx) (s : String) : Nat :=
  if s == "," then 1
  else if ["=","+=","-=","/=","*=","%=","**=","<<=",">>=","&=","|=","^=","&&=","||=","??=",":=","<-"].contains s then 2
  else if s == "=>" then 3
  else if s == "?" || (c.py && s == "if") then 4
  else if ["||","??","or"].contains s then 5
  else if ["&&","and"].contains s then 6
  else if s == "not" && c.py then 7
  else if c.py && ["==","!=","<",">","<=",">=","in","is"].contains s then 8
  else if s == "|" then 9 else if s == "^" then 10 else if s == "&" then 11
  else if ["===","!==","==","!="].contains s then 12
  else if ["<",">","<=",">=","instanceof","in","as","satisfies"].contains s then 13
  else if ["<<",">>",">>>"].contains s then 14
  else if ["+","-"].contains s then 15
  else if ["*","/","%","//","@"].contains s then 16
  else if s == "**" then 17 else 100

def binaryIdx (c : Ctx) (gs : List G) : Option Nat :=
  let (_,_,idx,_) := gs.foldl (fun (st : Nat × Nat × Option Nat × String) g =>
    let (i,best,idx,prev) := st
    let rank := precedence c g.s
    let unary := ["+","-","*","&"].contains g.s && (precedence c prev < 100 || ["!","~","not"].contains prev)
    if i > 0 && rank < 100 && !unary && (rank < best || (rank == best && ![2,3,4,17].contains rank)) then
      (i+1,rank,some i,g.s)
    else (i+1,best,idx,g.s)) (0,100,none,"")
  idx

private def assignNode (c : Ctx) (p : Parser) (left : List G) (o : G) (right : List G) :=
  let aug := o.s != "="
  let a := if c.py && hasS left "," then node "pattern_list" (separated (p "expr") [","] left) else p "expr" left
  let b := if c.py && hasS right "," then node "expression_list" (separated (p "expr") [","] right) else p "expr" right
  let k := if c.py then (if aug then "augmented_assignment" else "assignment")
           else if c.lang == "go" then (if o.s == ":=" then "short_var_declaration" else "assignment_statement")
           else if aug && c.js then "augmented_assignment_expression" else "assignment_expression"
  let lhs := if c.lang == "go" then node "expression_list" [a] else a
  let rhs := if c.lang == "go" then node "expression_list" [b] else b
  let op := if (aug && o.s != ":=") || (c.lang == "java" || c.lang == "go" && o.s == "=") then (anon o).asF "operator" else anon o
  node k [lhs.asF "left",op,rhs.asF "right"]

private def binaryNode (c : Ctx) (p : Parser) (left : List G) (o : G) (right : List G) : N :=
  let s := o.s
  let rank := precedence c s
  if right.isEmpty then node "ERROR" [p "expr" left,anon o]
  else if s == "," then
    node (if c.py then "expression_list" else "sequence_expression") (separated (p "expr") [","] (left ++ o :: right))
  else if rank == 2 then assignNode c p left o right
  else if s == "=>" then
    let async := headS left == "async" && left.length > 1
    let g := if async then (left.getD (1) default) else (left.headD default)
    let a := if g.s == "(" then (params c p g).asF "parameters" else (idn g).asF "parameter"
    let body := if headS right == "{" then p "block" right else p "expr" right
    node "arrow_function" [(if async then anon (left.headD default) else skipN),a,anon o,body.asF "body"]
  else if s == "?" then
    let (yes,noT) := splitAtS right ":"
    node (if c.lang == "c" || c.lang == "cpp" || c.lang == "java" then "conditional_expression" else "ternary_expression")
      [onSub p "expr" left "condition",anon o,onSub p "expr" yes "consequence",
       if noT.isEmpty then skipN else anon (noT.headD default),onSub p "expr" (noT.drop 1) "alternative"]
  else if c.py && s == "if" then
    let (cond,alt) := splitAtS right "else"
    node "conditional_expression" [p "expr" left,anon o,onSub p "expr" cond,if alt.isEmpty then skipN else anon (alt.headD default),onSub p "expr" (alt.drop 1)]
  else if c.py && rank == 8 then
    let a := p "expr" left
    node "comparison_operator" ((if a.k == "comparison_operator" then a.ns else [a]) ++ [(anon o).asF "operators",p "expr" right])
  else if c.ts && (s == "as" || s == "satisfies") then
    node (s ++ "_expression") [p "expr" left,anon o,p "type" right]
  else
    let k := if c.py then (if s == "and" || s == "or" then "boolean_operator" else "binary_operator") else "binary_expression"
    node k [onSub p "expr" left "left",(anon o).asF "operator",onSub p "expr" right "right"]

private def escapeLen (cs : List Char) : Nat :=
  match cs with
  | '\\' :: 'u' :: '{' :: r => 4 + (r.takeWhile (· != '}')).length
  | '\\' :: 'u' :: _ => 6 | '\\' :: 'U' :: _ => 10 | '\\' :: 'x' :: _ => 4
  | _ => 2

private def fragments (c : Ctx) (p : Parser) (content : String) (template pyFormat : Bool) : Nat → List Char → Nat → List N
  | 0,_,_ => []
  | _+1,[],_ => []
  | f+1,cs@(x :: r),pos =>
    if x == '\\' then
      let e := String.ofList (cs.take (escapeLen cs))
      strPart "escape_sequence" pos (pos+e.utf8ByteSize) :: fragments c p content template pyFormat f (cs.drop e.length) (pos+e.utf8ByteSize)
    else if (template && x == '$' && r.head? == some '{') || (pyFormat && x == '{') then
      let advance := if template then 2 else 1
      let subCs := cs.drop advance
      let inner := String.ofList (subCs.takeWhile (· != '}'))
      let op := if template then "\u0024{" else "{"
      let lo := pos + advance
      let hi := lo + inner.utf8ByteSize
      let close := subCs.length > inner.length
      let expr := onSub p "expr" (groupsAt c inner lo) (if pyFormat then "expression" else "")
      let ns := [strPart op pos lo false,expr] ++ (if close then [strPart "}" hi (hi+1) false] else [])
      node (if pyFormat then "interpolation" else "template_substitution") ns ::
        fragments c p content template pyFormat f (subCs.drop (inner.length + (if close then 1 else 0))) (hi + (if close then 1 else 0))
    else
      let tail := r.takeWhile fun ch => ch != '\\' && !(template && ch == '$') && !(pyFormat && ch == '{')
      let str := String.ofList (x :: tail)
      strPart content pos (pos+str.utf8ByteSize) :: fragments c p content template pyFormat f (r.drop tail.length) (pos+str.utf8ByteSize)

private def richString (c : Ctx) (p : Parser) (g : G) (start : Nat) (pyFormat := false) : N :=
  let n := scalar c g
  let q := String.ofList (g.s.toList.take 1)
  let template := c.js && q == "`"
  let last := g.hi - 1
  let txt := sub c.src (g.lo+1) last
  let content := if c.js then "string_fragment" else "string_content"
  let fs := fragments c p content template pyFormat (txt.length+1) txt.toList (g.lo+1)
  let body := if c.py && !pyFormat && fs.any (·.k == "escape_sequence") then
      [(node "string_content" (fs.filter (·.k == "escape_sequence"))).span (g.lo+1) last]
    else fs
  if !g.s.endsWith q || g.s.length ≤ 1 then n else
  node n.k ([(strPart (if c.py then "string_start" else q) start (g.lo+1) c.py)] ++ body ++
    [strPart (if c.py then "string_end" else q) last g.hi c.py])

def expression (c : Ctx) (p : Parser) (gs : List G) : N := Id.run do
  if gs.isEmpty then return skipN
  let h := (gs.headD default)
  let last := (gs.getLastD default)
  let len := gs.length
  if gs.any (!·.closed) then return node "ERROR" (errorParts c p gs)
  if c.py && len == 2 && ["f","r","fr","rf","b","u"].contains h.s.toLower && isQuote last.s && h.hi == last.lo then
    return richString c p last h.lo (h.s.toLower.contains 'f')
  if len == 1 && isQuote h.s && (c.py || c.js) then return richString c p h h.lo
  if len == 1 then return if h.group then groupExpr c p h else scalar c h
  if c.py && h.s == "lambda" && hasS gs ":" then
    let (pr,body) := splitAtS (gs.drop 1) ":"
    return node "lambda" [anon h,if pr.isEmpty then skipN else (node "lambda_parameters" (separated (param c p) [","] pr)).asF "parameters",
      anon (body.headD default),onSub p "expr" (body.drop 1) "body"]
  if h.s == "function" || (h.s == "async" && ((gs.getD (1) default)).s == "function") then return p "fnExpr" gs
  if c.js && h.s == "<" && [">","/>"].contains last.s then return p "jsx" gs
  if h.s == "/" && hasS (gs.drop 1) "/" && c.js then
    let (body,rest) := splitAtS (gs.drop 1) "/"
    return node "regex" [anon h, (strPart "regex_pattern" h.hi (rest.headD default).lo).asF "pattern",anon (rest.headD default),
      if rest.length > 1 then (idn ((rest.getD (1) default)) "regex_flags").asF "flags" else skipN]
  if c.ts && last.s == "(" && (lastS gs.dropLast == ">") && hasS gs "<" then
    let (fn,tys) := splitAtS gs.dropLast "<"
    let newE := headS fn == "new"
    return node (if newE then "new_expression" else "call_expression")
      [if newE then anon (fn.headD default) else skipN, onSub p "expr" (if newE then fn.drop 1 else fn) (if newE then "constructor" else "function"),
      (node "type_arguments" ([anon (tys.headD default)] ++ separated (p "type") [","] (tys.drop 1).dropLast ++ [anon (tys.getLastD default)])).asF "type_arguments",
      (arguments c p last).asF "arguments"]
  if c.py && !hasS gs "=" && !hasS gs "and" && !hasS gs "or" && hasS gs "not" then
    let i := gs.findIdx (strIs "not")
    let isNot := i > 0 && (gs.getD (i-1) default).s == "is"
    let notIn := gs[i+1]?.any (strIs "in")
    if (isNot || notIn) && i > 0 then
      let j := if isNot then i-1 else i
      let name := if isNot then "is not" else "not in"
      let op := (node name [(anon (gs.getD (j) default)),anon (gs.getD (j+1) default)]).asK name false
      return node "comparison_operator" [onSub p "expr" (gs.take j),op.asF "operators",onSub p "expr" (gs.drop (j+2))]
  let idx := if c.py && hasS gs "=" then some (gs.findIdx (strIs "=")) else binaryIdx c gs
  if let some i := idx then
    if !(h.s == "not" && precedence c (gs.getD (i) default).s >= 8 && c.py) then
      return binaryNode c p (gs.take i) (gs.getD (i) default) (gs.drop (i+1))
  if h.s == "new" && !c.py then
    return node (if c.lang == "java" then "object_creation_expression" else "new_expression")
      [anon h, onSub p "expr" (if last.s == "(" then (gs.drop 1).dropLast else gs.drop 1) "constructor",
       if last.s == "(" then (arguments c p last).asF "arguments" else skipN]
  if ["!","~","+","-","typeof","void","delete","not","await","yield","...","++","--"].contains h.s then
    let k := if h.s == "..." then "spread_element" else if h.s == "await" then (if c.py then "await" else "await_expression")
             else if h.s == "yield" then (if c.py then "yield" else "yield_expression")
             else if ["++","--"].contains h.s then "update_expression" else if c.py then (if h.s == "not" then "not_operator" else "unary_operator") else "unary_expression"
    let fielded := ["update_expression","unary_expression","unary_operator","not_operator"].contains k
    return node k [(anon h).asF (if fielded && k != "not_operator" then "operator" else ""),onSub p "expr" (gs.drop 1) (if fielded then "argument" else "")]
  if ["++","--"].contains last.s then return node "update_expression" [onSub p "expr" gs.dropLast "argument",(anon last).asF "operator"]
  if c.lang == "rust" && len >= 3 && (gs.getD (len-2) default).s == "!" && last.group then
    let tokenNodes := last.inside.flatMap (fun g =>
      if c.raw && g.s.startsWith "$" then
        let n := (g.s.toList.takeWhile (· == '$')).length
        ((List.range n).map (fun i => strPart "$" (g.lo+i) (g.lo+i+1) false)) ++
          (if n < g.s.length then [strPart "identifier" (g.lo+n) g.hi] else [])
      else [scalar c g])
    return node "macro_invocation" [onSub p "expr" (gs.take (len-2)) "macro",anon (gs.getD (len-2) default),wrap "token_tree" last tokenNodes]
  if last.s == "(" then
    let base := gs.dropLast
    if lastS base == "?." then
      return node "call_expression" [onSub p "expr" base.dropLast "function",(if c.ts then anon (base.getLastD default) else (idn (base.getLastD default) "optional_chain").asF "optional_chain"),(arguments c p last).asF "arguments"]
    return makeCall c p base last
  if last.s == "[" then
    let base := gs.dropLast
    let optional := lastS base == "?."
    let idx := if c.py && hasS last.inside ":" then node "slice" (separated (p "expr") [":"] last.inside) else onSub p "expr" last.inside
    return node (if c.py then "subscript" else if c.lang == "go" || c.lang == "rust" then "index_expression" else "subscript_expression")
      ([onSub p "expr" (if optional then base.dropLast else base) (if c.py then "value" else if c.lang == "go" then "operand" else if c.cc then "argument" else "object"),
        if !optional then skipN else (if c.ts then node "optional_chain" [anon (base.getLastD default)] else idn (base.getLastD default) "optional_chain").asF "optional_chain"] ++
       ungrouped last [idx.asF (if c.py then "subscript" else "index")])
  if len >= 3 && ([".","?.","->","::"].contains (gs.getD (len-2) default).s || (c.lang == "lua" && (gs.getD (len-2) default).s == ":")) then
    let base := gs.take (len-2)
    if c.js && isId (lastS base) && base.dropLast.getLast?.any G.group then
      let m := makeMember c (p "expr" base.dropLast) (gs.getD (len-2) default) last
      return node m.k (m.ns.take 1 ++ [node "ERROR" [idn (base.getLastD default)]] ++ m.ns.drop 1)
    return makeMember c (p "expr" base) (gs.getD (len-2) default) last
  return node "ERROR" (errorParts c p gs)

end Ag.DebugExpr

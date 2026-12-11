import Std
import Ag.DebugTree
import Ag.DebugExpr
namespace Ag.DebugStmt
open Ag.DebugTree Ag.DebugExpr

def segments (c : Ctx) (gs : List G) : List (List G) :=
  let (rev,cur) := gs.foldl (fun (st : List (List G) × List G) g =>
    match st.2 with
    | [] => (st.1,[g])
    | prev :: _ =>
      let start := (st.2.getLastD default)
      let linebreak := (sub c.src prev.hi g.lo).contains '\n'
      let clause := ["else","catch","finally","elif","except"].contains g.s || (c.py && start.s == "@" && ["@","def","class","async"].contains g.s)
      let compound := ["async","function","fn","class","if","while","for","switch","try","def","@","interface","export"].contains start.s
      let indent := (point c.src g.lo).2
      let pySuite := c.py && compound && indent > (point c.src start.lo).2
      let continuation := ["+","-","*","/","=>","=","&&","||","??","?",":","|",".","?.",","].contains prev.s ||
        (c.js && [".","?.","(","[","+","&&","||","??","?"].contains g.s && !["return","break","continue"].contains prev.s)
      let boundary := (!clause && (prev.s == ";" || prev.s == "{" && compound ||
        (linebreak && !pySuite && !continuation))) ||
        (isComment c prev.s) || (isComment c g.s && !c.js && !continuation && !pySuite)
      if boundary then (st.2.reverse :: st.1,[g]) else (st.1, g::st.2)) ([],[])
  (if cur.isEmpty then rev else cur.reverse :: rev).reverse

def missing (k : String) (pos : Nat) (named := false) : N := .mk ("MISSING " ++ k) pos pos named "" []

private def declarator (c : Ctx) (p : Parser) (gs : List G) : N :=
  let (head,init) := splitAtS gs "="
  let (lhs,ty) := splitAtS head ":"
  let k := if c.cc then "init_declarator" else "variable_declarator"
  let n := onSub p "bind" lhs (if c.cc then "declarator" else "name")
  if c.cc && init.isEmpty then n
  else node k ([n,(annot p ty).asF "type"] ++
    (if init.isEmpty then [] else [anon (init.headD default),onSub p "expr" (init.drop 1) "value"]))

private def declaration (c : Ctx) (p : Parser) (gs semi : List G) : N :=
  let h := (gs.headD default)
  let args := gs.drop 1
  if c.js then
    if args.isEmpty || headS args == "=" || (lastS args == "=" && semi.isEmpty) then node "ERROR" (errorParts c p gs)
    else
      let bad := lastS args == "="
      let ds := separated (declarator c p) [","] (if bad then args.dropLast else args)
      node (if h.s == "var" then "variable_declaration" else "lexical_declaration")
        ([(anon h).asF (if h.s == "var" then "" else "kind")] ++ ds ++
          (if bad then [node "ERROR" [anon (args.getLastD default)]] else []) ++ semi.map anon)
  else if c.lang == "rust" then
    let muta := headS args == "mut"
    let (hds,init) := splitAtS (if muta then args.drop 1 else args) "="
    let (bds,ty) := splitAtS hds ":"
    let binding := onSub p "bind" bds
    let pat := if c.raw && binding.k == "metavariable" then node "range_pattern" [binding.asF "left",missing ".." binding.hi] else binding
    node "let_declaration"
      ([anon h, if muta then idn (args.headD default) "mutable_specifier" else skipN,pat.asF "pattern"] ++
       (if ty.isEmpty then [] else [anon (ty.headD default),onSub p "type" (ty.drop 1) "type"]) ++
       (if init.isEmpty then [] else [anon (init.headD default),onSub p "expr" (init.drop 1) "value"]) ++
       (if semi.isEmpty then [missing ";" (gs.getLastD default).hi] else semi.map anon))
  else
    node (if c.cc then "declaration" else "local_variable_declaration")
      ([(p "type" [h]).asF "type"] ++
       (separated (fun s => (declarator c p s).asF "declarator") [","] args) ++ semi.map anon)

def functionNode (c : Ctx) (p : Parser) (gs : List G) (expr := false) (method := false) : N :=
  let async := headS gs == "async"
  let g' := if async then gs.drop 1 else gs
  let (left,pr) := splitAtS (if method then g' else g'.drop 1) "("
  let generator := headS left == "*"
  let name := if generator then left.drop 1 else left
  let (ty,body) := splitAtS (pr.drop 1) "{"
  let k := if body.isEmpty then "ERROR" else if method then "method_definition" else if c.lang == "rust" then "function_item"
    else if generator then (if expr then "generator_function" else "generator_function_declaration")
    else if expr || name.isEmpty then "function_expression" else "function_declaration"
  let ns :=
    (if async then [anon (gs.headD default)] else []) ++
    (if method || g'.isEmpty then [] else [anon (g'.headD default)]) ++
    (if generator then [anon (left.headD default)] else []) ++
    (if name.isEmpty then [] else [(if method then idn (name.headD default) "property_identifier" else scalar c (name.headD default)).asF "name"]) ++
    (if c.ts && hasS name "<" && lastS name == ">" then
      let tp := (splitAtS name "<").2
      let items := separated (fun xs =>
        let (base,v) := splitAtS xs "="
        let (nm,consT) := splitAtS base "extends"
        node "type_parameter" [(idn (nm.headD default) "type_identifier").asF "name",
          if consT.isEmpty then skipN else (node "constraint" [anon (consT.headD default),onSub p "type" (consT.drop 1)]).asF "constraint",
          if v.isEmpty then skipN else (node "default_type" [anon (v.headD default),onSub p "type" (v.drop 1)]).asF "value"])
        [","] (tp.drop 1).dropLast
      [(node "type_parameters" ([anon (tp.headD default)] ++ items ++ [anon (tp.getLastD default)])).asF "type_parameters"]
      else []) ++
    (if pr.isEmpty then [] else [(params c p (pr.headD default)).asF "parameters"]) ++
    (if headS ty == ":" then [(annot p ty).asF "return_type"] else
      if headS ty == "->" then [anon (ty.headD default),onSub p "type" (ty.drop 1) "return_type"] else []) ++
    (if body.isEmpty then [] else [onSub p "block" body "body"])
  node k (if k == "ERROR" then ns.map (·.asF "") else ns)

def signatureNode (p : Parser) (gs : List G) : N :=
  let (name,ty) := splitAtS gs ":"
  if name.isEmpty then skipN else
  node "property_signature" ([(idn (name.headD default) "property_identifier").asF "name"] ++
    ((name.drop 1).map anon) ++ [(annot p ty).asF "type"])

private def blockNode (c : Ctx) (p : Parser) (gs : List G) : N :=
  if gs.isEmpty then skipN else
  let h := (gs.headD default)
  let k := if ["rust","go","java","cs"].contains c.lang then "block" else if c.cc then "compound_statement" else "statement_block"
  let ns := (p "bodyList" h.inside).ns
  wrap k h (if c.lang == "go" && !ns.isEmpty then [node "statement_list" ns] else ns)

private def pySuite (p : Parser) (colon : G) (gs : List G) :=
  let n := node "block" (p "stmtList" gs).ns
  if gs.isEmpty then n.span colon.hi colon.hi else n

private def pythonCompound (c : Ctx) (p : Parser) (gs : List G) : N :=
  let h := (gs.headD default)
  let async := h.s == "async"
  let gs' := if async then gs.drop 1 else gs
  let kw := headS gs'
  let (hd,bdy) := splitAtS (gs'.drop 1) ":"
  if bdy.isEmpty then node "ERROR" (errorParts c p gs) else
  let initial := (if async then [anon h] else []) ++ [anon (gs'.headD default)]
  let suite := bdy.drop 1
  let (main,elseP) := suite.span (fun g => !(["elif","else","except","finally"].contains g.s && (point c.src g.lo).2 ≤ (point c.src h.lo).2))
  let bl := pySuite p (bdy.headD default) main
  let alt := if elseP.isEmpty then skipN else (p "stmt" elseP).asF (if kw == "try" then "" else "alternative")
  let cs := [anon (bdy.headD default),bl.asF (if kw == "if" || kw == "elif" then "consequence" else if kw == "except" || kw == "finally" then "" else "body"),alt]
  let k := match kw with
    | "def" => "function_definition" | "class" => "class_definition"
    | "else" | "elif" | "finally" | "except" => kw ++ "_clause" | _ => kw ++ "_statement"
  let header :=
    if kw == "def" || kw == "class" then
      let (name,pr) := splitAtS hd "("
      [onSub p "expr" name "name", if pr.isEmpty then skipN else
       if kw == "def" then (params c p (pr.headD default)).asF "parameters" else (arguments c p (pr.headD default)).asF "superclasses"] ++
       (if pr.length > 2 && (pr.getD (1) default).s == "->" then [anon (pr.getD (1) default), onSub p "type" (pr.drop 2) "return_type"] else [])
    else if kw == "for" then
      let (left,right) := splitAtS hd "in"
      [onSub p "bind" left "left",if right.isEmpty then skipN else anon (right.headD default),onSub p "expr" (right.drop 1) "right"]
    else if kw == "except" && hasS hd "as" then
      let (v,a) := splitAtS hd "as"
      [(node "as_pattern" [onSub p "expr" v,anon (a.headD default), (node "as_pattern_target" [onSub p "expr" (a.drop 1)]).asF "alias"]).asF "value"]
    else [onSub p "expr" hd (if ["if","elif","while"].contains kw then "condition" else "")]
  node k (initial ++ header ++ cs)

private def control (c : Ctx) (p : Parser) (gs : List G) : N :=
  let kw := (gs.headD default)
  if gs.length < 2 || (gs.getD (1) default).s != "(" then node "ERROR" (errorParts c p gs) else
  let par := (gs.getD (1) default)
  let (body,alt) := splitAtS (gs.drop 2) "else"
  let b := if body.isEmpty then node "empty_statement" [missing ";" par.hi] else p "stmt" body
  if kw.s == "for" then
    let ns := par.inside
    let inFor := hasS ns "in" || hasS ns "of"
    let hdr :=
      if inFor then
        let (left,right) := ns.span (fun g => !["in","of"].contains g.s)
        let decl := ["let","const","var"].contains (headS left)
        [if decl then (anon (left.headD default)).asF "kind" else skipN,
          onSub p "bind" (if decl then left.drop 1 else left) "left",(anon (right.headD default)).asF "operator",
          onSub p "expr" (right.drop 1) "right"]
      else
        let (i,rest) := splitAtS ns ";"
        let (cond,next) := splitAtS (rest.drop 1) ";"
        let decl := ["let","const","var"].contains (headS i) || i.isEmpty
        [if decl then onSub p "stmt" (i ++ rest.take 1) "initializer" else onSub p "expr" i "initializer",
         if decl || rest.isEmpty then skipN else (anon (rest.headD default)).asF "initializer",
         onSub p "expr" cond "condition",if next.isEmpty then skipN else (anon (next.headD default)).asF "condition",
         onSub p "expr" (next.drop 1) "increment"]
    node (if inFor then "for_in_statement" else "for_statement") ([anon kw] ++ ungrouped par hdr ++ [b.asF "body"])
  else
    let altNode := if alt.isEmpty then skipN else (node "else_clause" [anon (alt.headD default),onSub p "stmt" (alt.drop 1)]).asF "alternative"
    node (kw.s ++ "_statement") [anon kw,(groupExpr c p par).asF "condition",b.asF (if kw.s == "if" then "consequence" else "body"),altNode]

private def importSpec (p : Parser) (gs : List G) : N :=
  let (a,b) := splitAtS gs "as"
  node "import_specifier" ([onSub p "expr" a "name"] ++ (if b.isEmpty then [] else [anon (b.headD default),onSub p "expr" (b.drop 1) "alias"]))

private def importNode (p : Parser) (gs semi : List G) : N :=
  let (part,fr) := splitAtS (gs.drop 1) "from"
  let clause := separated (fun subgs =>
    if headS subgs == "{" then wrap "named_imports" (subgs.headD default) (separated (importSpec p) [","] (subgs.headD default).inside)
    else if headS subgs == "*" then node "namespace_import" ((subgs.take 2).map anon ++ [onSub p "expr" (subgs.drop 2)])
    else p "expr" subgs) [","] part
  node "import_statement" ([anon (gs.headD default)] ++
    (if fr.isEmpty then [onSub p "expr" part "source"] else [node "import_clause" clause,anon (fr.headD default),onSub p "expr" (fr.drop 1) "source"]) ++ semi.map anon)

private def pyImport (p : Parser) (gs : List G) : N :=
  let dotted := fun (ts : List G) => node "dotted_name" (ts.map fun g => if g.s == "." then anon g else idn g)
  let (moduleP,imp) := splitAtS gs "import"
  let isFrom := headS gs == "from"
  let ns := separated (fun xs =>
    let (orig,alias) := splitAtS xs "as"
    let n := if headS orig == "*" then node "wildcard_import" [anon (orig.headD default)] else dotted orig
    (if alias.isEmpty then n else node "aliased_import" [n.asF "name",anon (alias.headD default),onSub p "expr" (alias.drop 1) "alias"]).asF
      (if n.k == "wildcard_import" then "" else "name")) [","] (imp.drop 1)
  node (if isFrom then "import_from_statement" else "import_statement") (
    (if isFrom then [anon (gs.headD default), (dotted (moduleP.drop 1)).asF "module_name"] else []) ++
    (if imp.isEmpty then [] else [anon (imp.headD default)]) ++ ns)

private def tryNode (p : Parser) (gs : List G) : N :=
  let (handler,fin) := splitAtS (gs.drop 2) "finally"
  let (cap,body) := splitAtS (handler.drop 1) "{"
  let h := if headS handler == "catch" then
      (node "catch_clause" ([anon (handler.headD default)] ++ (if cap.isEmpty then [] else ungrouped (cap.headD default) [onSub p "bind" (cap.headD default).inside "parameter"]) ++
        [onSub p "block" body "body"])).asF "handler"
    else skipN
  node "try_statement" [anon (gs.headD default),onSub p "block" ((gs.drop 1).take 1) "body",h,
    if fin.isEmpty then skipN else (node "finally_clause" [anon (fin.headD default),onSub p "block" (fin.drop 1) "body"]).asF "finalizer"]

private def otherFun (c : Ctx) (p : Parser) (gs : List G) : N :=
  let (head,pr) := splitAtS gs "("
  let pars := params c p (pr.headD default)
  let (ty,b) := splitAtS (pr.drop 1) "{"
  let body := onSub p "block" b "body"
  let name := (idn (head.getLastD default)).asF "name"
  if c.lang == "go" then node "function_declaration" [anon (head.headD default),name,pars.asF "parameters",onSub p "type" ty "result",body]
  else if c.cc then
    node "function_definition" [onSub p "type" head.dropLast "type",
      (node "function_declarator" [name.asF "declarator",pars.asF "parameters"]).asF "declarator",body]
  else
    let (mods,h) := head.dropLast.span (fun g => ["public","private","protected","static","final","abstract","synchronized","native","default"].contains g.s)
    node "method_declaration" [if mods.isEmpty then skipN else node "modifiers" (mods.map anon),
      onSub p "type" h "type",name,pars.asF "parameters",body]

def statement (c : Ctx) (p : Parser) (all : List G) : N := Id.run do
  if all.isEmpty then return skipN
  let h := (all.headD default)
  let semi := if lastS all == ";" then all.reverse.take 1 else []
  let gs := if semi.isEmpty then all else all.dropLast
  let kw := h.s
  if gs.isEmpty then return node "empty_statement" [anon h]
  if gs.any (!·.closed) then
    let b := (gs.getLastD default)
    if c.js && kw == "if" && gs.length == 3 && (gs.getD (1) default).s == "(" && b.s == "{" && b.inside.isEmpty then
      return node "if_statement" [anon h,(p "expr" [(gs.getD (1) default)]).asF "condition",
        (node "expression_statement" [node "object" [anon b,missing "}" b.tok.hi]]).asF "consequence"]
    if c.js && b.s == "(" && !b.closed && lastS b.inside == ";" && gs.length > 1 && !hasS gs "=" then
      let body := separated (argument c p) [","] b.inside.dropLast
      let pos := (b.inside.dropLast.getLast?.map G.hi).getD b.tok.hi
      return node "expression_statement" [node "call_expression" [onSub p "expr" gs.dropLast "function",
        (node "arguments" ([anon b] ++ body ++ [missing ")" pos])).asF "arguments"],anon (b.inside.getLastD default)]
    if c.js && b.s == "(" && gs.length > 2 && hasS gs "." && !hasS gs "=" then
      return node "ERROR" ([onSub p "expr" gs.dropLast,anon b] ++ errorParts c p b.inside)
    return node "ERROR" (errorParts c p all)
  if isComment c kw then return scalar c h
  if c.lang == "go" && kw == "package" && gs.length == 2 then return node "package_clause" [anon h,idn (gs.getD 1 default) "package_identifier"]
  if c.js && gs.length == 1 && ["...","=","+","/","=>","&&","||","?","if","function","class","else","while","{"].contains kw then
    return node "ERROR" [anon h]
  if c.js && all.length >= 2 && isComment c (lastS all) then
    let b := p "stmt" all.dropLast
    return node b.k (b.ns ++ [scalar c (all.getLastD default)])
  if c.py && kw == "print" && gs.length == 2 && c.raw && (gs.getD (1) default).s == "(" then
    let g := (gs.getD (1) default)
    if (sub c.src g.lo g.hi).contains '$' && !hasS g.inside "=" then
      let n := groupExpr c p g
      let n := if g.inside.length == 1 && ((headS g.inside).toList.all (· == '$')) then n.asK "tuple" else n
      return node "print_statement" [anon h,n.asF "argument"]
  if c.py && kw == "@" then
    let (d,defn) := (gs.drop 1).span (fun g => !["@","def","class","async"].contains g.s)
    let dec := node "decorator" [anon h,onSub p "expr" d]
    let body := onSub p "stmt" defn
    if !defn.isEmpty then return node "decorated_definition" ([dec] ++ (if body.k == "decorated_definition" then body.ns else [body.asF "definition"]))
  if c.py && ["if","def","class","while","for","async","else","elif","with","try","except","finally"].contains kw then return pythonCompound c p gs
  if c.py && gs.length >= 2 && gs[1]?.any (strIs ":") && isId kw then
    let (ty,val) := splitAtS (gs.drop 2) "="
    return node "expression_statement" [node "assignment" ([onSub p "expr" [h] "left",anon (gs.getD 1 default),onSub p "type" ty "type"] ++
      (if val.isEmpty then [] else [anon (val.headD default),onSub p "expr" (val.drop 1) "right"]))]
  if c.py && ["from","import"].contains kw then return pyImport p gs
  if kw == "{" && h.group && c.js && gs.length == 1 && (!hasS h.inside ":" && !hasS h.inside ",") then return p "block" [h]
  if c.js && kw == "try" && headS (gs.drop 1) == "{" then return tryNode p gs
  if c.js && ["if","while","for"].contains kw then return control c p all
  if c.js && kw == "let" && headS (gs.drop 1) == "=" then
    if gs.length == 2 && !semi.isEmpty then return node "expression_statement" [idn h,node "ERROR" [anon (gs.getD (1) default)],anon (semi.headD default)]
    let a := p "expr" gs
    if a.k != "ERROR" then return node "expression_statement" ([a] ++ semi.map anon)
  if c.js && ["let","var","const"].contains kw && !(kw == "let" && gs.length == 1) then return declaration c p gs semi
  if kw == "let" && c.lang == "rust" then return declaration c p gs semi
  if c.lang == "java" && kw == "class" && lastS gs == "{" then
    let b := (gs.getLastD default)
    return node "class_declaration" [anon h,(idn (gs.getD (1) default)).asF "name",
      (wrap "class_body" b ((segments c b.inside).map (p "stmt"))).asF "body"]
  if (kw == "func" && c.lang == "go" || (c.cc || c.lang == "java") && gs.length >= 3 && isId kw && isId (gs.getD (1) default).s)
       && hasS gs "(" && lastS gs == "{" then return otherFun c p gs
  if (c.cc || c.lang == "java") && gs.length >= 2 && isId kw && isId (gs.getD (1) default).s &&
      !["return","throw","new","if","class","public"].contains kw && (gs.length == 2 || ["=",","].contains (gs.getD (2) default).s) then
    return declaration c p gs semi
  if (c.js && (kw == "function" || (kw == "async" && headS (gs.drop 1) == "function"))) || (kw == "fn" && c.lang == "rust") then
    let fn := functionNode c p gs
    return if fn.k == "function_expression" then node "expression_statement" ([fn] ++ semi.map anon) else fn
  if c.ts && kw == "type" && hasS gs "=" then
    let (a,b) := splitAtS (gs.drop 1) "="
    return node "type_alias_declaration" ([anon h,(idn (a.headD default) "type_identifier").asF "name",anon (b.headD default),onSub p "type" (b.drop 1) "value"] ++ semi.map anon)
  if (kw == "interface" || kw == "class") && c.js && lastS gs == "{" then
    let body := (gs.getLastD default)
    let iface := kw == "interface"
    let bodyK := if iface then "interface_body" else "class_body"
    let ns := if iface then separated (signatureNode p) [";",","] body.inside
              else (segments c body.inside).map (fun mem => (functionNode c p mem false true).asF (if c.ts then "" else "member"))
    let hd := (gs.drop 1).dropLast
    let (name,sup) := splitAtS hd "extends"
    let superN := if sup.isEmpty then skipN else node "class_heritage" [anon (sup.headD default),onSub p "expr" (sup.drop 1)]
    return node (kw ++ "_declaration")
      [anon h, if name.isEmpty then skipN else (idn (name.headD default) (if c.ts then "type_identifier" else "identifier")).asF "name",superN,(wrap bodyK body ns).asF "body"]
  if c.js && kw == "import" && headS (gs.drop 1) != "(" then return importNode p gs semi
  if c.js && kw == "export" then
    let deflt := headS (gs.drop 1) == "default"
    let inside := all.drop (if deflt then 2 else 1)
    let d := p "stmt" inside
    return node "export_statement" ([anon h] ++ (if deflt then [anon (gs.getD (1) default)] else []) ++
      (if d.k == "expression_statement" then [onSub p "expr" (if semi.isEmpty then inside else inside.dropLast) "value"] ++ semi.map anon else [d.asF "declaration"]))
  if ["return","throw","break","continue","debugger"].contains kw ||
      (c.py && ["pass","raise","assert","del","global","nonlocal"].contains kw) then
    let val := onSub p "expr" (gs.drop 1)
    return node (kw ++ "_statement") ([anon h,if c.lang == "go" && kw == "return" && gs.length > 1 then node "expression_list" [val] else val] ++ semi.map anon)
  if c.js && gs.length >= 2 && (gs.getD (1) default).s == ":" && isId kw then
    return node "labeled_statement" [(idn h "statement_identifier").asF "label",anon (gs.getD (1) default),onSub p "stmt" (all.drop 2) "body"]
  let e := p "expr" gs
  if c.js && !semi.isEmpty && gs.length >= 2 && ["+","-","*","/","&&","||","===","==","<",">"].contains (lastS gs) then
    let o := (gs.getLastD default)
    return node "expression_statement" ([node "binary_expression" [onSub p "expr" gs.dropLast "left",(anon o).asF "operator",(missing "identifier" o.hi true).asF "right"]] ++ semi.map anon)
  if c.js && gs.length > 1 && gs.all (fun g => ["!","~"].contains g.s) then return node "ERROR" (gs.map anon)
  if c.js && gs.length == 2 && kw == "??" && lastS gs == "?" then
    let endByte := (gs.getLastD default).hi
    let after := (sub c.src endByte c.src.utf8ByteSize).toList.head?
    let what := after.map (fun x => String.ofList [x]) |>.getD "\\0"
    return node "ERROR" [missing "identifier" h.lo true,anon h,leaf ("UNEXPECTED '" ++ what ++ "'") (gs.getLastD default).tok]
  if e.k == "ERROR" then return e
  if ["ruby","lua","swift","kotlin"].contains c.lang then return e
  if c.lang == "cs" then
    if semi.isEmpty && c.raw && kw.startsWith "$" then return node "ERROR" [e]
    return node "global_statement" [node "expression_statement" ([e] ++ (if semi.isEmpty then [missing ";" e.hi] else semi.map anon))]
  if c.lang == "cpp" && hasS gs "::" && e.k == "binary_expression" then
    return node "expression_statement" ([node "parameter_pack_expansion" [e.asF "pattern",missing "..." e.hi]] ++ semi.map anon)
  if ["short_var_declaration","print_statement"].contains e.k || c.lang == "go" && e.k == "assignment_statement" then return e
  if c.cc && c.lang == "c" && semi.isEmpty && gs.length == 2 && (gs.getD (1) default).s == "(" && (gs.getD (1) default).inside.length == 1 && isId (headS (gs.getD (1) default).inside) then
    let g := (gs.getD (1) default)
    return node "ERROR" [node "macro_type_specifier" ([(idn h).asF "name"] ++
      ungrouped g [(node "type_descriptor" [(idn (g.inside.headD default) "type_identifier").asF "type"]).asF "type"])]
  if c.lang == "rust" && e.k == "macro_invocation" && semi.isEmpty then return e
  if semi.isEmpty && (c.cc || c.lang == "java" || c.lang == "go" || c.lang == "rust") then
    if c.inBody && c.lang == "rust" then return e
    if c.inBody && c.lang == "go" then return node "expression_statement" [e]
    if c.lang == "rust" && hasS gs "." then return node "expression_statement" [e,missing ";" e.hi]
    if c.lang == "go" && e.k == "type_conversion_expression" then return node "expression_statement" [e]
    return node "ERROR" [e]
  return node "expression_statement" ([e] ++ semi.map anon)

def stmtNodes (c : Ctx) (p : Parser) (gs : List G) : List N :=
  (segments c gs).flatMap (fun xs =>
    let sep := (c.py || c.lang == "go") && lastS xs == ";" && xs.length > 1
    let s := if sep then xs.dropLast else xs
    let n := p "stmt" s
    let children :=
      if c.js && s.length == 2 && ["...","=","+","/","=>","&&","||"].contains (headS s) && lastS s == ";" then
        [node "ERROR" [anon (s.headD default)],p "stmt" (s.drop 1)]
      else if c.js && ["const","var"].contains (headS s) && (headS (s.drop 1) == ";" || headS (s.drop 1) == "=" && s.length > 2) then
        let k := if headS (s.drop 1) == ";" then 1 else 2
        [node "ERROR" ((s.take k).map anon),p "stmt" (s.drop k)]
      else if c.js && n.k == "ERROR" && s.length > 2 && isId (lastS s) && (s.dropLast.getLastD default).group && !["if","while","for","function"].contains (headS s) then
        [node "ERROR" [p "expr" s.dropLast],p "stmt" [(s.getLastD default)]]
      else if n.k == "ERROR" && s.length >= 2 && c.js && s.all (fun g => isId g.s) &&
          !["function","const","var","class","if","export","import","for","while","new"].contains (headS s) then
        [node "ERROR" (s.dropLast.map (scalar c)),p "stmt" [(s.getLastD default)]]
      else [n]
    if sep then children ++ [anon (xs.getLastD default)]
    else if c.lang == "go" && !c.inBody && !["ERROR","comment"].contains n.k then
      children ++ [if n.k == "expression_statement" then missing "source_file_token1" n.hi else N.mk "#goAuto" n.hi n.hi false "" []]
    else children)

def standard (c : Ctx) (p : Parser) (mode : String) (gs : List G) : N :=
  match mode with
  | "stmt" => statement c p gs
  | "stmtList" => node "statements" (stmtNodes c p gs)
  | "block" => blockNode c p gs
  | "fnExpr" => functionNode c p gs true
  | "type" => typeNode c p gs
  | "signature" => signatureNode p gs
  | "bind" => bindNode c p gs
  | _ => expression c p gs

end Ag.DebugStmt

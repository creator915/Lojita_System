import Std
import Ag.Types
import Ag.Syntax
import Ag.Markup
import Ag.Grammar
import Ag.DataTree
import Ag.YamlTree
import Ag.Formats
namespace Ag.Parse
open Ag.Syntax Ag.Grammar

def joined (n : N) := ["else","elif","except","finally","catch"].contains n.v

def compoundHead (n : N) :=
  ["function","async","class","interface","if","do","for","while","try","switch","namespace",
   "struct","impl","fn","func","public","export","static","protected","private","unsafe","pub"].contains n.v

def continuesLine (l : String) (prev curr : N) :=
  if l == "py" then prev.v == "\\"
  else
    ["=","=>","+","-","*","/","&&","||","??","!","~","?",":",".","?.",",","<",">","&","|","^","as","from","const","let","var"].contains prev.v ||
    ([".","?.","+","-","&&","||","??",",","|","&"].contains curr.v) ||
    (isJs l && (curr.group "(" || curr.group "[" || curr.k == "template_string")
      && !["return","break","continue"].contains prev.v)

def chunkAux (l : String) (f : N) (cur doneL : List N) : List N → List (List N)
  | [] => [cur.reverse]
  | n::ns =>
    let prev := cur.headD default
    let nestedPy := l == "py" && n.a.col > f.a.col
    let newRow := n.a.row > prev.b.row
    let lambdaPy := ["@","def","if","elif","else","for","while","try","with","except","finally","class","async","match","case"].contains f.v
    let compoundBr := prev.group "{" && (compoundHead f || f.group "{" || cur.any (·.group "(")) && n.v != ";" &&
         !joined n && ![".", "(",")",",","?.","=>"].contains n.v && !n.group "("
    let newStmt := !cur.isEmpty && !joined n && (
      prev.k.startsWith "preproc_" || n.k.startsWith "preproc_" ||
      (prev.v == ";" && !(nestedPy && lambdaPy)) ||
      (l != "py" && compoundBr) ||
      (newRow && !continuesLine l prev n && !(nestedPy && lambdaPy) &&
        !(l != "py" && n.group "{" && (compoundHead f || cur.any (·.group "("))) &&
        !(l == "py" && f.v == "@" && ["def","class","async","@"].contains n.v &&
           !cur.any (fun a => a.a.col == f.a.col && ["def","class","async"].contains a.v))))
    if newStmt then cur.reverse :: chunkAux l n [n] doneL ns
    else chunkAux l (if cur.isEmpty then n else f) (n::cur) doneL ns

def chunks (l : String) (xs : List N) : List (List N) :=
  if l == "rb" || l == "lua" then
    let (out,acc,_) := (Ag.Formats.lines xs).foldl (fun (st : List (List N) × List N × Nat) row =>
      let k := (row.headD default).v
      let opens := if l == "lua" then
        (row.any (·.v == "function") || ["do","if","for","while","repeat"].contains k) && !row.any (·.v == "end")
        else ["def","class","module","if","unless","while","until","begin","case","for"].contains k || row.any (·.v == "do")
      let level := if k == "end" || l == "lua" && k == "until" then st.2.2 - 1 else if opens then st.2.2+1 else st.2.2
      let cur := row.reverse ++ st.2.1
      if level == 0 then (cur.reverse :: st.1,[],level) else (st.1,cur,level)) ([],[],0)
    (if acc.isEmpty then out else acc.reverse :: out).reverse
  else (chunkAux l default [] [] xs).filter (!·.isEmpty)

def statements (r : Build) (l mode : String) (xs : List N) : List N :=
  (chunks l xs).flatMap fun c =>
    if ["py","go"].contains l && (c.getLastD default).v == ";" then
      maybeNode r mode c.dropLast ++ c.getLast?.toList
    else maybeNode r mode c

def block (r : Build) (l : String) (g : N) (classMode := false) : N :=
  let k := if classMode then
      (if l == "rs" then "declaration_list" else if isTypedJs l then "class_body" else "class_body") else blockKind l
  let body := statements r l (if classMode then "member" else "stmt") (inner g)
  let body := if l == "go" && !body.isEmpty then
    let stmts := node "statement_list" body
    let close := (g.cs.getLastD default).a
    if close.row > stmts.b.row && ((inner g).getLastD default).v != ";" then
      [.mk {stmts.d with b := ⟨close.byte - close.col,close.row,0⟩} stmts.cs]
    else [stmts]
    else body
  wrap k g body

def pyBlock (r : Build) (xs : List N) := node "block" (statements r "py" "stmt" xs)

def parseFn (r : Build) (l mode : String) (xs : List N) : N :=
  let (headArgs,rest) := upto (·.group "(") xs
  let sigKW := if isJs l then "function" else if l == "rs" then "fn" else if l == "go" then "func" else "fun"
  let (before,after) := if mode == "method" then (headArgs,[]) else upto (·.v == sigKW) headArgs
  let (fname,types) := upto (·.v == "<") (after.drop 1)
  let g := rest.headD default
  let (between,body) := upto (·.group "{") (rest.drop 1)
  let (isMethod,mods,sigPart,k) := if after.isEmpty then
      let nh := headArgs.getLastD default
      let ty := headArgs.dropLast
      let (md,rt) := ty.span (fun n => ["public","private","protected","static","async","abstract","final","get","set","synchronized","override"].contains n.v)
      let pre := if l == "java" && !md.isEmpty then [node "modifiers" (md.map N.anon)] else md.map N.anon
      let nameNode := if isJs l then nh.asKind "property_identifier" else nh
      (true,pre,(maybeNode r "type" rt ++ [nameNode]),
       if ["c","cpp"].contains l then "function_definition" else if l == "java" then
         (if rt.isEmpty then "constructor_declaration" else "method_declaration") else "method_definition")
    else
      let (star,idp) := fname.span (·.v == "*")
      (false,before.map (fun n => if n.v == "pub" then node "visibility_modifier" [n.anon] else n.anon),
       (after.take 1).map N.anon ++ star ++ idp,
       if mode == "funExpr" || (isJs l && idp.isEmpty) then (if star.isEmpty then "function_expression" else "generator_function")
       else if l == "rs" then "function_item" else if !star.isEmpty then "generator_function_declaration"
       else "function_declaration")
  let typars := if types.isEmpty then [] else
    let tg := node "@<" types
    [wrap "type_parameters" tg (sep r "typeParam" (inner tg))]
  let retInfo := if between.isEmpty then [] else if isTypedJs l then typeAnn r between
    else if ["->",":"].contains (between.headD default).v then [between.head!] ++ maybeNode r "type" (between.drop 1)
    else maybeNode r "type" between
  let blk := (body.take 1).map (fun b => block r l b)
  if isMethod && ["c","cpp"].contains l then
    let nameNode := headArgs.getLastD default
    let decl := node "function_declarator" [nameNode,params r l g]
    let ins := inner (body.headD default)
    if l == "cpp" && !ins.isEmpty && !(ins.any (fun n => n.v == ";" || n.group "{")) then
      node "declaration" (maybeNode r "type" headArgs.dropLast ++ [node "init_declarator"
        [decl,wrap "initializer_list" (body.headD default) (sep r "expr" ins)]])
    else node k (maybeNode r "type" headArgs.dropLast ++ [decl] ++ blk)
  else node k (mods ++ sigPart ++ typars ++ (if rest.isEmpty then [] else [params r l g]) ++ retInfo ++ blk)

def jsImport (r : Build) (l : String) (xs semi : List N) : N :=
  let h := xs.headD default
  let (clause,srcFrom) := upto (·.v == "from") (xs.drop 1)
  let specItem := fun (seg : List N) => [node "import_specifier" (seg.map (fun a => if a.v == "as" then a.anon else a))]
  let named := fun (g : N) => wrap "named_imports" g (pieces (·.v == ",") (fun x => if x.isEmpty then [] else specItem x) (inner g))
  let cs := if clause.head?.any (fun n => n.k == "string") then maybeNode r "expr" clause
    else if (clause.headD default).v == "*" then [node "import_clause" [node "namespace_import" (clause.map (fun n => if n.v == "as" then n.anon else n))]]
    else if clause.isEmpty then [] else [node "import_clause" (clause.map (fun n => if n.group "{" then named n else n))]
  if l == "go" then node "import_declaration" ([h.anon] ++
    (if clause.length == 1 && clause.head!.group "(" then [(wrap "import_spec_list" clause.head!
       ((chunks "go" (inner clause.head!)).map (node "import_spec")))] else [node "import_spec" clause]))
  else node "import_statement" ([h.anon] ++ cs ++ (srcFrom.take 1).map N.anon ++ maybeNode r "expr" (srcFrom.drop 1) ++ semi)

def pyImport (xs : List N) : N :=
  let aliased := fun (part : List N) =>
    let (ids,rt) := upto (·.v == "as") part
    if ids.isEmpty then [] else
      let name := node "dotted_name" ids
      if rt.isEmpty then [name] else [node "aliased_import" ([name, rt.head!.anon] ++ rt.drop 1)]
  let ls := fun (ys : List N) => pieces (·.v == ",") aliased ys
  let h := xs.headD default
  if h.v == "import" then node "import_statement" ([h.anon] ++ ls (xs.drop 1))
  else
    let (pkg,is) := upto (·.v == "import") (xs.drop 1)
    let ys := is.drop 1
    let names := if ys.length == 1 && ys.head!.group "(" then
      let (a,b,c) := edgeParts ys.head!
      a ++ ls b ++ c
      else ls ys
    node "import_from_statement" ([h.anon,node "dotted_name" pkg] ++ (is.take 1).map N.anon ++ names)

def pySuite (r : Build) (xs : List N) : N :=
  let (hd,tl) := upto (·.v == ":") xs
  let (mods,main) := hd.span (·.v == "async")
  let h := main.headD default
  let cond := main.drop 1
  let col := (xs.headD default).a.col
  let (body,alt) := upto (fun n => joined n && n.a.col == col) (tl.drop 1)
  let bodyNodes := (tl.take 1) ++ (if body.isEmpty then [] else [pyBlock r body])
  let alts := maybeNode r "stmt" alt
  let hargs := mods.map N.anon ++ [h.anon]
  let (k,exprs) := if h.v == "def" then
        let (ns,ps) := upto (·.group "(") cond
        let ty := ps.drop 1
        ("function_definition", ns ++ ((ps.take 1).map (params r "py")) ++ ty.take 1 ++ maybeNode r "type" (ty.drop 1))
      else if h.v == "class" then
        let (ns,base) := upto (·.group "(") cond
        ("class_definition", ns ++ (base.map (fun g => wrap "argument_list" g (sep r "arg" (inner g)))))
      else if h.v == "for" then
        let (ids,tail) := upto (·.v == "in") cond
        ("for_statement", maybeNode r "expr" ids ++ (tail.take 1).map N.anon ++ maybeNode r "expr" (tail.drop 1))
      else if h.v == "with" then
        ("with_statement",[node "with_clause" (sep r "withItem" cond)])
      else ((if ["elif","else","except","finally","case"].contains h.v then h.v++"_clause" else h.v++"_statement"),
            maybeNode r "expr" cond)
  node k (hargs ++ exprs ++ bodyNodes ++ alts)

def forHeader (r : Build) (l : String) (g : N) : String × List N :=
  let (op,ins,cl) := edgeParts g
  let (left,iOf) := upto (fun n => ["in","of",":"].contains n.v) ins
  if !iOf.isEmpty then
    let (kw,ids) := left.span (fun n => ["const","var","let"].contains n.v)
    ("for_in_statement",op ++ kw.map N.anon ++ maybeNode r "binding" ids ++ [iOf.head!.anon] ++ maybeNode r "expr" (iOf.drop 1) ++ cl)
  else
    let (ini,rest) := upto (·.v == ";") ins
    let iniN := if ["let","var","const"].contains (ini.headD default).v then
          maybeNode r "stmt" (ini ++ rest.take 1)
        else maybeNode r "expr" ini ++ rest.take 1
    let tail := sep r "expr" (rest.drop 1) ";"
    if l == "go" then ("for_statement", [node "for_clause" (iniN++tail)])
    else ("for_statement",op ++ iniN ++ tail ++ cl)

def control (r : Build) (l : String) (xs : List N) : N :=
  let h := xs.headD default
  let rest := xs.drop 1
  let (cond,after) := if (rest.headD default).group "(" then
     (rest.take 1,rest.drop 1) else upto (·.group "{") rest
  let (body,alt) := upto (·.v == "else") after
  let (k,cns) := if h.v == "for" && (cond.headD default).group "(" then forHeader r l cond.head!
    else (h.v ++ (if l == "rs" then "_expression" else "_statement"), maybeNode r "expr" cond)
  let bodyN := if (body.headD default).group "{" then [block r l body.head!] else maybeNode r "stmt" body
  let altN := if alt.isEmpty then [] else
    let e := [alt.head!.anon] ++ maybeNode r "stmt" (alt.drop 1)
    if isJs l then [node "else_clause" e] else e
  node k ([h.anon] ++ cns ++ bodyN ++ altN)

def tryCatch (r : Build) (l : String) (xs : List N) : N :=
  let h := xs.headD default
  let body := xs[1]?
  let (mid,fin) := upto (·.v == "finally") (xs.drop 2)
  let catchNs := if mid.isEmpty then [] else
    let g := mid[1]?.filter (·.group "(")
    let args := g.toList.flatMap (fun a => let (op,ins,cl) := edgeParts a; op ++ maybeNode r "binding" ins ++ cl)
    let blk := (mid.getLast?.filter (·.group "{")).toList.map (block r l ·)
    [node "catch_clause" ([mid.head!.anon] ++ args ++ blk)]
  let fini := if fin.isEmpty then [] else [node "finally_clause" ([fin.head!.anon] ++ (fin.drop 1).map (block r l ·))]
  node "try_statement" ([h.anon] ++ body.toList.map (block r l ·) ++ catchNs ++ fini)

def classDecl (r : Build) (l : String) (xs : List N) : N :=
  let (before,body) := upto (·.group "{") xs
  let (md,main) := upto (fun n => ["class","interface","struct","enum","trait","impl"].contains n.v) before
  let h := main.headD default
  let idn := main[1]?.toList.map (fun n => if isTypedJs l || l == "rs" then typeAtom l n else n)
  let ext := main.drop 2
  let extN := if ext.isEmpty then [] else if isJs l then [node "class_heritage" ([ext.head!.anon] ++ maybeNode r "expr" (ext.drop 1))]
    else (ext.take 1).map N.anon ++ maybeNode r "type" (ext.drop 1)
  let blk := (body.take 1).map fun g =>
    if h.v == "interface" && isTypedJs l then wrap "interface_body" g
      (pieces (fun n => [";",","].contains n.v) (maybeNode r "typeProp") (inner g))
    else block r l g true
  node (h.v ++ (if l == "rs" then "_item" else "_declaration")) (md.map N.anon ++ [h.anon] ++ idn ++ extN ++ blk)

def declarations (r : Build) (l : String) (h : N) (body semi : List N) : N :=
  if l == "rs" then
    let (mods,left) := body.span (·.v == "mut")
    let (lhs,rhs) := upto (·.v == "=") left
    let (ids,ty) := upto (·.v == ":") lhs
    node "let_declaration" ([h.anon] ++ mods.map (·.asKind "mutable_specifier") ++
      maybeNode r "binding" ids ++ ty.take 1 ++ maybeNode r "type" (ty.drop 1) ++ rhs.take 1 ++ maybeNode r "expr" (rhs.drop 1) ++ semi)
  else if l == "go" then
    let (lhs,rhs) := upto (·.v == "=") body
    node (h.v++"_declaration") [h.anon,node (h.v++"_spec")
      (lhs.take 1 ++ maybeNode r "type" (lhs.drop 1) ++ rhs.take 1 ++ (if rhs.length > 1 then
        [node "expression_list" (sep r "expr" (rhs.drop 1))] else []))]
  else node (if h.v == "var" then "variable_declaration" else "lexical_declaration")
    ([h.anon] ++ sep r "declarator" body ++ semi)

def parseStmt (r : Build) (l mode : String) (all : List N) : N :=
  let h := all.headD default
  let z := all.getLastD default
  let (xs,semi) := if z.v == ";" then (all.dropLast,[z]) else (all,[])
  let rest := xs.drop 1
  let key := h.v
  let hs := (xs.take 4).map N.v
  if xs.isEmpty then node "empty_statement" semi
  else if h.k.startsWith "preproc_" then h
  else if l == "lua" && (key == "function" || hs.take 2 == ["local","function"]) then
    let (hdr,tail_) := upto (·.group "(") rest
    let arg := tail_.headD default
    let isLocal := key == "local"
    let name := if isLocal then hdr.drop 1 else hdr
    let code := tail_.drop 1
    let endNode := if (code.getLastD default).v == "end" then (code.getLast?.toList.map N.anon) else []
    let body := statements r l mode (if endNode.isEmpty then code else code.dropLast)
    node "function_declaration" ([h.anon] ++ (if isLocal then (hdr.take 1).map N.anon else []) ++
      name ++ [wrap "parameters" arg (sep r "binding" (inner arg))] ++
      (if body.isEmpty then [] else [node "block" body]) ++ endNode)
  else if l == "rb" && ["def","class","module"].contains key then
    let (hdr,after) := upto (fun n => n.a.row > h.a.row || n.v == ";") rest
    let ends := if (after.getLastD default).v == "end" then after.getLast?.toList else []
    let body := (if ends.isEmpty then after else after.dropLast).dropWhile (·.v == ";")
    let headN := (hdr.take 1).map (styLeaf l) ++ ((hdr.drop 1).map fun n =>
         if n.group "(" then params r l n else styLeaf l n)
    node (if key == "def" then "method" else key) ([h.anon] ++ headN ++ (if body.isEmpty then [] else
      [node "body_statement" (statements r l "stmt" body)]) ++ ends.map N.anon)
  else if l == "rb" && key == "return" then node "return" ([h.anon] ++
    (if rest.isEmpty then [] else [node "argument_list" (sep r "expr" rest)]))
  else if l == "py" && key == "@" then
    let (dec,tl) := upto (fun n => n.a.row > h.a.row) rest
    let restN := (maybeNode r "stmt" tl).flatMap (fun n => if n.k == "decorated_definition" then n.cs else [n])
    node "decorated_definition" ([node "decorator" ([h] ++ maybeNode r "expr" dec)] ++ restN)
  else if l == "py" && ["def","class","if","elif","else","for","while","with","try","except","finally","async","match","case"].contains key then
    pySuite r xs
  else if key == "export" && isJs l then
    let (mods,body) := rest.span (·.v == "default")
    node "export_statement" ([h.anon] ++ mods.map N.anon ++ maybeNode r "stmt" (body ++ semi))
  else if (isJs l && ["async","function"].contains key && (hs.take 2).contains "function") ||
      (l == "rs" && ["pub","async","unsafe","fn","const"].contains key && hs.contains "fn") ||
      (l == "go" && key == "func") || (l == "kt" && hs.contains "fun") then
    parseFn r l mode xs
  else if hs.any (fun s => ["class","interface","enum","struct","impl","trait"].contains s) && xs.any (·.group "{") then
    classDecl r l xs
  else if ["if","while","for","switch"].contains key then control r l all
  else if key == "try" && xs[1]?.any (·.group "{") then tryCatch r l xs
  else if xs.length == 1 && h.group "{" then
    if ["json","json5"].contains l then r "expr" xs
    else if ["py","rb"].contains l || isJs l && (inner h).any (·.v == ":") && !(inner h).any (·.v == ";") then
      if l == "rb" then r "expr" xs else node "expression_statement" ([r "expr" xs] ++ semi)
    else block r l h
  else if ["import","from"].contains key && l == "py" then pyImport xs
  else if key == "import" && !rest.head?.any (·.group "(") then jsImport r l xs semi
  else if key == "package" && l == "go" then node "package_clause" ([h.anon] ++ rest.map (·.asKind "package_identifier"))
  else if key == "use" && l == "rs" then node "use_declaration" ([h.anon] ++ maybeNode r "expr" rest ++ semi)
  else if l == "c" && semi.isEmpty && xs.length == 2 && h.k == "identifier" && xs[1]!.group "(" &&
      (inner xs[1]!).length == 1 && ((inner xs[1]!).headD default).k == "identifier" then
    let g := xs[1]!
    let (op,ins,cl) := edgeParts g
    node "ERROR" [node "macro_type_specifier" ([h] ++ op ++ [node "type_descriptor" [typeAtom l ins.head!]] ++ cl)]
  else if key == "type" && isTypedJs l then
    let (decl,rhs) := upto (·.v == "=") rest
    node "type_alias_declaration" ([h.anon] ++ maybeNode r "type" decl ++ rhs.take 1 ++ maybeNode r "type" (rhs.drop 1) ++ semi)
  else if ["var","let","const","val"].contains key && (isJs l || ["go","rs","kt"].contains l) then
    declarations r l h rest semi
  else if ["return","yield","throw","break","continue","pass","debugger","raise","assert","del","global","nonlocal"].contains key then
    let k := if l == "rs" then key++"_expression" else key++"_statement"
    let base := [h.anon] ++ maybeNode r "expr" rest
    if l == "rs" && !semi.isEmpty then node "expression_statement" ([node k base] ++ semi)
    else node k (base ++ semi)
  else if xs.any (·.group "(") && z.group "{" && (mode == "member" || ["java","c","cpp","cs"].contains l) then
    parseFn r l "method" xs
  else if l == "go" && xs.any (fun n => isAssign n.v) then
    let (a,b) := upto (fun n => isAssign n.v) xs
    node (if b.head!.v == ":=" then "short_var_declaration" else "assignment_statement")
      [node "expression_list" (sep r "expr" a),b.head!,node "expression_list" (sep r "expr" (b.drop 1))]
  else if ["java","cs","c","cpp"].contains l && h.k == "identifier" &&
      (rest.head?.any (·.k == "identifier") ||
       ["c","cpp"].contains l && primitive l key && rest.head?.any (fun n => ["*","&"].contains n.v)) &&
      !["new","delete","sizeof","instanceof"].contains key then
    node (if l == "java" then (if mode == "member" then "field_declaration" else "local_variable_declaration") else "declaration")
      ([typeAtom l h] ++ sep r "declarator" rest ++ semi)
  else if mode == "member" && isJs l then
    let (ids,rhs) := upto (·.v == "=") xs
    let (name,ty) := upto (·.v == ":") ids
    node (if isTypedJs l then "public_field_definition" else "field_definition")
      (name.map (propName l) ++ typeAnn r ty ++ rhs.take 1 ++ maybeNode r "expr" (rhs.drop 1) ++ semi)
  else if ["json","json5","rb","lua"].contains l || l == "rs" && semi.isEmpty then r "expr" xs
  else node "expression_statement" (maybeNode r "expr" xs ++ semi)

def parseAux (fuel : Nat) (l mode : String) (xs : List N) : N :=
  match fuel with
  | 0 => if xs.length == 1 then xs.head! else node "ERROR" xs
  | m+1 =>
    let r := parseAux m l
    match mode with
    | "expr" => parseExpr r l xs
    | "type" => parseType r l xs
    | "arg" => parseArg r l xs
    | "prop" | "typeProp" | "patProp" => parseProp r l mode xs
    | "method" | "funExpr" => parseFn r l mode xs
    | "param" => parseParam r l xs
    | "binding" => binding r l xs
    | "declarator" => vars r l xs
    | "block" => block r l (xs.headD default)
    | "token" =>
      let h := xs.headD default
      if h.k.startsWith "@" then wrap "token_tree" h ((inner h).map (fun n => r "token" [n])) else r "expr" xs
    | "withItem" =>
      let (a,b) := upto (·.v == "as") xs
      if b.isEmpty then node "with_item" (maybeNode r "expr" xs)
      else node "with_item" [node "as_pattern" (maybeNode r "expr" a ++ [b.head!.anon] ++
           [node "as_pattern_target" (maybeNode r "expr" (b.drop 1))])]
    | "typeParam" => node "type_parameter" (xs.map (typeAtom l))
    | _ => parseStmt r l mode xs

def rootKind (l : String) :=
  if isJs l || ["java","rb","bash"].contains l then "program"
  else if l == "lua" then "chunk"
  else if l == "cs" then "compilation_unit"
  else if l == "yaml" then "stream" else if l == "css" then "stylesheet"
  else if l == "py" then "module"
  else if ["c","cpp"].contains l then "translation_unit"
  else if ["json","json5","html","xml"].contains l then "document"
  else "source_file"

def isExtra (n : N) := n.k.endsWith "comment" || n.k == "hash_bang_line"

def adorn (fuel : Nat) (n : N) (extras : List N) : N :=
  if extras.isEmpty then n else
  match fuel with
  | 0 => n
  | d+1 =>
    let (acc,rem) := n.cs.foldl (fun (st : List N × List N) c =>
      let (before,r) := st.2.span (fun x => x.a.byte < c.a.byte)
      let (inside,r) := r.span (fun x => x.b.byte <= c.b.byte)
      (adorn d c inside :: (before.reverse ++ st.1),r)) ([],extras)
    .mk n.d (acc.reverse ++ rem)

def goAtEof (n : N) (p : Pos) : N :=
  if n.k != "expression_statement" || n.b.row != p.row then n else
  match n.cs with
  | [expr] =>
    match expr.cs with
    | [f,args] =>
      if expr.k == "call_expression" && f.k == "selector_expression" && f.cs.length == 3 &&
          (f.cs.headD default).k == "identifier" && ((inner args).filter N.named).length == 1 then
        let q := node "qualified_type" [(f.cs.headD default).asKind "package_identifier",
          f.cs[1]!, f.cs[2]!.asKind "type_identifier"]
        node "expression_statement" [node "type_conversion_expression" (q :: args.cs)]
      else n
    | _ => n
  | _ => n

def syntaxTree (lang s : String) : N :=
  let l := language lang
  if l == "yaml" then Ag.YamlTree.tree s else
  if l == "json" then Ag.DataTree.json s else
  if l == "html" then Ag.Markup.htmlTree s else
  let ts := Ag.Markup.codeLex l s
  let (ext,code) := ts.partition isExtra
  let p := move {} s.toList
  let budget := ts.length * 6 + 32
  let grouped := groupTokens code
  let kids := if l == "css" then Ag.Formats.cssRules budget s.toUTF8 grouped
    else if l == "bash" then Ag.Formats.shellCmds budget s.toUTF8 grouped
    else statements (parseAux budget l) l "stmt" grouped
  let kids := if l == "go" && !kids.isEmpty then kids.dropLast ++ [goAtEof kids.getLast! p] else kids
  let root : N := .mk { k := rootKind l, a := (ts.head?.map N.a).getD p, b := p } kids
  adorn budget root ext

end Ag.Parse

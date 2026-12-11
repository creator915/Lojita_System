import Srgn.Types
import Srgn.LangLex
import Srgn.LangModel
namespace Srgn.LangTs

open Srgn.Types Srgn.LangLex Srgn.LangModel

def continuation (w : String) := ["=","=>","as",":","+","-","&&","||","??","?",",",".","|","&","<","from"].contains w

def lastStmt (g : Grid) (i : Nat) : Nat := Id.run do
  let mut p := i
  let mut z := i
  for _ in [i:g.n] do
    if p ≥ g.n || closing (g.v p) then break
    if p > i && (g.note p || (!g.sameLine z p && !continuation (g.v z) && ![".", "?.","|","&","from"].contains (g.v p))) then break
    if g.v p == ";" then return p
    z := min (g.n-1) (g.after p-1)
    p := z+1
  return z

def angleEnd (g : Grid) (i hi : Nat) : Nat := Id.run do
  let mut d := 0
  let mut p := i
  for _ in [i:hi] do
    if p ≥ hi then break
    if g.v p == "<" then d := d+1
    if g.v p == ">" then
      d := d-1
      if d == 0 then return p
    p := g.after p
  return hi

def fnBody (g : Grid) (a : Nat) :=
  let b := g.findVal a g.n ["{",";","}","=>"]
  if g.v b == "{" && g.v (g.after b) == "{" then g.after b else b

def funNodes (g : Grid) (i : Nat) : Nodes := Id.run do
  let start := if g.pv i == "async" then i-1 else i
  let generator := g.v (i+1) == "*"
  let n := if generator then i+2 else i+1
  let named := g.word n
  let h := if named then n+1 else n
  let p := if g.v h == "<" then angleEnd g h g.n + 1 else h
  if g.v p != "(" || g.mate p ≥ g.n then return #[]
  let b := fnBody g (g.after p)
  let z := if g.v b == "{" then g.mate b else b
  let expr := !named || ["=",":",",","(","return","=>"].contains (g.pv start)
  let ty := if generator then (if expr then "generator_function" else "generator_function_declaration")
            else if expr then "function_expression" else if g.v b == ";" then "function_signature" else "function_declaration"
  let ps := g.cover p (g.mate p)
  let mut fs := [("parameters",ps)]
  let mut ns := #[node ps "formal_parameters"]
  if named then fs := ("name",g.sp n) :: fs
  if p > h then
    let st := g.cover h (p-1)
    ns := ns.push (node st "type_parameters" ["type-params"])
    fs := ("type_parameters",st) :: fs
  if g.v (g.after p) == ":" then
    let st := g.cover (g.after p) (b-1)
    fs := ("return_type",st) :: fs
    ns := ns.push (node st "type_annotation")
  if g.v b == "{" then
    let body := g.cover b z
    fs := ("body",body) :: fs
    ns := ns.push (node body "statement_block")
  return ns.push (node (g.cover start z) ty ["function",if i == start then "sync-function" else "async-function"] (g.v n) fs)

def modifier (w : String) := ["static","public","private","protected","override","abstract","async","readonly","get","set","*"].contains w

def classMembers (g : Grid) (b e : Nat) : Nodes := Id.run do
  let mut ns := #[]
  let mut i := b+1
  for _ in [i:e] do
    i := g.nextCode i
    if i ≥ e then break
    let n := g.seek i e (fun k => !modifier (g.v k))
    let op := n+1
    let p := if g.v op == "<" then angleEnd g op e + 1 else op
    if g.v p == "(" && g.mate p < e then
      let h := fnBody g (g.after p)
      let body := g.v h == "{"
      let z := if body then g.mate h else h
      if z ≥ e then break
      let name := g.v n
      let ps := g.cover p (g.mate p)
      let mut fs := [("name",g.sp n),("parameters",ps)]
      if p > op then
        ns := ns.push (node (g.cover op (p-1)) "type_parameters" ["type-params"])
        fs := ("type_parameters",g.cover op (p-1)) :: fs
      if body then
        fs := ("body",g.cover h z) :: fs
        ns := ns.push (node (g.cover h z) "statement_block")
      ns := ns.push (node ps "formal_parameters")
      ns := ns.push (node (g.sp n) "property_identifier")
      ns := ns.push (node (g.cover i z) (if body then "method_definition" else "method_signature")
        ((if body then ["method"] else []) ++ (if name == "constructor" then ["constructor"] else [])) name fs)
      i := z+1
    else
      i := max (i+1) (lastStmt g i + 1)
  return ns

def imports (g : Grid) (i : Nat) : Nodes := Id.run do
  let dyn := g.v (i+1) == "("
  let n := if dyn then i+2 else if g.k (i+1) == "str" then i+1 else
    g.seek (i+1) g.n (fun j => g.v j == "from" || g.v j == ";" || g.v j == "import") + 1
  if g.k n != "str" then return #[]
  let mut ns := #[]
  let t := g.t n
  for s in t.parts do ns := ns.push (node s "" ["imports"])
  if dyn then return ns ++ addCall g i i (i+1) "call_expression" "arguments"
  let z := lastStmt g n
  ns := ns.push (node (g.cover i z) "import_statement" [] "" [("source",g.sp n)])
  let b := g.findVal (i+1) n ["{"]
  if b < n then
    ns := ns.push (node (g.cover b (g.mate b)) "named_imports")
    let mut j := b+1
    for _ in [j:g.mate b] do
      if j ≥ g.mate b then break
      let sep := g.findVal j (g.mate b) [","]
      ns := ns.push (node (g.cover j (sep-1)) "import_specifier" [] (g.v j) ([("name",g.sp j)] ++
        (if g.v (j+1) == "as" then [("alias",g.sp (j+2))] else [])))
      j := sep+1
  return ns

def parse (g : Grid) : Nodes := Id.run do
  let mut ns := #[]
  for i in [0:g.n] do
    let w := g.v i
    if w == "import" then ns := ns ++ imports g i
    if w == "function" then ns := ns ++ funNodes g i
    if ["class","enum","interface","namespace","module"].contains w then
      let b := g.findVal (i+1) g.n ["{",";","}"]
      if g.v b == "{" then
        let z := g.mate b
        let ty := if ["namespace","module"].contains w then "internal_module" else w ++ "_declaration"
        let st := if g.pv i == "abstract" then i-1 else i
        let n := i+1
        let mut fs := [("body",g.cover b z),("name",g.sp n)]
        if g.v (n+1) == "<" then
          let a := g.cover (n+1) (angleEnd g (n+1) b)
          ns := ns.push (node a "type_parameters" ["type-params"])
          fs := ("type_parameters",a) :: fs
        ns := ns.push (node (g.cover st z) ty [if w == "module" then "namespace" else w] (g.v n) fs)
        ns := ns.push (node (g.cover b z) (if w == "namespace" then "statement_block" else w ++ "_body"))
        if w == "class" then ns := ns ++ classMembers g b z
    if ["const","var","let"].contains w && (!["as",".","?."].contains (g.pv i)) then
      let z := lastStmt g i
      ns := ns.push (node (g.cover i z) (if w == "var" then "variable_declaration" else "lexical_declaration") ["var-decl",w])
      let e := if g.v z == ";" then z else z+1
      let mut n := i+1
      for _ in [n:e] do
        if n ≥ e then break
        let sep := g.findVal n e [","]
        let eqAt := g.findVal n sep ["="]
        let fs := [("name",g.cover n (g.after n-1))] ++ (if eqAt < sep then [("value",g.cover (eqAt+1) (sep-1))] else [])
        ns := ns.push (node (g.cover n (sep-1)) "variable_declarator" [] (g.v n) fs)
        n := sep+1
    if w == "type" && g.word (i+1) && !["import","{"].contains (g.pv i) then
      let z := lastStmt g i
      let eqAt := g.findVal (i+2) (z+1) ["="]
      if eqAt ≤ z then
        let fs := [("name",g.sp (i+1)),("value",g.cover (eqAt+1) (if g.v z == ";" then z-1 else z))]
        ns := ns.push (node (g.cover i z) "type_alias_declaration" ["type-alias"] (g.v (i+1)) fs)
        if g.v (i+2) == "<" then ns := ns.push (node (g.cover (i+2) (angleEnd g (i+2) eqAt)) "type_parameters" ["type-params"])
    if w == "try" && g.v (i+1) == "{" then
      let mut z := g.mate (i+1)
      if g.v (g.nextCode (z+1)) == "catch" then
        let k := g.nextCode (z+1)
        let b := if g.v (k+1) == "(" then g.after (k+1) else k+1
        if g.v b == "{" then
          z := g.mate b
          ns := ns.push (node (g.cover k z) "catch_clause" [] "" [("body",g.cover b z)])
      if g.v (g.nextCode (z+1)) == "finally" then
        let k := g.nextCode (z+1)
        if g.v (k+1) == "{" then
          z := g.mate (k+1)
          ns := ns.push (node (g.cover k z) "finally_clause")
      ns := ns.push (node (g.cover i z) "try_statement" ["try-catch"])
    if w == "export" then
      let h := g.seek (i+1) g.n fun j => !["default","declare","async","abstract"].contains (g.v j)
      let z := if ["function","class","interface","enum","namespace"].contains (g.v h) then g.bodyClose (h+1) else lastStmt g i
      ns := ns.push (node (g.cover i z) "export_statement" ["export"] "" [("declaration",g.cover (i+1) z)])
    if w == "=>" && i > 0 then
      let p := g.before (i-1)
      let start := if g.pv p == "async" then p-1 else p
      let b := i+1
      let z := if g.v b == "{" then g.mate b else
        g.seek b (lastStmt g b + 1) (fun k => closing (g.v k) || [";",","].contains (g.v k))-1
      ns := ns.push (node (g.cover start z) "arrow_function" [] "" [("body",g.cover b z),
        (if p+1 == i then "parameter" else "parameters",g.cover p (i-1))])
    if g.word i && !isKey "typescript" w && g.v (i+1) == "(" && g.pv i != "function" && g.v (g.after (i+1)) != "{" then
      let a := if [".","?."].contains (g.pv i) && i ≥ 2 then i-2 else i
      ns := ns ++ addCall g a i (i+1) "call_expression" "arguments"
    if [".","?."].contains (g.pv i) && i ≥ 2 && g.word i then
      ns := ns.push (node (g.cover (i-2) i) "member_expression" [] w [("object",g.sp (i-2)),("property",g.sp i)])
    if w == "return" then ns := ns.push (node (g.cover i (lastStmt g i)) "return_statement")
  return ns

end Srgn.LangTs

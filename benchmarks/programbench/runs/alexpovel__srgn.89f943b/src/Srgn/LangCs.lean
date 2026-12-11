import Srgn.Types
import Srgn.LangLex
import Srgn.LangModel
namespace Srgn.LangCs

open Srgn.Types Srgn.LangLex Srgn.LangModel

def modif (w : String) :=
  ["public","internal","private","protected","readonly","sealed","static","abstract","extern","async","partial",
   "new","virtual","override","unsafe","ref","volatile","const","required","file"].contains w

def beforeMods (g : Grid) (i : Nat) : Nat := Id.run do
  let mut p := i
  for _ in [0:i] do
    if p == 0 then break
    if modif (g.pv p) then p := p-1
    else if g.pv p == "]" && g.mate (p-1) < p then p := g.mate (p-1)
    else break
  return p

def skipMods (g : Grid) (i hi : Nat) : Nat := Id.run do
  let mut j := i
  for _ in [i:hi] do
    if j ≥ hi then break
    if g.note j || modif (g.v j) then j := j+1
    else if g.v j == "[" then j := g.after j
    else break
  return j

def attrs (g : Grid) (b : Nat) : Nodes := Id.run do
  let z := g.mate b
  let mut ns := #[node (g.cover b z) "attribute_list"]
  let mut j := (if g.v (b+2) == ":" then b+3 else b+1)
  for _ in [j:z] do
    if j ≥ z then break
    let sep := g.findVal j z [","]
    let op := g.findVal j sep ["("]
    if j < op then
      let name := g.cover j (op-1)
      ns := ns.push (node (g.cover j (sep-1)) "attribute" [] (g.text name) [("name",name)])
      ns := ns.push (node name "" ["attribute"] (g.text name))
    j := sep+1
  return ns

def variableNodes (g : Grid) (t n e : Nat) : Nodes := Id.run do
  let mut ns := #[node (g.cover t e) "variable_declaration" ["variable-declaration"] (g.v n) [("type",g.cover t (n-1))]]
  let mut j := n
  for _ in [n:e+1] do
    if j > e then break
    let sep := g.findVal j (e+1) [","]
    ns := ns.push (node (g.cover j (sep-1)) "variable_declarator" [] (g.v j) [("name",g.sp j)])
    j := sep+1
  return ns

def members (g : Grid) (b e : Nat) (owner : String) : Nodes := Id.run do
  let mut ns := #[]
  let mut i := b+1
  for _ in [i:e] do
    i := g.nextCode i
    if i ≥ e then break
    let t := skipMods g i e
    let h := g.findVal t e ["{",";","=>","="]
    if h ≥ e then break
    let block := g.v h == "{"
    let arrow := g.v h == "=>"
    let z := if block then min e (g.mate h) else g.findVal h e [";"]
    let nestedTy := ["class","struct","enum","interface","record","delegate"].contains (g.v t)
    if !nestedTy && t < h then
      let p := g.findVal t h ["("]
      if p < h then
        let n := if g.pv p == ">" then
          (g.seekBack t (p-1) (fun k => g.v k == "<")).getD p - 1 else p-1
        let name := g.v n
        let dtor := g.pv n == "~"
        let tag := if dtor then "destructor" else if name == owner then "constructor" else "method"
        let ps := g.cover p (g.mate p)
        let mut fs := [("name",g.sp n),("parameters",ps)]
        if t < n && !dtor then fs := ("returns",g.cover t (n-1)) :: fs
        if block || arrow then fs := ("body",g.cover h (if block then z else z-1)) :: fs
        ns := ns.push (node (g.cover i z) (tag ++ "_declaration") [tag] name fs)
        ns := ns.push (node ps "parameter_list")
        if block then ns := ns.push (node (g.cover h z) "block")
      else if block || arrow then
        let n := h-1
        let extra := if block && g.v (z+1) == "=" then g.findVal (z+2) e [";"] else z
        ns := ns.push (node (g.cover i extra) "property_declaration" ["property"] (g.v n)
          [("name",g.sp n),("type",g.cover t (n-1)),(if block then "accessors" else "value",g.cover h z)])
        if block then ns := ns.push (node (g.cover h z) "accessor_list")
        if extra > z then
          i := extra+1
          continue
      else
        let n := g.findVal t h [","]-1
        ns := ns.push (node (g.cover i z) "field_declaration" ["field"] (g.v n))
        ns := ns ++ variableNodes g t n (z-1)
    i := max (i+1) (z+1)
  return ns

def parse (g : Grid) : Nodes := Id.run do
  let mut ns := #[]
  let mut typeBodies := #[]
  for i in [0:g.n] do
    let w := g.v i
    if ["struct","class","enum","interface","record","namespace"].contains w && g.word (i+1) then
      let n := i+1
      let b := g.findVal (n+1) g.n ["{",";","}"]
      if g.v b == "{" && g.mate b < g.n then
        let z := g.mate b
        let start := beforeMods g i
        let s := g.cover b z
        ns := ns.push (node (g.cover start z) (w ++ "_declaration") [w] (g.v n) [("name",g.sp n),("body",s)])
        ns := ns.push (node s (if w == "enum" then "enum_member_declaration_list" else "declaration_list"))
        if ["struct","class","interface","record"].contains w then
          typeBodies := typeBodies.push b
          ns := ns ++ members g b z (g.v n)
    if w == "[" && g.mate i < g.n &&
        (i == 0 || ["}","{",";","]","(","return",","].contains (g.pv i) || g.note (i-1) || g.firstOnLine i) && g.word (i+1) then
      ns := ns ++ attrs g i
    if w == "using" && g.v (i+1) != "(" && g.v (i+1) != "var" then
      let z := g.findVal (i+1) g.n [";","{","}"]
      if g.v z == ";" then
        let eqAt := g.findVal (i+1) z ["="]
        let n := if eqAt < z then eqAt+1 else if g.v (i+1) == "static" then i+2 else i+1
        let path := g.cover n (z-1)
        ns := ns.push (node (g.cover (if g.pv i == "global" then i-1 else i) z) "using_directive" [] "" [("name",path)])
        ns := ns.push (node path (if n+1 < z then "qualified_name" else "identifier") ["usings"])
    if w == ";" && g.par i < g.n && !typeBodies.contains (g.par i) then
      let b := (g.seekBack (g.par i+1) i (fun k => [";","{"].contains (g.v k))).map (·+1)
      let t := g.nextCode (b.getD (g.par i+1))
      let n := g.findVal t i ["=",","]-1
      if t < n && g.word t && g.word n && !["return","throw","using","await","case","break","goto","new"].contains (g.v t) then
        ns := ns ++ variableNodes g t n (i-1)
        ns := ns.push (node (g.cover t i) "local_declaration_statement")
    if w == "return" then ns := ns.push (node (g.cover i (g.stmtEnd i false)) "return_statement")
    if g.word i && !isKey "csharp" w && g.v (i+1) == "(" && g.mate (i+1) < g.n &&
        !["{","=>",":"].contains (g.v (g.after (i+1))) then
      let a := if g.pv i == "." && i ≥ 2 then i-2 else i
      ns := ns ++ addCall g a i (i+1) "invocation_expression" "argument_list"
  return ns

end Srgn.LangCs

import Srgn.Types
import Srgn.LangLex
import Srgn.LangModel
namespace Srgn.LangC

open Srgn.Types Srgn.LangLex Srgn.LangModel

def stmtLast (g : Grid) : Nat → Nat → Nat
  | 0, i => g.stmtEnd i false
  | fuel+1, i => Id.run do
    let i := g.nextCode i
    let w := g.v i
    if w == "{" then return g.mate i
    if w == "do" then
      let z := stmtLast g fuel (i+1)
      if g.v (z+1) == "while" && g.v (z+2) == "(" then return min (g.n-1) (g.after (z+2))
      return z
    if ["if","for","while","switch"].contains w && g.v (i+1) == "(" then
      let z := stmtLast g fuel (g.after (i+1))
      let k := g.nextCode (z+1)
      if w == "if" && g.v k == "else" then return stmtLast g fuel (k+1)
      return z
    return g.stmtEnd i false

def headStart (g : Grid) (floor i : Nat) : Nat := Id.run do
  let mut j := i
  for _ in [floor:i] do
    if j ≤ floor || [";","{","}",":"].contains (g.pv j) then break
    let k := g.before (j-1)
    if k < floor then break
    j := k
  return g.nextCode j

def seemsType (g : Grid) (a n : Nat) : Bool := Id.run do
  if a ≥ n || !g.word a || ["return","case","goto","break","continue","if","else","while","do","for","switch","sizeof"].contains (g.v a) then return false
  for i in [a:n] do
    if !g.word i && !["*","[","]"].contains (g.v i) && !g.note i then return false
  return true

def params (g : Grid) (p z : Nat) : Nodes := Id.run do
  let mut j := p+1
  let mut ns := #[node (g.cover p z) "parameter_list"]
  for _ in [j:z] do
    if j ≥ z then break
    let s := g.findVal j z [","]
    if j < s then
      ns := ns.push (node (g.cover j (s-1)) "parameter_declaration" [] (g.v (s-1))
        ([("type",g.sp j)] ++ (if j+1 < s then [("declarator",g.sp (s-1))] else [])))
    j := s+1
  return ns

def ppEnd (g : Grid) (c : Nat) : Nat := Id.run do
  let mut p := c
  for _ in [c:g.cs.size] do
    let z := lineEnd g.cs p g.cs.size
    if z ≥ g.cs.size || ch g.cs (z-1) != '\\' then return afterNL g.cs z g.cs.size
    p := afterNL g.cs z g.cs.size
  return g.cs.size

def parse (g : Grid) : Nodes := Id.run do
  let mut ns := #[]
  let mut floor := 0
  let mut pendingEnd := 0
  let mut structBodies := #[]
  for i in [0:g.n] do
    let w := g.v i
    if w == "#" && g.firstOnLine i then
      pendingEnd := ppEnd g (g.t i).start
      let st : Span := ⟨(g.t i).start,pendingEnd⟩
      let d := g.v (i+1)
      if d == "include" then ns := ns.push (node st "preproc_include" ["includes"] "" [("path",g.sp (i+2))])
      else if d == "define" then ns := ns.push (node st "preproc_def" [] (g.v (i+2)) [("name",g.sp (i+2))])
    if (g.t i).start < pendingEnd then
      floor := i+1
    else
      if ["struct","union","enum"].contains w then
        let n := i+1
        let named := g.word n
        let b := if named then g.nextCode (n+1) else n
        let body := g.v b == "{"
        let e := if body then g.mate b else if named then n else i
        let fs := (if named then [("name",g.sp n)] else []) ++ (if body then [("body",g.cover b e)] else [])
        ns := ns.push (node (g.cover i e) (w ++ "_specifier") (if body then [w] else []) (g.v n) fs)
        if body then
          structBodies := structBodies.push b
          ns := ns.push (node (g.cover b e) (if w == "enum" then "enumerator_list" else "field_declaration_list"))
      if w == "typedef" then
        let e := g.findVal (i+1) g.n [";","}"]
        ns := ns.push (node (g.cover i e) "type_definition" ["type-def"] (g.v (e-1)) [("declarator",g.sp (e-1))])
        ns := ns.push (node (g.sp (e-1)) "type_identifier")
      if ["switch","if","for","while","do"].contains w then
        let z := stmtLast g (g.n-i+1) i
        let fs := if w == "do" then [("body",g.cover (i+1) (stmtLast g (g.n-i) (i+1)))] else
          [("condition",g.cover (i+1) (g.mate (i+1))),("body",g.cover (g.after (i+1)) z)]
        if w != "while" || g.v (g.after (i+1)) != ";" || g.pv i != "}" then
          ns := ns.push (node (g.cover i z) (w ++ "_statement") [w] "" fs)
      if w == "return" then ns := ns.push (node (g.cover i (g.stmtEnd i false)) "return_statement")
      if g.word i && !isKey "c" w && g.v (i+1) == "(" && g.mate (i+1) < g.n then
        let p := i+1
        let e := g.mate p
        let after := g.nextCode (e+1)
        let start := headStart g floor i
        let defn := g.v after == "{"
        let decl := defn || ([";",",","="].contains (g.v after) && seemsType g start i)
        if decl then
          let d := g.cover i e
          let fs := [("declarator",g.sp i),("parameters",g.cover p e)]
          ns := ns.push (node d "function_declarator" ["function","function-decl"] w fs)
          ns := ns ++ params g p e
          if defn then
            let z := g.mate after
            ns := ns.push (node (g.cover start z) "function_definition" ["function-def"] w
              [("type",g.sp start),("declarator",d),("body",g.cover after z)])
            ns := ns.push (node (g.cover after z) "compound_statement")
        else
          let st := if [".","->"].contains (g.pv i) && i ≥ 2 then i-2 else i
          ns := ns ++ addCall g st i p "call_expression" "argument_list" ["call-expression","function"]
      if w == ";" then
        let a := headStart g floor i
        if a < i && g.word a && !["return","break","continue","goto","typedef","case","if","while","do","for"].contains (g.v a) then
          let eqAt := g.findVal a i ["="]
          let op := g.findVal a (min eqAt i) ["("]
          let func := op < eqAt && op > a+1 && seemsType g a (op-1)
          let n := if func then op-1 else min eqAt i - 1
          if func || seemsType g a n then
            let st := g.cover a i
            let initSp := g.cover n (i-1)
            let field := structBodies.contains (g.par i)
            ns := ns.push (node st (if field then "field_declaration" else "declaration")
              (if field then [] else if func then ["declaration"] else ["declaration","variable"]) (g.v n)
              [("type",g.sp a),("declarator",initSp)])
            if eqAt < i then ns := ns.push (node initSp "init_declarator" [] (g.v n) [("declarator",g.sp n),("value",g.cover (eqAt+1) (i-1))])
            if field then ns := ns.push (node (g.sp n) "field_identifier")
  return ns

end Srgn.LangC

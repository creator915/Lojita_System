import Srgn.Types
import Srgn.LangLex
import Srgn.LangModel
namespace Srgn.LangGo

open Srgn.Types Srgn.LangLex Srgn.LangModel

def lastToken (g : Grid) (i : Nat) :=
  let z := g.stmtEnd i true
  if g.v z == ";" && z > i then z-1 else z

-- A grouped declaration has one or more newline/semicolon-separated specifications.
def specs (g : Grid) (i : Nat) : List (Nat × Nat) := Id.run do
  let a := g.nextCode (i+1)
  if g.v a != "(" then return [(a,lastToken g a)]
  let e := g.mate a
  let mut j := a+1
  let mut acc := []
  for _ in [j:e] do
    j := g.nextCode j
    if j ≥ e then break
    if g.v j == ";" then j := j+1
    else
      let z := min (e-1) (lastToken g j)
      acc := (j,z) :: acc
      j := z+1
  return acc.reverse

def funcNodes (g : Grid) (i : Nat) : Nodes := Id.run do
  let a := i+1
  let recv := g.v a == "("
  let n := if recv then g.after a else a
  if !g.word n || isKey "go" (g.v n) then return #[]
  let generic := g.v (n+1) == "["
  let p := if generic then g.after (n+1) else n+1
  if g.v p != "(" || g.mate p ≥ g.n then return #[]
  let mut b := g.findVal (g.after p) g.n ["{",";","}"]
  if ["interface","struct"].contains (g.pv b) then b := g.findVal (g.after b) g.n ["{",";","}"]
  let z := if g.v b == "{" then g.mate b else lastToken g i
  let mut fs := [("name",g.sp n),("parameters",g.cover p (g.mate p))]
  let mut ns := #[node (g.cover p (g.mate p)) "parameter_list"]
  if recv then
    ns := ns.push (node (g.sp n) "field_identifier")
    fs := ("receiver",g.cover a (g.mate a)) :: fs
    ns := ns.push (node (g.cover a (g.mate a)) "parameter_list")
  if generic then
    let ps := g.cover (n+1) (p-1)
    fs := ("type_parameters",ps) :: fs
    ns := ns.push (node ps "type_parameter_list" ["type-params"])
  if g.after p < b then fs := ("result",g.cover (g.after p) (b-1)) :: fs
  if g.v b == "{" then
    fs := ("body",g.cover b z) :: fs
    ns := ns.push (node (g.cover b z) "block")
  let mut j := p+1
  for _ in [j:g.mate p] do
    if j ≥ g.mate p then break
    let sep := g.findVal j (g.mate p) [","]
    let variadic := g.v j == "..." || g.v (j+1) == "..."
    let pfields := if j+1 < sep && g.word j then [("name",g.sp j),("type",g.cover (j+1) (sep-1))] else [("type",g.cover j (sep-1))]
    ns := ns.push (node (g.cover j (sep-1)) (if variadic then "variadic_parameter_declaration" else "parameter_declaration") [] (g.v j) pfields)
    j := sep+1
  let tags := ["func",if recv then "method" else "free-func"] ++ (if g.v n == "init" && !recv then ["init-func"] else [])
  return ns.push (node (g.cover i z) (if recv then "method_declaration" else "function_declaration") tags (g.v n) fs)

def exprs (g : Grid) (a z : Nat) : Nodes := Id.run do
  let mut ns := #[]
  let mut p := a
  for _ in [a:z+1] do
    if p > z then break
    let sep := g.findVal p (z+1) [","]
    if p < sep then
      let st := g.cover p (sep-1)
      ns := ns.push (node st "expression" ["expression"])
      let op := g.findVal (p+1) sep ["==","!=","<",">","<=",">=","+","-","*","/","%","||","&&","|","&","^"]
      if op+1 < sep then
        ns := ns.push (node st "binary_expression" [] "" [("left",g.cover p (op-1)),("operator",g.sp op),("right",g.cover (op+1) (sep-1))])
      else if ["+","-","!","&","*","<-","^"].contains (g.v p) && p+1 < sep then
        ns := ns.push (node st "unary_expression" [] "" [("operator",g.sp p),("operand",g.cover (p+1) (sep-1))])
      else if g.v (sep-1) == "}" && g.mate (sep-1) > p then
        let b := g.mate (sep-1)
        ns := ns.push (node st "composite_literal" [] "" [("type",g.cover p (b-1)),("body",g.cover b (sep-1))])
        ns := ns.push (node (g.cover b (sep-1)) "literal_value")
    p := sep+1
  return ns

def parse (g : Grid) : Nodes := Id.run do
  let mut ns := #[]
  let mut special := Array.replicate g.n false
  for i in [0:g.n] do
    let w := g.v i
    if ["type","import","const","var"].contains w && g.pv i != "." then
      let dec := w ++ "_declaration"
      let grouped := g.v (g.nextCode (i+1)) == "("
      let allEnd := if grouped then g.mate (g.nextCode (i+1)) else lastToken g i
      ns := ns.push (node (g.cover i allEnd) dec)
      for (n,z) in specs g i do
        if n ≤ z && z < g.n then
          if w == "import" then
            let str := if g.k n == "str" then n else n+1
            if g.k str == "str" then
              ns := ns.push (node (g.cover n str) "import_spec" [] "" ([("path",g.sp str)] ++ (if n < str then [("name",g.sp n)] else [])))
              ns := ns.push (node (g.sp str) "" ["imports"])
              special := special.setIfInBounds str true
          else if w == "type" then
            let op := n+1
            let generic := g.v op == "[" && g.word (op+1) && op+2 < g.mate op
            let a := if generic then g.after op else op
            let aliasTy := g.v a == "="
            let t := if aliasTy then a+1 else a
            let key := g.v t
            let mut fs := [("name",g.sp n),("type",g.cover t z)]
            if generic then
              let ps := g.cover op (a-1)
              fs := ("type_parameters",ps) :: fs
              ns := ns.push (node ps "type_parameter_list" ["type-params"])
            ns := ns.push (node (g.cover n z) (if aliasTy then "type_alias" else "type_spec") [] (g.v n) fs)
            let tags := [if aliasTy then "type-alias" else "type-def"] ++ (if ["struct","interface"].contains key then [key] else [])
            ns := ns.push (node (g.cover (if grouped then n else i) z) "" tags (g.v n))
            ns := ns.push (node (g.sp n) "type_identifier")
          else
            let eqAt := g.findVal (n+1) (z+1) ["="]
            let fs := [("name",g.sp n)] ++ (if eqAt < z then [("value",g.cover (eqAt+1) z)] else [])
            ns := ns.push (node (g.cover n z) (w ++ "_spec") [w] (g.v n) fs)
    if w == "struct" && g.v (i+1) == "{" then
      let b := i+1
      let e := g.mate b
      ns := ns.push (node (g.cover i e) "struct_type")
      ns := ns.push (node (g.cover b e) "field_declaration_list")
      let mut j := b+1
      for _ in [j:e] do
        j := g.nextCode j
        if j ≥ e then break
        if g.v j == ";" then j := j+1
        else
          let z := min (e-1) (lastToken g j)
          let tag := g.k z == "str"
          let fs := [("name",g.sp j)] ++ (if tag then [("tag",g.sp z)] else [])
          if tag then
            ns := ns.push (node (g.sp z) "" ["struct-tags"])
            special := special.setIfInBounds z true
          ns := ns.push (node (g.cover j z) "field_declaration" [] (g.v j) fs)
          ns := ns.push (node (g.sp j) "field_identifier")
          j := z+1
    if w == "interface" && g.v (i+1) == "{" then ns := ns.push (node (g.cover i (g.mate (i+1))) "interface_type")
    if w == "func" then ns := ns ++ funcNodes g i
    if ["go","defer","return","goto"].contains w then
      let z := lastToken g i
      ns := ns.push (node (g.cover i z) (w ++ "_statement") [w])
      if w == "return" then ns := ns ++ exprs g (i+1) z
    if ["select","switch","if","for"].contains w then
      let b := g.findVal (i+1) g.n ["{","}"]
      let z := if g.v b == "{" then g.mate b else b
      if b > i+1 && w != "select" then
        let semi := g.findVal (i+1) b [";"]
        let r := g.findVal (i+1) b ["range"]
        if r < b then ns := ns ++ exprs g (r+1) (b-1)
        else if semi < b then
          let second := g.findVal (semi+1) b [";"]
          ns := ns ++ exprs g (semi+1) (second-1)
        else ns := ns ++ exprs g (i+1) (b-1)
      let typ := if w == "switch" then (if (g.text (g.cover i z)).contains ".(type)" then "type_switch_statement" else "expression_switch_statement")
                 else w ++ "_statement"
      ns := ns.push (node (g.cover i z) typ [w])
    if g.word i && g.v (i+1) == ":" && g.firstOnLine i && !isKey "go" w then
      let a := g.nextCode (i+2)
      let z := if ["for","switch","select","if"].contains (g.v a) then
        g.mate (g.findVal (a+1) g.n ["{","}"]) else lastToken g a
      ns := ns.push (node (g.cover i z) "labeled_statement" ["labeled"] w [("label",g.sp i)])
    if ["=",":=","+=","-=","/=","*="].contains w then
      let mut a := i
      for _ in [0:i] do
        if a == 0 || g.firstOnLine a || [";","{","}","for","if","switch",":"].contains (g.pv a) then break
        a := g.before (a-1)
      if !["const","var","type"].contains (g.v a) && g.par i == g.par a && !["(","["].contains (g.v (g.par i)) then
        ns := ns ++ exprs g a (i-1)
      if g.v (i+1) == "range" then continue
      let z := lastToken g (i+1)
      ns := ns ++ exprs g (i+1) z
      if w == ":=" then
        ns := ns.push (node (g.cover (g.lineFirst i) z) "short_var_declaration" [] ""
          [("left",g.cover (g.lineFirst i) (i-1)),("right",g.cover (i+1) z)])
    if g.k i == "str" && !(special[i]?.getD false) then ns := ns.push (node (g.sp i) "" ["strings","expression"])
    if g.word i && !isKey "go" w && g.v (i+1) == "(" && g.pv i != "func" && g.pv i != ")" then
      let a := if g.pv i == "." && i ≥ 2 then i-2 else i
      ns := ns ++ addCall g a i (i+1) "call_expression" "argument_list" ["expression"]
    if g.pv i == "." && g.word i && i ≥ 2 then
      ns := ns.push (node (g.cover (i-2) i) "selector_expression" [] w [("operand",g.sp (i-2)),("field",g.sp i)])
    if w == "package" then ns := ns.push (node (g.cover i (i+1)) "package_clause")
  return ns

end Srgn.LangGo

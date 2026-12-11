import Srgn.Types
import Srgn.LangLex
import Srgn.LangModel
namespace Srgn.LangRust

open Srgn.Types Srgn.LangLex Srgn.LangModel

def modifiers (g : Grid) (i : Nat) : Nat × String := Id.run do
  let mut j := i
  let mut vis := "priv"
  for _ in [0:i] do
    if j == 0 then break
    let prev := g.v (j-1)
    if prev == ")" then
      let op := g.mate (j-1)
      if op ≥ j || g.pv op != "pub" then break
      vis := "pub-" ++ g.v (op+1)
      j := op-1
    else if g.k (j-1) == "str" && g.pv (j-1) == "extern" then j := j-2
    else if ["pub","async","unsafe","const","extern","default","auto"].contains prev then
      if prev == "pub" then vis := "pub"
      j := j-1
    else break
  return (j,vis)

def hasTestAttr (g : Grid) (i : Nat) : Bool := Id.run do
  let mut j := i
  for _ in [0:i] do
    if j == 0 then break
    if g.note (j-1) then j := j-1
    else if g.pv j == "]" then
      let op := g.mate (j-1)
      if op ≥ j || g.pv op != "#" then break
      if (g.text (g.cover (op+1) (j-2))).contains "test" then return true
      j := op-1
    else break
  return false

def itemSite (g : Grid) (i : Nat) : Bool :=
  i == 0 || [";","{","}","]"].contains (g.pv i) || g.note (i-1)

def parameters (g : Grid) (p e : Nat) : Nodes := Id.run do
  let mut ns := #[node (g.cover p e) "parameters"]
  let mut j := p+1
  for _ in [j:e] do
    if j ≥ e then break
    let sep := g.findVal j e [","]
    let c := g.findVal j sep [":"]
    if j < c && c < sep then
      let n := if g.v j == "mut" then j+1 else j
      ns := ns.push (node (g.cover j (sep-1)) "parameter" [] (g.v n)
        [("pattern",g.cover n (c-1)),("type",g.cover (c+1) (sep-1))])
      if ["&","*"].contains (g.v (c+1)) then
        ns := ns.push (node (g.cover (c+1) (sep-1)) (if g.v (c+1) == "&" then "reference_type" else "pointer_type") [] "" [("type",g.sp (sep-1))])
    else if g.findVal j sep ["self"] < sep then ns := ns.push (node (g.cover j (sep-1)) "self_parameter")
    j := sep+1
  return ns

def itemType (w : String) := if w == "fn" then "function_item" else w ++ "_item"

def fields (g : Grid) (b e : Nat) (variants : Bool) : Nodes := Id.run do
  let mut ns := #[]
  let mut i := b+1
  for _ in [i:e] do
    i := g.nextCode i
    if i ≥ e then break
    let z := g.findVal i e [","]
    let mut lo := i
    if g.v lo == "#" && g.v (lo+1) == "[" then lo := g.after (lo+1)
    if lo < z then
      let n := if g.v lo == "pub" then (if g.v (lo+1) == "(" then g.after (lo+1) else lo+1) else lo
      if variants then
        ns := ns.push (node (g.cover lo (z-1)) "enum_variant" ["enum-variant"] (g.v n) [("name",g.sp n)])
      else if g.v (n+1) == ":" then
        ns := ns.push (node (g.cover lo (z-1)) "field_declaration" [] (g.v n) [("name",g.sp n),("type",g.cover (n+2) (z-1))])
        ns := ns.push (node (g.sp n) "field_identifier")
    i := z+1
  return ns

def useNodes (g : Grid) (i : Nat) : Nodes := Id.run do
  let z := g.findVal (i+1) g.n [";","}"]
  if z ≤ i+1 then return #[]
  let a := i+1
  let b := z-1
  let full := g.cover a b
  let (start,_) := modifiers g i
  let mut ns := #[node (g.cover start (if g.v z == ";" then z else b)) "use_declaration" [] "" [("argument",full)]]
  let aliasAt := g.findVal a z ["as"]
  let wild := g.v b == "*"
  let pathEnd := if aliasAt < z then aliasAt-1 else if wild && b ≥ a+2 then b-2 else b
  let ty := if g.v b == "}" then (if g.v a == "{" then "use_list" else "scoped_use_list")
            else if pathEnd == a then "identifier" else "scoped_identifier"
  if g.v pathEnd != "*" then ns := ns.push (node (g.cover a pathEnd) ty ["uses"])
  if aliasAt < z then ns := ns.push (node full "use_as_clause" [] "" [("path",g.cover a pathEnd),("alias",g.sp b)])
  if wild then ns := ns.push (node full "use_wildcard")
  return ns

def parse (g : Grid) : Nodes := Id.run do
  let mut ns := #[]
  let mut implBodies := #[]
  for i in [0:g.n] do
    let w := g.v i
    if w == "#" then
      let b := if g.v (i+1) == "!" then i+2 else i+1
      if g.v b == "[" && g.mate b < g.n then
        let e := g.mate b
        ns := ns.push (node (g.cover i e) (if b == i+1 then "attribute_item" else "inner_attribute_item"))
        ns := ns.push (node (g.cover (b+1) (e-1)) "attribute" ["attribute"] (g.v (b+1)) [("name",g.sp (b+1))])
    if w == "use" then ns := ns ++ useNodes g i
    if ["fn","struct","union","enum","mod","trait","impl","type"].contains w &&
        (w == "impl" || (g.word (i+1) && !isKey "rust" (g.v (i+1)))) then
      let (lo,vis) := modifiers g i
      if w == "impl" && !itemSite g lo then continue
      if vis != "priv" then
        let lastVis := if g.v (lo+1) == "(" then g.mate (lo+1) else lo
        ns := ns.push (node (g.cover lo lastVis) "visibility_modifier")
      let b := g.findVal (i+1) g.n ["{",";","}"]
      let hasBody := g.v b == "{" && g.mate b < g.n
      let z := if hasBody then g.mate b else b
      if z < g.n && (hasBody || g.v b == ";") then
        let name := g.v (i+1)
        let mut tags := [w]
        let mut fs := if w != "impl" then [("name",g.sp (i+1))] else []
        let mut ty := itemType w
        if ["fn","struct","enum"].contains w then tags := (vis ++ "-" ++ w) :: tags
        if hasBody then
          let body := g.cover b z
          fs := ("body",body) :: fs
          let bodyTy := if w == "enum" then "enum_variant_list" else if ["struct","union"].contains w then "field_declaration_list"
                        else if w == "fn" then "block" else "declaration_list"
          ns := ns.push (node body bodyTy)
          if ["struct","union","enum"].contains w then ns := ns ++ fields g b z (w == "enum")
        if w == "impl" then
          if hasBody then implBodies := implBodies.push b
          tags := (if g.findVal (i+1) b ["for"] < b then "impl-trait" else "impl-type") :: tags
        if ["struct","union","enum"].contains w then tags := "type-def" :: tags
        if w == "mod" && name == "tests" then tags := "mod-tests" :: tags
        if w == "fn" then
          if !hasBody then
            tags := []
            ty := "function_signature_item"
          else
            if implBodies.contains (g.par i) then tags := "impl-fn" :: tags
            if hasTestAttr g lo then tags := "test-fn" :: tags
            for k in [lo:i] do
              if ["async","unsafe","const","extern"].contains (g.v k) then tags := (g.v k ++ "-fn") :: tags
          let p := g.findVal (i+2) b ["("]
          if p < b then
            let ps := g.cover p (g.mate p)
            fs := ("parameters",ps) :: fs
            ns := ns ++ parameters g p (g.mate p)
            let r := g.mate p + 1
            if g.v r == "->" then fs := ("return_type",g.cover (r+1) (g.findVal (r+1) b ["where"]-1)) :: fs
        ns := ns.push (node (g.cover lo z) ty tags name fs)
    if w == "let" then
      let z := g.findVal (i+1) g.n [";","}"]
      let eqAt := g.findVal (i+1) z ["="]
      let n := if g.v (i+1) == "mut" then i+2 else i+1
      ns := ns.push (node (g.cover i (if g.v z == ";" then z else z-1)) "let_declaration" [] (g.v n)
        ([("pattern",g.sp n)] ++ (if eqAt < z then [("value",g.cover (eqAt+1) (z-1))] else [])))
    if g.word i && !isKey "rust" w then
      if g.v (i+1) == "!" && opening (g.v (i+2)) then
        let z := g.mate (i+2)
        ns := ns.push (node (g.cover i z) "macro_invocation" [] w [("macro",g.sp i)])
        ns := ns.push (node (g.cover (i+2) z) "token_tree")
      else if g.v (i+1) == "(" && !["fn","#"].contains (g.pv i) then ns := ns ++ addCall g i i (i+1) "call_expression" "arguments"
    if ["|","||"].contains w && ["=",",","(","move","async","return","{","=>"].contains (g.pv i) then
      let c := if w == "||" then i else g.findVal (i+1) g.n ["|",";","}"]
      if w == "||" || g.v c == "|" then
        let start := if ["move","async"].contains (g.pv i) then i-1 else i
        let b := c+1
        let e := if g.v b == "{" then g.mate b else g.seek b g.n (fun k => closing (g.v k) || [",",";"].contains (g.v k))-1
        ns := ns.push (node (g.cover start e) "closure_expression" ["closure"] "" [("parameters",g.cover i c),("body",g.cover b e)])
  return ns

end Srgn.LangRust

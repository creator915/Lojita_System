import Srgn.Types
import Srgn.LangLex
import Srgn.LangModel
namespace Srgn.LangPy

open Srgn.Types Srgn.LangLex Srgn.LangModel

structure Suite where
  key : String
  start : Nat
  headEnd : Nat
  finish : Nat
  deriving Inhabited

def suiteAt (g : Grid) (i : Nat) : Option Suite := Id.run do
  let w := g.v i
  let start := if g.pv i == "async" then i-1 else i
  let c := g.seek (i+1) g.n fun k => [":",";"].contains (g.v k) || (g.firstOnLine k && g.pv k != "\\")
  if g.v c != ":" then return none
  let mut p := c+1
  let mut last := c
  for _ in [p:g.n] do
    if p ≥ g.n then break
    if !g.sameLine last p && g.v last != "\\" && g.col p ≤ g.col start then
      let cont := g.col p == g.col start &&
        ((w == "try" && ["except","finally","else"].contains (g.v p)) ||
         (w == "if" && ["elif","else"].contains (g.v p)) ||
         (["while","for"].contains w && g.v p == "else"))
      if !cont then break
    last := min (g.n-1) (g.after p-1)
    p := last+1
  return some ⟨w,start,c,last⟩

def endVal (g : Grid) (lo : Nat) (stops : List String) : Nat := Id.run do
  let mut j := lo
  let mut last := lo
  for _ in [lo:g.n] do
    if j ≥ g.n || stops.contains (g.v j) || g.note j || closing (g.v j) then break
    if j > lo && g.firstOnLine j && g.v last != "\\" then break
    last := min (g.n-1) (g.after j-1)
    j := last+1
  return last

def docAt (g : Grid) (first : Nat) : Nodes := Id.run do
  let mut j := g.nextCode first
  if g.v j == "(" then j := g.nextCode (j+1)
  let mut ns := #[]
  for _ in [j:g.n] do
    let t := g.t j
    if t.k != "str" || t.flavor == "interp" || (g.text ⟨t.start,t.body.start⟩).toLower.contains 'b' then break
    for s in t.parts do ns := ns.push (node s "" ["doc-strings"])
    j := j+1
    if !g.sameLine (j-1) j then break
  return ns

def decorators (g : Grid) (i : Nat) : List (Nat × Nat) := Id.run do
  let mut res := []
  let mut j := i
  for _ in [0:i] do
    if j == 0 then break
    let k := j-1
    if g.note k then j := k
    else
      let f := g.lineFirst (g.before k)
      if g.v f != "@" || g.col f != g.col i then break
      res := (f,k) :: res
      j := f
  return res

def dottedEnd (g : Grid) (i : Nat) := Id.run do
  let mut j := i
  for _ in [i:g.n] do
    if g.v (j+1) == "." && g.word (j+2) then j := j+2 else break
  return j

def imports (g : Grid) (i : Nat) : Nodes := Id.run do
  let fromMod := g.v i == "from"
  let mut ns := #[]
  let last := endVal g i [";"]
  let mut p := i+1
  let mut fs := []
  if fromMod then
    let k := g.findVal p (last+1) ["import"]
    if k ≥ last+1 then return #[]
    if p < k then
      let sp := g.cover p (k-1)
      ns := ns.push (node sp (if (g.v p).startsWith "." then "relative_import" else "dotted_name") ["imports"])
      fs := [("module_name",sp)]
    p := k+1
  for _ in [p:last+1] do
    if p > last then break
    if g.word p then
      let j := dottedEnd g p
      let sp := g.cover p j
      ns := ns.push (node sp "dotted_name" (if fromMod then [] else ["imports"]))
      if g.v (j+1) == "as" then
        ns := ns.push (node (g.cover p (j+2)) "aliased_import" [] "" [("name",sp),("alias",g.sp (j+2))])
        fs := ("name",g.cover p (j+2)) :: fs
        p := j+3
      else
        fs := ("name",sp) :: fs
        p := j+1
    else p := p+1
  return ns.push (node (g.cover i last) (if fromMod then "import_from_statement" else "import_statement") [] "" fs)

def beforeChain (g : Grid) (i : Nat) : Nat := Id.run do
  let mut j := i
  for _ in [0:i] do
    if j < 2 || g.v (j-1) != "." then break
    j := g.before (j-2)
  return j

def parse (g : Grid) (rootLevel : Bool := true) : Nodes := Id.run do
  let mut ns := #[]

  let mut active : List Suite := []
  let mut importStop : Option Nat := none
  let mut paramEnd := 0
  for i in [0:g.n] do
    active := active.dropWhile fun s => s.finish < i
    let v := g.v i
    let prev := g.pv i
    if ["class","def","try","with","if","while","for"].contains v && g.par i == g.n then
      if let some s := suiteAt g i then
        let f := s.start
        let ds := decorators g f
        let b := g.nextCode (s.headEnd+1)
        let mut tags := [v]
        let mut fs := [("body",g.cover b s.finish)]
        ns := ns.push (node (g.cover b s.finish) "block")
        if v == "class" || v == "def" then
          let name := i+1
          fs := ("name",g.sp name) :: fs

          let op := g.findVal (name+1) s.headEnd ["("]
          if v == "def" then
            ns := ns.push (node (g.sp name) "" ["function-names"] (g.v name))
            if prev == "async" then tags := "async-def" :: tags
            let outer := active.find? (fun a => a.key == "class" || a.key == "def")
            if (outer.map Suite.key == some "class") then
              let a := (ds.head?.map Prod.fst).getD f
              ns := ns.push (node (g.cover a s.finish) "" ["methods"])
            for (lo,hi) in ds do
              let dec := g.v (lo+1)
              if dec == "staticmethod" then tags := "static-methods" :: tags
              if dec == "classmethod" then tags := "class-methods" :: tags
              ns := ns.push (node (g.cover lo hi) "decorator")
            if op < s.headEnd then
              paramEnd := g.mate op
              let ps := g.cover op paramEnd
              ns := ns.push (node ps "parameters")
              fs := ("parameters",ps) :: fs
              if g.v (paramEnd+1) == "->" then
                let rt := g.cover (paramEnd+2) (s.headEnd-1)
                fs := ("return_type",rt) :: fs
                ns := ns.push (node rt "type" ["types"])
          else if op < s.headEnd then
            fs := ("superclasses",g.cover op (g.mate op)) :: fs
          if let some (lo,_) := ds.head? then
            ns := ns.push (node (g.cover lo s.finish) "decorated_definition" [] (g.v name) [("definition",g.cover f s.finish)])
        let ty := if v == "class" then "class_definition" else if v == "def" then "function_definition" else v ++ "_statement"
        ns := ns.push (node (g.cover f s.finish) ty tags (g.v (i+1)) fs)
        active := s :: active
    if (v == "import" || v == "from") && (importStop.all (· < i)) then
      let ins := imports g i
      if !ins.isEmpty then
        ns := ns ++ ins
        importStop := some (endVal g i [";"])
    if g.word i && !isKey "python" v then
      if g.v (i+1) == "(" && !["class","def"].contains prev then
        ns := ns ++ addCall g (beforeChain g i) i (i+1) "call" "argument_list"
        if prev != "." then ns := ns.push (node (g.sp i) "" ["function-calls"] v)
      if prev == "." && i ≥ 2 && (importStop.all (· < i)) then
        let lo := beforeChain g i
        ns := ns.push (node (g.cover lo i) "attribute" [] v [("object",g.cover lo (i-2)),("attribute",g.sp i)])
      let inParams := i < paramEnd
      let lhs := (g.firstOnLine i || [";",":",","].contains prev) && g.par i == g.n
      if g.v (i+1) == ":" && (inParams || lhs) then
        let z := endVal g (i+2) [",","=",";"]
        let st := g.cover (i+2) z
        ns := ns.push (node st "type" ["types"])
        if inParams then
          let df := g.v (z+1) == "="
          let last := if df then endVal g (z+2) [","] else z
          ns := ns.push (node (g.cover i last) (if df then "typed_default_parameter" else "typed_parameter") [] v [("name",g.sp i),("type",st)])
      if !inParams && g.par i == g.n && (g.firstOnLine i || [";","="].contains prev || (prev == ":" && ["if","else","elif","def","async","class","with","try","except","finally","while","for"].contains (g.v (g.lineFirst i)))) &&
          (g.v (i+1) == "=" || (lhs && g.v (i+1) == ":")) then
        let last := endVal g (i+1) [";"]
        let tags := if g.col (g.lineFirst i) == 0 && active.isEmpty && prev != "=" && rootLevel then ["variable-identifiers","globals"] else ["variable-identifiers"]
        ns := ns.push (node (g.sp i) "" tags v)
        let eqAt := g.findVal (i+1) (last+1) ["="]
        let fs := [("left",g.sp i)] ++ (if eqAt < last then [("right",g.cover (eqAt+1) last)] else [])
        ns := ns.push (node (g.cover i last) "assignment" [] v fs)
        ns := ns.push (node (g.cover i last) "expression_statement")
    if g.k i == "str" && (g.t i).val.startsWith "\"\"\"" && g.par i == g.n &&
        (g.firstOnLine i || [";",":"].contains prev) && (i+1 == g.n || g.note (i+1) || !g.sameLine i (i+1) || g.v (i+1) == ";") then
      for part in (g.t i).parts do ns := ns.push (node part "" ["doc-strings"])
    if v == "lambda" then ns := ns.push (node (g.cover i (endVal g i [",",";"])) "lambda" ["lambda"])
    if ["return","raise","pass","break","continue","assert"].contains v then
      ns := ns.push (node (g.cover i (endVal g i [";"])) (v ++ "_statement"))
  return ns

end Srgn.LangPy

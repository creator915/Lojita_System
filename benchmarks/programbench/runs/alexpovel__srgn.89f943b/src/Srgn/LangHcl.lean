import Srgn.Types
import Srgn.LangLex
import Srgn.LangModel
namespace Srgn.LangHcl

open Srgn.Types Srgn.LangLex Srgn.LangModel

def reserved (w : String) := ["var","data","local","module","path","terraform","count","each","self","provider","ephemeral"].contains w

def labelSpan (g : Grid) (i : Nat) := if g.k i == "str" then (g.t i).body else g.sp i

def parse (g : Grid) : Nodes := Id.run do
  let mut ns := #[]
  let mut labels := Array.replicate g.n false
  let mut terra := #[]
  for i in [0:g.n] do
    let w := g.v i
    let atStart := i == 0 || g.firstOnLine i || ["{","}"].contains (g.pv i)
    if atStart && g.word i then
      let mut b := i+1
      for _ in [b:g.n] do
        if b ≥ g.n || (!g.word b && g.k b != "str") || !g.sameLine (b-1) b then break
        b := b+1
      if g.v b == "{" && g.mate b < g.n then
        let z := g.mate b
        let mut tags := if ["variable","resource","data","output","provider","terraform","locals","module"].contains w then [w] else []
        if w == "terraform" then terra := terra.push b
        if w == "required_providers" && terra.contains (g.par i) && b+1 < z then
          ns := ns.push (node (g.cover (b+1) (z-1)) "" ["required-providers"])
        ns := ns.push (node (g.cover i z) "block" tags (g.text (labelSpan g (i+1))))
        if b+1 < z then ns := ns.push (node (g.cover (b+1) (z-1)) "body")
        ns := ns.push (node (g.sp b) "block_start")
        ns := ns.push (node (g.sp z) "block_end")
        for j in [i+1:b] do
          labels := labels.setIfInBounds j true
          let labelTags := if w == "resource" then [if j == i+1 then "resource-types" else "resource-names"]
            else if w == "data" then [if j == i+1 then "data-sources" else "data-names"]
            else if w == "variable" then ["variables"] else []
          ns := ns.push (node (labelSpan g j) "" labelTags)
    if g.k i == "str" && !(labels[i]?.getD false) then
      for s in (g.t i).parts do ns := ns.push (node s "" ["strings"])
      ns := ns.push (node (g.sp i) "expression")
    if g.word i && g.v (i+1) == "=" then
      let z := g.seek (i+2) g.n fun k =>
        closing (g.v k) || [",",";"].contains (g.v k) || g.note k || (k > i+2 && g.firstOnLine k)
      ns := ns.push (node (g.cover i (z-1)) "attribute")
      ns := ns.push (node (g.cover (i+2) (z-1)) "expression")
    if g.word i && g.pv i != "." && g.v (i+1) == "." && g.word (i+2) then
      let second := i+2
      ns := ns.push (node (g.sp i) "variable_expr")
      ns := ns.push (node (g.cover (i+1) second) "get_attr")
      if w == "var" then ns := ns.push (node (g.sp second) "" ["variables"])
      else if w == "data" then
        ns := ns.push (node (g.sp second) "" ["data-sources"])
        if g.v (i+3) == "." && g.word (i+4) then ns := ns.push (node (g.sp (i+4)) "" ["data-names"])
      else if !reserved w then
        ns := ns.push (node (g.sp i) "" ["resource-types"])
        ns := ns.push (node (g.sp second) "" ["resource-names"])
    if w == "var" && g.v (i+1) == "[" && g.k (i+2) == "str" then ns := ns.push (node (labelSpan g (i+2)) "" ["variables"])
    if g.word i && g.v (i+1) == "(" then ns := ns ++ addCall g i i (i+1) "function_call" "function_arguments"
  return ns

end Srgn.LangHcl

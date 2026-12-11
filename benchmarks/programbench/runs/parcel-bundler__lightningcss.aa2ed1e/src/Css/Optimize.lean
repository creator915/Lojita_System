import Css.Types
import Css.Syntax
import Css.Model
import Css.Value
import Css.Modern
import Css.Decl
import Css.At
import Css.Selector
namespace Css.Optimize
open Css.Types Css.Syntax Css.Model

def descriptor (o : Options) (tag p v : String) : String := Id.run do
  if p == "src" then
    let parts := (Css.At.csv v).map fun item =>
      String.intercalate (sp o) <| (Css.At.tokens item).map fun part =>
        if part.toLower.startsWith "local(" then
          "local(" ++ Css.Value.fontName (unquote (trim ((part.drop 6).dropEnd 1).toString)) ++ ")"
        else Css.Value.value o p part
    return String.intercalate (comma o) parts
  if p == "initial-value" then return Css.Value.value o "color" v
  if p == "unicode-range" then
    return String.intercalate (comma o) <| (Css.At.csv v).map fun part =>
      let x := part.toUpper
      match (x.drop 2).toString.splitOn "-" with
      | [a,b] =>
        let low := (a.dropWhile (· == '0')).toString
        let high := (b.dropWhile (· == '0')).toString
        if low == "" && high.toList.all (· == 'F') then "U+" ++ String.ofList (List.replicate high.length '?')
        else "U+" ++ (if low == "" then "0" else low) ++ "-" ++ high
      | _ => x
  return Css.Value.value o p v

def bgOverride (o : Options) (ds : Decls) : Decls := Id.run do
  let some base := ds.lookup "background" | return ds
  if (Css.At.csv base).length > 1 || base.contains "var(" then return ds
  let props := ["background-color","background-repeat","background-image","background-size","background-position","background-attachment"]
  if !ds.any (fun d => props.contains d.1) then return ds
  let mut fields : Decls := []
  let mut size := false
  for w in Css.Value.toks base do
    if w == "/" then
      size := true
      continue
    let p := if Css.Value.isColor w then "background-color"
      else if ["repeat","no-repeat","round","space","repeat-x","repeat-y"].contains w then "background-repeat"
      else if w == "none" || w.startsWith "url(" || w.contains "gradient(" then "background-image"
      else if ["fixed","scroll","local"].contains w then "background-attachment"
      else if size then "background-size" else "background-position"
    fields := Css.Decl.put fields p (trim (Css.Decl.get fields p ++ " " ++ w))
  for (p,v) in ds do
    if props.contains p then fields := Css.Decl.put fields p v
  let get := Css.Decl.get fields
  let tokens := Css.Value.toks <| Css.Value.join [get "background-color",get "background-image",get "background-position",
    if get "background-size" == "" then "" else "/ " ++ get "background-size",get "background-repeat",get "background-attachment"]
  let bg := Css.Value.background o "background" tokens
  return ds.filterMap fun (p,v) => if p == "background" then some (p,bg) else if props.contains p then none else some (p,v)

def properties (o : Options) (tag : String) (ds : Decls) : Decls :=
  if ["@page","@font-face","@property","@counter-style","@font-palette-values","@view-transition"].contains tag then
    let ds := if tag == "@property" then Css.Decl.ordered ds ["syntax","inherits","initial-value"] else ds
    ds.map fun (p,v) => (p,descriptor o tag p v)
  else
    let out := bgOverride o <| Css.Decl.process o (fun p v => if v == " " then v else Css.Value.value o p v) ds
    out.flatMap fun (p,v) =>
      let prior := (ds.filter (·.1 == p)).dropLast
      let forms := Css.Modern.process o p v
      if forms.length > 1 && !prior.isEmpty then
        [(p,Css.Value.value o p ((prior.getLast?.map Prod.snd).getD "")),(p,v)]
      else forms

def single (r : Rule) : Option Info :=
  match r with
  | .node i [.node p []] =>
    if i.kind == .style && p.kind == .props then some p else none
  | _ => none

def style (loc : Site) (sels : List String) (rs : List Rule) : Rule :=
  .node {kind := .style,loc,sels} rs

def mergePair (o : Options) (prev next : Rule) : Option Rule := do
  let a ← single prev
  let b ← single next
  let i := info prev
  let j := info next
  if i.header == "&" || j.header == "&" then return ← none
  if i.loc.file != j.loc.file then return ← none
  if i.sels == j.sels then
    let raw := a.raw ++ b.raw
    let p := {a with raw, ds := properties o "" raw, compositions := a.compositions ++ b.compositions}
    return style i.loc i.sels [.node p []]
  if a.ds == b.ds && a.compositions.map Prod.fst == b.compositions.map Prod.fst &&
     (o.targets.isEmpty || !(i.sels ++ j.sels).any (Css.Selector.splitRule o)) then
    return style i.loc (i.sels ++ j.sels) (kids prev)
  none

def layer (r : Rule) : Bool :=
  (info r).header.startsWith "@layer " && ((info r).kind == .statement || (info r).kind == .group)

def layerItems (rs : List Rule) : List Rule := Id.run do
  if !rs.any layer then return rs
  let mut result : List Rule := []
  for r in rs do
    if !layer r then
      result := r :: result
      continue
    let i := info r
    for n in Css.At.csv (afterName i.header) do
      let name := "@layer " ++ n
      if result.any (fun prev => (info prev).header == name) then
        if i.kind == .group then
          result := result.map fun prev =>
            if (info prev).header == name then .node {i with header := name} (kids prev ++ kids r) else prev
      else result := .node {i with header := name} (kids r) :: result
  return result.reverse

def similar (a b : Rule) :=
  let i := info a
  let j := info b
  if i.kind != j.kind then false
  else if i.kind == .style && i.sels == j.sels then
    match single a, single b with
    | some x, some y => x.ds.map Prod.fst == y.ds.map Prod.fst && x.compositions.isEmpty && y.compositions.isEmpty
    | _, _ => false
  else (atName i.header).endsWith "keyframes" && i.header == j.header

def merge (o : Options) (fuel : Nat) (rs : List Rule) : List Rule := Id.run do
  match fuel with
  | 0 => return rs
  | fuel+1 =>
    let mut result : List Rule := []
    for r in layerItems rs do
      let i := info r
      let r := if layer r && i.kind == .group then Rule.node i (merge o fuel (kids r)) else r
      if let a :: rest := result then
        let j := info a
        if let some joined := mergePair o a r then
          result := joined :: rest
          continue
        if i.kind == .group && j.kind == .group && i.header == j.header &&
            ["@media","@supports","@container"].contains (atName i.header) then
          result := .node j (merge o fuel (kids a ++ kids r)) :: rest
          continue
        if layer r && layer a && i.kind == .statement && j.kind == .statement then
          result := .node {j with header := j.header ++ comma o ++ afterName i.header} [] :: rest
          continue
      result := r :: result
    if result.length > 1200 then return result.reverse
    let mut final : List Rule := []
    let mut seen : List Rule := []
    for r in result do
      if !(seen.any fun s => similar r s && (!o.modules || (info r).loc.file == (info s).loc.file)) then
        final := r :: final
        seen := r :: seen
    return final

def keySteps (o : Options) (s : String) :=
  String.intercalate (comma o) <| (Css.At.csv s).map fun key =>
    if !o.mini then key else if key == "from" then "0%" else if key == "100%" then "to" else key

-- Lower asymmetric logical properties into two directional cascade branches.
def directions (o : Options) (ds : Decls) : Decls × Decls × Decls := Id.run do
  let old := Css.Decl.old o 69 13 41
  let inset := Css.Decl.old o 87 15 66
  let mut base := ds
  let mut left := []
  let mut right := []
  if isOld o "ie" 12 then
    for (p,v) in ds do
      if p == "text-align" && ["start","end"].contains v then
        base := base.filter (·.1 != p)
        left := left ++ [(p,if v == "start" then "left" else "right")]
        right := right ++ [(p,if v == "start" then "right" else "left")]
  for (p,v) in ds do
    if !p.startsWith "border-" then continue
    if p.startsWith "border-inline" && old then
      base := base.filter (·.1 != p)
      if p.startsWith "border-inline-start" || p.startsWith "border-inline-end" then
        let a := (p.replace "inline-start" "left").replace "inline-end" "right"
        let b := (p.replace "inline-start" "right").replace "inline-end" "left"
        left := left ++ [(a,v)]
        right := right ++ [(b,v)]
      else base := base ++ [(p.replace "inline" "left",v),(p.replace "inline" "right",v)]
    if p.startsWith "border-block" && old then
      base := base.filter (·.1 != p)
      if p.contains "block-start" || p.contains "block-end" then
        base := base ++ [((p.replace "block-start" "top").replace "block-end" "bottom",v)]
      else base := base ++ [(p.replace "block" "top",v),(p.replace "block" "bottom",v)]
    if p.endsWith "-radius" && (p.startsWith "border-start-" || p.startsWith "border-end-") &&
       (Css.Decl.old o 89 15 66) then
      let q := (p.replace "border-start-" "border-top-").replace "border-end-" "border-bottom-"
      base := base.filter (·.1 != p)
      left := left ++ [((q.replace "-start-" "-left-").replace "-end-" "-right-",v)]
      right := right ++ [((q.replace "-start-" "-right-").replace "-end-" "-left-",v)]
  for g in ["margin","padding","scroll-margin","scroll-padding","inset"] do
    if !(if g == "inset" then inset else old) then continue
    let k := g ++ "-inline"
    let pair := Css.Decl.pairMerge ds k (k ++ "-start") (k ++ "-end") false
    let a := Css.Decl.get pair (k ++ "-start")
    let b := Css.Decl.get pair (k ++ "-end")
    if a == b then continue
    base := base.filter fun (p,_) => !p.startsWith k
    let name := if g == "inset" then "" else g ++ "-"
    left := left ++ [(name ++ "left",a),(name ++ "right",b)].filter (·.2 != "")
    right := right ++ [(name ++ "left",b),(name ++ "right",a)].filter (·.2 != "")
  return (base,left,right)

def fixedStyle (l : Site) (sels : List String) (sub : List Rule) : Rule :=
  .node {kind := .style,loc := l,sels, header := "&"} sub

def wrap (o : Options) (l : Site) (sels : List String) (sub : List Rule) (lower nested : Bool) : List Rule := Id.run do
  if sub.isEmpty then return []
  let split := nested && (o.query == "defaults" || Css.Decl.old o 88 14 78)
  let groups := if split then sels.map (fun s => [s]) else Css.Selector.variants o sels
  let make := if split then fixedStyle else style
  if let [.node i []] := sub then
    if i.kind == .props && !o.targets.isEmpty && i.raw.any (fun (p,_) => p.contains "-inline" || p.startsWith "border-" || p == "text-align") then
      let (main,lt,rt) := directions o i.raw
      if main != i.raw then
        let mut rules := if main.isEmpty then [] else groups.map (make l · [.node {i with ds := properties o "" main,raw := main} []])
        for (dir,raw) in [("ltr",lt),("rtl",rt)] do
          if raw.isEmpty then continue
          let prop := Rule.node {i with ds := properties o "" raw,raw} []
          let dirSel := if Css.Selector.old o 120 49 17 then Css.Selector.languages o Css.Selector.rtl (dir == "ltr") else ":dir(" ++ dir ++ ")"
          for s in sels do
            let s := s ++ dirSel
            let extras := (["webkit","moz"].filterMap fun v =>
              let term := Css.Selector.vendorName o v "is"
              if term != "is" && s.contains ":is(" then some (s.replace ":is(" (":" ++ term ++ "(")) else none)
            for x in extras ++ [s] do rules := rules ++ [fixedStyle l [x] [prop]]
        return rules
  if lower then return sub.flatMap fun item =>
    if (info item).kind == .props then groups.map (make l · [item]) else [item]
  return groups.map (make l · sub)

def atBlock (ctx : Context) (h : Head) (body : List Rule) (stop : Site) : Build (List Rule) := do
  let o := ctx.opts
  let tag := atName h.text
  let loc := h.loc
  let hdr := Css.At.header o (Css.Value.value o) ctx.customs h.text
  let hdr := if tag == "@media" && h.text.contains ": )" then hdr.replace ":)" ": )" else hdr
  if let some err := Css.At.customError o ctx.customs h.text then fail err loc "204:10"
  if hdr == "" then return []
  if tag == "@media" && o.mini && (hdr == "@media all" || hdr == "@media") then return body
  if ["@media","@supports","@container","@layer","@scope","@starting-style","@-moz-document"].contains tag then
    if body.isEmpty then
      if tag == "@layer" && hdr != tag then return [.node {loc,kind := .statement,header := hdr} []]
      return []
    let h' := if hdr == "@media" then "@media not all" else hdr
    return [.node {loc,kind := .group,header := h'} body]
  if tag == "@property" then
    let props := body.flatMap fun r => (info r).ds
    if (props.lookup "syntax").isNone || (props.lookup "inherits").isNone ||
        ((props.lookup "syntax") != some "\"*\"" && (props.lookup "initial-value").isNone) then
      issue o stop "AtRuleBodyInvalid" "Invalid at rule body"
      return []
  if tag == "@keyframes" then
    let prefs := Css.Decl.prefs o "animation" ""
    return (prefs ++ [""]).map fun p =>
      .node {loc,kind := .group, header := "@" ++ p ++ (hdr.drop 1).toString} body
  return [.node {loc,kind := .descriptor, header := hdr} body]

end Css.Optimize

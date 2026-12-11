import Css.Types
import Css.Syntax
import Css.Model
import Css.At
import Css.Value
import Css.Selector
import Css.Optimize
import Css.Print
namespace Css.Pipeline
open Css.Types Css.Syntax Css.Model Css.Optimize

structure Level where
  tag : String := ""
  nested : Bool := false
  parent : List String := []
  allowProps : Bool := false
  substyle : Bool := false
  deriving Inhabited

def groupTag (s : String) :=
  ["@media","@supports","@container","@layer","@scope","@starting-style","@-moz-document"].contains s

def statement (ctx : Context) (h : Head) (order : Nat) : Build (List Rule) := do
  let o := ctx.opts
  let tag := atName h.text
  if tag == "@import" && order > 0 then
    issue o (shifted h.loc tag) "UnexpectedImportRule" "@import rules must precede all rules aside from @charset and @layer statements"
    return []
  if tag == "@namespace" && order > 1 then
    issue o (shifted h.loc tag) "UnexpectedNamespaceRule" "@namespaces rules must precede all rules aside from @charset, @import, and @layer statements"
    return []
  if tag == "@import" && afterName h.text == "" then
    endIssue o h.stop
    return []
  if groupTag tag && tag != "@layer" then
    if tag == "@media" && h.text.contains "(" && !h.text.contains ")" then
      let pre := ((h.text.splitOn "{").headD h.text)
      issue o (shifted h.loc (pre ++ "{")) "InvalidMediaQuery" "Invalid media query"
    tokenIssue o (if h.semi then advance h.stop ';' else h.stop) "Semicolon"
    return []
  let hdr := Css.At.header o (Css.Value.value o) ctx.customs h.text
  if hdr == "" then return []
  return [.node {kind := .statement,loc := h.loc,header := hdr} []]

def flushProps (o : Options) (lv : Level) (props : List (Head × String × String)) : List Rule :=
  if props.isEmpty then []
  else
    let raw := props.reverse
    let (comp,other) := raw.partition (fun (_,p,_) => o.modules && p == "composes")
    let ds := other.map Prod.snd
    let comp := comp.map fun (h,p,v) => (v,shifted h.loc (p ++ ":"))
    let loc := (raw.head?.map (·.1.loc)).getD default
    let r := Rule.node {kind := .props, loc, ds := properties o lv.tag ds, raw := ds, compositions := comp} []
    if lowerNesting o && groupTag lv.tag && !lv.parent.isEmpty then [style loc lv.parent [r]] else [r]

def checkComposes (o : Options) (lv : Level) (sels : List String) (body : List Rule) : Build Unit := do
  if !o.modules then return
  for r in body do
    for (_,l) in (info r).compositions do
      if lv.nested then fail "InvalidComposesNesting" l "214:10"
      else if !sels.all (fun s => s.startsWith "." && (s.drop 1).toString.toList.all ident) then
        fail "InvalidComposesSelector" l "214:10"

def build (ctx : Context) (fuel : Nat) (lv : Level) (items : List Raw) : Build (List Rule) := do
  match fuel with
  | 0 => return []
  | fuel+1 =>
    let o := ctx.opts
    let lower := lowerNesting o
    let mut rs : List Rule := []
    let mut props := []
    let mut delayed := ""
    let mut order := 0
    let mut skip := false
    for raw in items do
      if (← get).err.isSome then break
      let h := top raw
      let tag := atName h.text
      if skip then
        skip := false
        continue
      if let .leaf _ := raw then
        if tag == "" then
          if lv.allowProps then
            let (pair, notes) := (checkDecl o h).run {}
            if let some declaration := pair then props := (h,declaration) :: props
            else props := []
            delayed := delayed ++ notes.warnings
            if let some err := notes.err then modify fun d => {d with err := d.err.or (some err)}
          else
            if h.semi then
              if h.text == "" then issue o h.stop "SelectorError(EmptySelector)" "Invalid empty selector"
              else tokenIssue o h.stop "Semicolon"
              skip := true
            else endIssue o h.stop
          continue
      rs := (flushProps o lv props).reverse ++ rs
      props := []
      if tag != "" && lv.tag != "@page" then atWarning o h
      match raw with
      | .leaf _ =>
        rs := (← statement ctx h order).reverse ++ rs
        if tag == "@namespace" then order := 1
      | .block _ sub stop =>
        order := 2
        if lv.tag.endsWith "keyframes" then
          let cs ← build ctx fuel {allowProps := true} sub
          rs := .node {kind := .step, header := keySteps o h.text,loc := h.loc} cs :: rs
        else if tag == "" || tag == "@nest" then
          if !(← validSelector o h) then continue
          let t := if tag == "@nest" then afterName h.text else h.text
          let parent := if lower then lv.parent else []
          let sels := Css.Selector.selectors o parent lv.nested t
          if sels.isEmpty then
            issue o h.loc "SelectorError(EmptySelector)" "Invalid empty selector"
            continue
          let cs ← build ctx fuel {nested := true,parent := sels,allowProps := true,substyle := true} sub
          checkComposes o lv sels cs
          if o.modules && !o.pattern.endsWith "[local]" && cs.any (fun c => (info c).ds.any fun (p,v) =>
             p.startsWith "grid" && (v.contains "\"" || v.contains "[" || ((p == "grid-area" || p == "grid-row" || p == "grid-column") &&
               (v.toList.headD ' ').isAlpha && !v.startsWith "auto" && !v.startsWith "span"))) then
            fail "InvalidCssModulesPatternInGrid" h.loc "214:10"
          let sels := if tag == "@nest" && !lower then sels.map ("@nest " ++ ·) else sels
          rs := (wrap o h.loc sels cs lower lv.nested).reverse ++ rs
        else if knownAt tag || lv.tag == "@page" then
          let nested := lv.nested && groupTag tag
          let cs ← build ctx fuel {tag, nested, parent := lv.parent, allowProps := nested || (!groupTag tag && !tag.endsWith "keyframes")} sub
          rs := (← atBlock ctx h cs stop).reverse ++ rs
        else
          let body := sourceBody ctx.sources h stop
          let sub := if body.isEmpty then [] else [Rule.node {kind := .literal, loc := h.loc, header := body} []]
          rs := (← atBlock ctx h sub stop).reverse ++ rs
    if delayed != "" then modify fun d => {d with warnings := d.warnings ++ delayed}
    let items := rs.reverse ++ flushProps o lv props
    return if lv.tag.endsWith "keyframes" then items else merge o 64 items

def importWrap (h : Head) (items : List Raw) : List Raw := Id.run do
  let (_,conditions) := importParts h.text
  let mut rest := Css.At.tokens conditions
  let mut layer := ""
  let mut supports := ""
  if let p :: more := rest then
    if p == "layer" || p.startsWith "layer(" then
      layer := if p == "layer" then "@layer" else "@layer " ++ ((p.drop 6).dropEnd 1).toString
      rest := more
  if let p :: more := rest then
    if p.startsWith "supports(" then
      supports := "@supports " ++ (p.drop 8).toString
      rest := more
  let media := if rest.isEmpty then "" else "@media " ++ String.intercalate " " rest
  return [layer,media,supports].foldl (fun a text =>
    if text == "" then a else [Raw.block {h with text} a h.stop]) items

def expand (sources : List Source) (fuel : Nat) (items : List Raw) : StateM (List String) (List Raw) := do
  match fuel with
  | 0 => return []
  | fuel+1 =>
    let mut acc := []
    for raw in items.reverse do
      let h := top raw
      if atName h.text == "@import" then
        let path := resolve h.loc.file (importParts h.text).1
        if (← get).contains path then continue
        if let some f := sources.find? (·.path == path) then
          let root := (sources.head?.map Source.path).getD ""
          if f.origin.startsWith "./" && f.items.any (fun x =>
               let h := top x
               atName h.text == "@import" && resolve f.path (importParts h.text).1 == root) then continue
          modify (path :: ·)
          let children ← expand sources fuel f.items
          let more := items.filterMap fun item =>
            let header := top item
            let (target,condition) := importParts header.text
            if atName header.text == "@import" && resolve header.loc.file target == path then some condition else none
          let h := if more.length <= 1 || more.any (fun t => t.startsWith "layer" || t.startsWith "supports") then h else
            {h with text := "@import " ++ json path ++ " " ++ (if more.contains "" then "" else String.intercalate ", " more.eraseDups)}
          acc := importWrap h children ++ acc
      else acc := raw :: acc
    return acc

def transform (o : Options) (sources : List Source) : Except Response Css.Print.Product :=
  let first := (sources.head?.map Source.items).getD []
  let input := if o.bundle then ((expand sources (sources.length+1) first).run [o.filename]).1 else first
  let customs := input.filterMap fun r =>
    let t := (top r).text
    if atName t == "@custom-media" then
      let tail := afterName t
      let key := nameOf tail
      some (key,trim (tail.drop key.length).toString)
    else none
  let ctx : Context := {opts := o,sources,customs}
  let (rs,diag) := (build ctx 512 {} input).run {}
  let report := fun (text : String) => sources.foldl (fun message s =>
    if s.path == s.origin then message else
      (message.replace ("filename: " ++ json s.path) ("filename: " ++ json s.origin)).replace
        (" at " ++ s.path ++ ":") (" at " ++ s.origin ++ ":")) text
  match diag.err with
  | some e => .error {e with stderr := report e.stderr}
  | none => .ok (Css.Print.printSheet ctx rs (report diag.warnings))

end Css.Pipeline

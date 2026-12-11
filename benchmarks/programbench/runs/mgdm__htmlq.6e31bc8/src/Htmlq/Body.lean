import Htmlq.Types
import Htmlq.Tokenizer
import Htmlq.TreeBuilder
import Htmlq.Formatting
namespace Htmlq.Body

open Htmlq.Types Htmlq.Tokenizer Htmlq.TreeBuilder

def allWhite (v : String) := v.toList.all asciiWhite
def notNull (v : String) := if v.contains (Char.ofNat 0) then
    String.ofList (v.toList.filter fun c => c.toNat != 0) else v

def headings := ["h1","h2","h3","h4","h5","h6"]
def blocks := "address article aside blockquote center details dialog dir div dl fieldset figcaption figure footer header hgroup main menu nav ol p section summary ul".splitOn " "
def blockEnds := "address article aside blockquote button center details dialog dir div dl fieldset figcaption figure footer header hgroup listing main menu nav ol pre section summary ul".splitOn " "
def formatTags := "a b big code em font i nobr s small strike strong tt u".splitOn " "
def metadataVoid := ["base","basefont","bgsound","link","meta"]
def tableTags := ["caption","col","colgroup","tbody","td","tfoot","th","thead","tr"]
def hasTemplate (s : State) := !s.templateModes.isEmpty

def text (s : State) (value : String) : State :=
  let value := notNull value
  if value.isEmpty then s else
    let s := s.reconstruct.text value
    {s with framesetOk := s.framesetOk && allWhite value}

def genericEnd (s : State) (tag : String) : State := s.closeScoped [tag] special

def formatEnd := Formatting.finish

private def addFormatting (s : State) (tag : String) (as : Attrs) : State :=
  let s := if tag == "a" then
    match s.active tag with
    | some i =>
      let s := formatEnd s tag
      {s with formatting := s.formatting.erase (some i), stack := s.stack.erase i}
    | none => s
    else s
  let s := s.reconstruct
  let s := if tag == "nobr" && (s.findScoped ["nobr"]).isSome then (formatEnd s tag).reconstruct else s
  let dups := ((s.formatting.takeWhile Option.isSome).filterMap id).filter fun i =>
    let n := s.atId i
    n.tag == tag && n.attrs.length == as.length && as.all (fun (k,v) => attr? n k == some v)
  let fs := if dups.length >= 3 then s.formatting.erase dups.getLast? else s.formatting
  let id := s.doc.size
  {s.element tag as with formatting := some id::fs}

def closeTemplate (s : State) : State :=
  match s.stack.find? (fun i => isTag (s.atId i) "template") with
  | none => s
  | some i => {(s.popThrough i).clearMarker with templateModes := s.templateModes.drop 1}

def replaceFrameset (s : State) (as : Attrs) : State :=
  if !s.framesetOk || s.bodyId == 0 || hasTemplate s then s else
    let d := s.doc.modify s.htmlId fun n =>
      {n with children := n.children.filter (· != s.bodyId)}
    let s := {s with doc := d, stack := [s.htmlId], phase := Phase.frameset, bodyId := 0, discarded := true}
    s.element "frameset" as

def start (s : State) (tag : String) (as : Attrs) (sc : Bool) : State := Id.run do
  if tag == "html" then return if hasTemplate s then s else s.mergeAttrs s.htmlId as
  if tag == "body" then
    return if s.bodyId == 0 || hasTemplate s then s else {s.mergeAttrs s.bodyId as with framesetOk := false}
  if tag == "frameset" then return replaceFrameset s as
  if ["head","frame"].contains tag then return s
  if metadataVoid.contains tag then return s.element tag as false
  if ["noframes","script","style","title"].contains tag then return s.element tag as
  if tag == "template" then return {(s.element tag as).marker with
    framesetOk := false, templateModes := "template"::s.templateModes}
  if blocks.contains tag then return s.closeP.element tag as
  if headings.contains tag then
    let s := s.closeP
    return (if headings.contains s.current.tag then s.pop else s).element tag as
  if ["pre","listing"].contains tag then
    return {s.closeP.element tag as with skipLF := true, framesetOk := false}
  if tag == "form" then
    let tmpl := hasTemplate s
    if s.formId.isSome && !tmpl then return s
    let id := s.doc.size
    return {s.closeP.element tag as with formId := if tmpl then s.formId else some id}
  if ["li","dd","dt"].contains tag then
    let targets := if tag == "li" then ["li"] else ["dd","dt"]
    let s := s.closeScoped targets fun n => special n && !["address","div","p"].contains n.tag
    return {s.closeP.element tag as with framesetOk := false}
  if tag == "plaintext" then return s.closeP.element tag as
  if tag == "button" then
    return {(s.closeScoped ["button"]).reconstruct.element tag as with framesetOk := false}
  if formatTags.contains tag then return addFormatting s tag as
  if ["applet","marquee","object"].contains tag then
    return {(s.reconstruct.element tag as).marker with framesetOk := false}
  if tag == "table" then
    return {(if s.quirks then s else s.closeP).element tag as with framesetOk := false}
  if ["area","br","embed","img","image","keygen","wbr","input"].contains tag then
    let hidden := tag == "input" && as.any (fun (k,v) => k == "type" && lower v == "hidden")
    return {s.reconstruct.element (if tag == "image" then "img" else tag) as false with
      framesetOk := s.framesetOk && hidden}
  if ["param","source","track"].contains tag then return s.element tag as false
  if tag == "hr" then return {s.closeP.element tag as false with framesetOk := false}
  if tag == "textarea" then return {s.element tag as with skipLF := true, framesetOk := false}
  if tag == "xmp" then return {s.closeP.reconstruct.element tag as with framesetOk := false}
  if tag == "iframe" then return {s.element tag as with framesetOk := false}
  if ["noembed","noscript"].contains tag then return s.element tag as
  if tag == "select" then return {s.reconstruct.element tag as with framesetOk := false}
  if ["option","optgroup"].contains tag then
    let s := if s.here "option" then s.pop else s
    return s.reconstruct.element tag as
  if ["rb","rtc","rp","rt"].contains tag then
    let s := if (s.findScoped ["ruby"]).isSome then
      {s with stack := s.stack.dropWhile fun i =>
        let n := s.atId i
        n.ns == "html" && ["dd","dt","li","optgroup","option","p","rb","rp","rt","rtc"].contains n.tag &&
          !(n.tag == "rtc" && ["rp","rt"].contains tag)}
      else s
    return s.element tag as
  if tag == "svg" || tag == "math" then
    return s.reconstruct.foreignElement (if tag == "svg" then "svg" else "mathml") tag as sc
  if tableTags.contains tag then return s
  return s.reconstruct.element tag as

def stop (s : State) (tag : String) : State := Id.run do
  if tag == "body" || tag == "html" then
    if (s.findScoped ["body"]).isNone then return s
    return s.atPhase (if tag == "html" then .afterHtml else .afterBody)
  if blockEnds.contains tag then return s.closeScoped [tag]
  if tag == "form" then
    if hasTemplate s then return s.closeScoped ["form"]
    let id := s.formId
    let s := {s with formId := none}
    match id with
    | none => return s
    | some i => return if (s.findScoped ["form"]) == some i then {s with stack := s.stack.erase i} else s
  if tag == "p" then
    let bar := fun n => scopeBarrier n || isTag n "button"
    return if (s.findScoped [tag] bar).isNone then (s.element tag).pop else s.closeP
  if tag == "li" then return s.closeScoped [tag] (fun n => scopeBarrier n || isTag n "ol" || isTag n "ul")
  if ["dd","dt"].contains tag then return s.closeScoped [tag]
  if headings.contains tag then return s.closeScoped headings
  if formatTags.contains tag then return formatEnd s tag
  if ["applet","marquee","object"].contains tag then
    return if (s.findScoped [tag]).isSome then (s.closeScoped [tag]).clearMarker else s
  if tag == "br" then return start s tag [] false
  if tag == "template" then return closeTemplate s
  return genericEnd s tag

def step (s : State) : Token → State
  | .chars v => text s v
  | .start t as sc => start s t as sc
  | .stop t => stop s t
  | .comment v => s.commentAt s.top v
  | _ => s

end Htmlq.Body




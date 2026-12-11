import Md.Types
import Md.HtmlLex
import Md.HtmlStack
namespace Md.HtmlBody
open Md.Types Md.HtmlLex Md.HtmlStack

def heading (t : String) := ["h1","h2","h3","h4","h5","h6"].contains t

def blocks (t : String) : Bool := [
  "address","article","aside","blockquote","center","details","dialog","dir",
  "div","dl","fieldset","figcaption","figure","footer","header","hgroup","main",
  "menu","nav","ol","p","search","section","summary","ul"].contains t

def formatting (t : String) :=
  ["a","b","big","code","em","font","i","nobr","s","small","strike","strong","tt","u"].contains t

def headVoid (t : String) := ["base","basefont","bgsound","link","meta"].contains t
def headText (t : String) := ["title","script","style","noframes","noscript"].contains t
def rawTag (t : String) := headText t || ["textarea","iframe","noembed","xmp","plaintext"].contains t

def specialTag (t : String) : Bool :=
  blocks t || heading t || markerTag t || isTableParent t || tablePart t || headVoid t || headText t ||
  ["area","body","br","button","dd","dt","embed","form","frame","frameset","head","hr","html",
   "iframe","img","input","keygen","li","listing","noembed","param","plaintext","pre","select",
   "source","table","textarea","track","wbr","xmp"].contains t

def appendRaw (s : Tree) (v : String) : Tree :=
  let v := if (current s).tag == "textarea" && (current s).kids.empty && v.startsWith "\n" then
      (v.drop 1).toString else v
  put s (.txt v)

private def bodyText (s : Tree) (v : String) (foster : Bool) : Tree :=
  let p := current s
  let v := if (p.tag == "pre" || p.tag == "listing") && p.kids.empty && !p.hadComment && v.startsWith "\n" then (v.drop 1).toString else v
  let v := if v.contains (Char.ofNat 0) then String.ofList (v.toList.filter (fun c => c.toNat != 0)) else v
  if v.isEmpty then s else
    let s := reconstruct s foster
    let ok := s.framesOK && v.toList.all space
    put {s with framesOK := ok} (.txt v) foster

private def closeGeneric (s : Tree) (name : String) := closeNamed s name specialTag

private def replaceKey (es : List Active) (old fresh : Nat) :=
  es.map fun
    | .fmt k t a => Active.fmt (if k == old then fresh else k) t a
    | e => e

private def hasKey (es : List Active) (key : Nat) :=
  es.any fun | .fmt k _ _ => k == key | _ => false

private def markBefore (target : Nat) (entry : Active) : List Active → List Active
  | [] => [entry]
  | .fmt k t a :: es =>
    if k == target then entry :: .fmt k t a :: es else .fmt k t a :: markBefore target entry es
  | e :: es => e :: markBefore target entry es

/-- Replace active intermediates with fresh frames (old children remain in the
    old tree); frames closest to the moved block get cloned first by the
    adoption rule, but are pushed here in parent-first order. -/
private def cloneMiddle (s : Tree) (mid : List Frame) : Tree × Option Nat :=
  let s := (mid.drop 3).foldl (fun st f => {st with active := removeActive st.active f.key}) s
  (mid.take 3).reverse.foldl (fun (m : Tree × Option Nat) f =>
    if !hasKey m.1.active f.key then m else
      let fresh := m.1.serial
      let tmp := push m.1 f.tag f.attrs true
      ({tmp with active := replaceKey tmp.active f.key fresh}, some fresh))
    (s, none)

/-- The formatting adoption loop. Open descendants of the block are kept live:
    its finished prefix moves into a fresh copy of the format, and descendants
    are spliced above the copy. A further iteration can move the next nested
    block out without prematurely ending either block. -/
private def adoptLoop : Nat → Tree → String → Tree
  | 0, s, _ => s
  | fuel+1, s, name => Id.run do
    let some key := activeId name s.active | return closeGeneric s name
    let some n := distance (fun f => f.key == key) (fun _ => false) s.stack 0
      | return {s with active := removeActive s.active key}
    let below := s.stack.take n
    if below.any (fun f => scopeWall f.tag) then return s
    let some b := below.reverse.find? (fun f => !f.retiredForm && f.kind == .html && specialTag f.tag)
      | return { (popN (n+1) s) with active := removeActive s.active key }
    let above := below.takeWhile (fun f => f.key != b.key)
    let tail := s.stack.drop (above.length+1)
    let mid := tail.take (n-above.length-1)
    let fmt := s.stack[n]?.getD b
    let detached := popN (mid.length+1) {s with stack := tail}
    let (anc, bm) := cloneMiddle detached mid
    let b' := {b with kids := {}, fostered := isTableParent (current anc).tag}
    let f := newFrame b' fmt.tag fmt.attrs anc.serial .html false
    let es := match bm with
      | none => replaceKey anc.active key f.key
      | some k => markBefore k (.fmt f.key f.tag f.attrs) (removeActive anc.active key)
    let st := {anc with
      stack := above ++ {f with kids := b.kids} :: b' :: anc.stack
      active := es
      serial := anc.serial + 1}
    return adoptLoop fuel st name

def adopt (s : Tree) (name : String) : Tree := adoptLoop 8 s name

private def trimNoah (es : List Active) (name : String) (as : Attrs) : List Active :=
  let localFmt := es.takeWhile fun | .fmt .. => true | _ => false
  let eqs := localFmt.filter fun | .fmt _ t a => t == name && a == as | _ => false
  if eqs.length < 3 then es else
    match eqs.getLast? with | some (.fmt k _ _) => removeActive es k | _ => es

private def beginFmt (s : Tree) (name : String) (as : Attrs) (foster : Bool) : Tree :=
  let s := if name == "a" && (activeId "a" s.active).isSome then adopt s "a" else s
  let s := reconstruct s foster
  let s := if name == "nobr" && (depthWhere s (· == "nobr") scopeWall).isSome then reconstruct (adopt s name) foster else s
  pushFmt {s with active := trimNoah s.active name as} name as foster

private def beginItem (s : Tree) (name : String) (as : Attrs) (foster : Bool) : Tree :=
  let same := if name == "li" then (· == "li") else (fun t => t == "dt" || t == "dd")
  let s := trimWhere s same (fun t => specialTag t && !(["address","div","p"].contains t))
  push (closeP {s with framesOK := false}) name as foster

def voidElem (s : Tree) (t : String) (as : Attrs) (foster := false) := put s (.el t as []) foster

def bodyStart (s : Tree) (t : String) (as : Attrs) (sc foster : Bool) : Tree := Id.run do
  let p := current s
  if t == "html" then
    return if p.tmpl then s else {s with htmlAttrs := mergeAttrs s.htmlAttrs as}
  if t == "body" then
    return if p.tmpl then s else {s with stack := mergeBody s.stack as, framesOK := false}
  if t == "frameset" then
    if !s.framesOK || p.tmpl then return s
    let f : Frame := {tag := t, attrs := as, key := s.serial, zone := .frames}
    return {s with stack := [f], active := [], formKey := none, serial := s.serial+1}
  if t == "head" || t == "frame" || tablePart t then return s
  if headVoid t then return voidElem s t as foster
  if headText t || t == "template" then return push s t as foster
  if blocks t then return push (closeP s) t as foster
  if heading t then
    let q := closeP s
    return push (if heading (current q).tag then pop q else q) t as foster
  if t == "pre" || t == "listing" then return push (closeP {s with framesOK := false}) t as foster
  if t == "form" then
    if s.formKey.isSome && !p.tmpl then return s
    let st := push (closeP s) t as foster
    return if p.tmpl then st else {st with formKey := some s.serial}
  if t == "li" || t == "dd" || t == "dt" then return beginItem s t as foster
  if t == "plaintext" then return push (closeP s) t as foster
  if t == "button" then
    let st := closeNamed s t
    return push (reconstruct {st with framesOK := false} foster) t as foster
  if formatting t then return beginFmt s t as foster
  if t == "table" then return push (if s.quirks then {s with framesOK := false} else closeP {s with framesOK := false}) t as foster
  if t == "image" || ["area","br","embed","img","keygen","wbr","input"].contains t then
    let noFrames := !(t == "input" && (attr as "type").toLower == "hidden")
    return voidElem (reconstruct {s with framesOK := s.framesOK && !noFrames} foster) (if t == "image" then "img" else t) as foster
  if ["param","source","track"].contains t then return voidElem s t as foster
  if t == "hr" then return voidElem (closeP {s with framesOK := false}) t as foster
  if t == "xmp" then return push (reconstruct (closeP {s with framesOK := false}) foster) t as foster
  if t == "textarea" || t == "iframe" then return push {s with framesOK := false} t as foster
  if t == "select" then return push (reconstruct {s with framesOK := false} foster) t as foster
  if t == "optgroup" || t == "option" then
    let s := if p.tag == "option" then pop s else s
    return push (reconstruct s foster) t as foster
  if ["rb","rtc","rt","rp"].contains t then
    let allowed := ["dd","dt","li","optgroup","option","p","rb","rp","rt","rtc"]
    let s := if (depthWhere s (· == "ruby") scopeWall).isSome then
        popN (s.stack.takeWhile (fun f => allowed.contains f.tag && !(f.tag == "rtc" && (t == "rt" || t == "rp")))).length s
      else s
    return push s t as foster
  if t == "svg" || t == "math" then
    let s := reconstruct s foster
    return if sc then voidElem s t as foster else push s t as foster (if t == "svg" then .svg else .math)
  let s := reconstruct s foster
  let s := if ["applet","marquee","object"].contains t then {s with framesOK := false} else s
  return push s t as foster

def bodyEnd (s : Tree) (name : String) (foster : Bool) : Tree := Id.run do
  if formatting name then return adopt s name
  if name == "body" || name == "html" then
    if (current s).tmpl then return s
    return {s with phase := .afterBody}
  if name == "p" then
    return if (current s).pOpen then closeP s else voidElem s "p" [] foster
  if heading name then return trimWhere s heading scopeWall
  if name == "li" then return closeNamed s name (fun t => scopeWall t || t == "ul" || t == "ol")
  if name == "form" then
    if (current s).tmpl then return closeNamed s name
    let st := {s with formKey := none}
    let some id := s.formKey | return st
    if (distance (fun f => f.key == id) (fun f => scopeWall f.tag) st.stack 0).isNone then return st
    let implied := ["dd","dt","li","option","optgroup","p","rb","rp","rt","rtc"]
    let st := popN (st.stack.takeWhile (fun f => implied.contains f.tag)).length st
    if (current st).key == id then return pop st
    -- A removed non-current form still owns its descendants in the DOM.
    return {st with stack := st.stack.map fun f => if f.key == id then {f with retiredForm := true} else f}
  if name == "template" then return closeNamed s name (fun _ => false)
  if name == "br" then return bodyStart s "br" [] false foster
  if blocks name || markerTag name || ["button","dd","dt","listing","pre"].contains name then return closeNamed s name
  return closeGeneric s name

def inBody (s : Tree) (tok : Tok) (foster := false) : Tree :=
  match tok with
  | .chars v => bodyText s v foster
  | .start name as sc => bodyStart s name as sc foster
  | .close name => bodyEnd s name foster
  | _ => s

end Md.HtmlBody

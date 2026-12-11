import Md.Types
import Md.HtmlLex
import Md.HtmlStack
import Md.HtmlBody
import Md.HtmlModes
namespace Md.Html
open Md.Types Md.HtmlLex Md.HtmlStack Md.HtmlBody Md.HtmlModes

private def headWithAttrs (s : Tree) (as : Attrs) : Tree :=
  {s with phase := .head, stack := [{tag := "head", attrs := as}]}

private def enterMain (s : Tree) (name : String) (as : Attrs) (allowSet : Bool) : Tree :=
  let root : Frame := {tag := name, attrs := as, key := s.serial, zone := selectZone name .body}
  {s with
    phase := .main
    headNode := rootNode s
    stack := [root]
    serial := s.serial+1
    active := []
    framesOK := allowSet
    formKey := none }

private def opensDocEnd (t : String) := ["head","body","html","br"].contains t

private def before (redo : Tree → Tok → Tree) (s : Tree) (tok : Tok) : Tree :=
  let advance := fun _ : Unit =>
    if s.phase == .beforeHtml then {s with phase := .beforeHead} else headWithAttrs s []
  match tok with
  | .chars v =>
    let data := v.toList.dropWhile space
    if data.isEmpty then s else redo (advance ()) (.chars (String.ofList data))
  | .start "html" as _ => {s with phase := .beforeHead, htmlAttrs := mergeAttrs s.htmlAttrs as}
  | .start "head" as _ => headWithAttrs s as
  | .close t => if opensDocEnd t then redo (advance ()) tok else s
  | _ => redo (advance ()) tok

private def inHead (redo : Tree → Tok → Tree) (s : Tree) (tok : Tok) : Tree :=
  match tok with
  | .chars v =>
    let cs := v.toList
    let st := put s (.txt (String.ofList (cs.takeWhile space)))
    let data := cs.dropWhile space
    if data.isEmpty then st else redo {st with phase := .afterHead} (.chars (String.ofList data))
  | .start "html" _ _ => inBody s tok
  | .start "head" _ _ => s
  | .start t as _ =>
    if headVoid t then voidElem s t as
    else if headText t || t == "template" then push s t as
    else redo {s with phase := .afterHead} tok
  | .close "head" => {s with phase := .afterHead}
  | .close t => if opensDocEnd t then redo {s with phase := .afterHead} tok else s
  | _ => s

private def afterHead (redo : Tree → Tok → Tree) (s : Tree) (tok : Tok) : Tree :=
  let body := fun (st : Tree) (t : Tok) => redo (enterMain st "body" [] true) t
  match tok with
  | .chars v =>
    let cs := v.toList
    let st := {s with between := s.between.put (.txt (String.ofList (cs.takeWhile space)))}
    let data := cs.dropWhile space
    if data.isEmpty then st else body st (.chars (String.ofList data))
  | .start "html" _ _ => inBody s tok
  | .start "head" _ _ => s
  | .start "body" as _ => enterMain s "body" as false
  | .start "frameset" as _ => enterMain s "frameset" as true
  | .start t as _ =>
    if headVoid t then voidElem s t as
    else if (headText t && t != "noscript") || t == "template" then push s t as
    else body s tok
  | .close t => if t == "body" || t == "html" || t == "br" then body s tok else s
  | _ => s

private def afterBody (redo : Tree → Tok → Tree) (s : Tree) (tok : Tok) : Tree :=
  match tok with
  | .start "html" _ _ => inBody s tok
  | .close "html" => s
  | .chars v => if v.toList.all space then inBody s tok else redo {s with phase := .main} tok
  | _ => redo {s with phase := .main} tok

private def rawName (s : Tree) :=
  let p := current s
  if p.kind == Kind.html && rawTag p.tag then p.tag else ""

private def consume : Nat → Tree → Tok → Tree
  | 0, s, _ => s
  | n+1, s, tok =>
    match tok with
    | .skip =>
      match s.stack with
      | f :: fs => if f.tag == "pre" || f.tag == "listing" then {s with stack := {f with hadComment := true} :: fs} else s
      | [] => s
    | .doc std => if s.phase == .beforeHtml then {s with phase := .beforeHead, quirks := !std} else s
    | _ =>
      if !(rawName s).isEmpty then
        match tok with
        | .chars v => appendRaw s v
        | .close t => if (current s).tag == t then pop s else s
        | _ => s
      else if (current s).tmpl then dispatch s tok
      else
        let redo := consume n
        match s.phase with
        | .beforeHtml | .beforeHead => before redo s tok
        | .head => inHead redo s tok
        | .afterHead => afterHead redo s tok
        | .main => dispatch s tok
        | .afterBody => afterBody redo s tok
        | .afterFrames =>
          match tok with
          | .start "noframes" _ _ | .start "html" _ _ => inBody s tok
          | _ => s

private def loop : Nat → Tree → List Char → Tree
  | 0, s, _ | _+1, s, [] => s
  | n+1, s, cs =>
    let (tok, rest) := Md.HtmlLex.next (n+2) (rawName s) ((current s).kind != .html) cs
    loop n (consume 8 s tok) rest

/-- Parse an HTML document (not a fragment), including its implicit document
    elements. Tag and attribute names have been normalized, and character data
    and attribute values have already had character references resolved. -/
def parse (source : String) : List Node :=
  let cs := normalized source.toList []
  let s := loop (cs.length + 1) {} cs
  let st := match s.phase with
    | .beforeHtml | .beforeHead | .head | .afterHead => enterMain s "body" [] true
    | _ => s
  [.el "html" st.htmlAttrs (st.headNode :: (st.between.revNodes.reverse ++ [rootNode st]))]

end Md.Html

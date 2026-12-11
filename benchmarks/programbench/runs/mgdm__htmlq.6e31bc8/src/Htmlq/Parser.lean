import Htmlq.Types
import Htmlq.Tokenizer
import Htmlq.TreeBuilder
import Htmlq.Body
import Htmlq.Context
namespace Htmlq.Parser

open Htmlq.Types Htmlq.Tokenizer Htmlq.TreeBuilder

private def splitWhite (v : String) : String × String :=
  let cs := v.toList
  (String.ofList (cs.takeWhile asciiWhite), String.ofList (cs.dropWhile asciiWhite))

private def bodyStep := Context.step

private def headStart? (s : State) (tag : String) (as : Attrs) : Option State :=
  if Body.metadataVoid.contains tag then some (s.element tag as false)
  else if ["title","style","noframes","noscript","script"].contains tag then some (s.element tag as)
  else if tag == "template" then some (Body.start s tag as false)
  else none

private def beforeIgnore : Token → Bool
  | .stop t => !["head","body","html","br"].contains t
  | _ => false

-- Reprocessing consumes no input. Each retry below advances the insertion
-- phase (or leaves an after-body phase for body), so 8 passes suffice.
private def htmlStep : Nat → State → Token → State
  | 0, s, _ => s
  | f+1, s, tok => Id.run do
    match tok with
    | .ignore => return s
    | .doctype name payload quirks =>
      if s.phase != .initial then return s
      return {s.addAt 0 none {kind := .doctype, tag := name, data := payload} with
        phase := .beforeHtml, quirks := quirks}
    | .comment v =>
      let p := match s.phase with
        | .afterBody => s.htmlId
        | .initial | .beforeHtml | .afterHtml | .afterFramesetHtml => 0
        | _ => s.top
      return s.commentAt p v
    | _ => pure ()
    match s.phase with
    | .initial | .beforeHtml | .beforeHead =>
      match tok with
      | .chars v =>
        let (_,rest) := splitWhite v
        if rest.isEmpty then return s
        if s.phase == .beforeHead then return htmlStep f s.headOpen (.chars rest)
        return htmlStep f s.htmlOpen (.chars rest)
      | _ => pure ()
      if beforeIgnore tok then return if s.phase == .initial then s.atPhase .beforeHtml else s
      if s.phase == .beforeHead then
        match tok with
        | .start "head" as _ => return s.headOpen as
        | .start "html" as _ => return s.mergeAttrs s.htmlId as
        | _ => return htmlStep f s.headOpen tok
      match tok with
      | .start "html" as _ => return s.htmlOpen as
      | _ => return htmlStep f s.htmlOpen tok
    | .inHead =>
      if Body.hasTemplate s then return bodyStep s tok
      match tok with
      | .start t as _ =>
        if t == "html" then return s.mergeAttrs s.htmlId as
        if t == "head" then return s
        if let some s := headStart? s t as then return s
      | .stop t =>
        if t == "head" then return s.pop.atPhase .afterHead
        if !["body","html","br"].contains t then return s
      | .chars v =>
        let (ws,rest) := splitWhite v
        let s := s.text ws
        if rest.isEmpty then return s
        return htmlStep f (s.pop.atPhase .afterHead) (.chars rest)
      | _ => pure ()
      return htmlStep f (s.pop.atPhase .afterHead) tok
    | .afterHead =>
      if Body.hasTemplate s then return bodyStep s tok
      match tok with
      | .start "body" as _ => return {s.bodyOpen as with framesetOk := false}
      | .start "html" as _ => return s.mergeAttrs s.htmlId as
      | .start "head" _ _ => return s
      | .start "frameset" as _ => return (s.element "frameset" as).atPhase .frameset
      | .start t as _ =>
        if t != "noscript" then
          if let some tmp := headStart? {s with stack := s.headId :: s.stack} t as then
            return {tmp with stack := tmp.stack.erase s.headId}
      | .chars v =>
        let (ws,rest) := splitWhite v
        let s := s.text ws
        if rest.isEmpty then return s
        return htmlStep f s.bodyOpen (.chars rest)
      | .stop t => if !["body","html","br"].contains t then return s
      | _ => pure ()
      return htmlStep f s.bodyOpen tok
    | .body => return bodyStep s tok
    | .afterBody | .afterHtml =>
      match tok with
      | .chars v => if Body.allWhite v then return Body.text s v
      | .start "html" as _ => return Body.start s "html" as false
      | .stop "html" => if s.phase == .afterBody then return s.atPhase .afterHtml
      | _ => pure ()
      return htmlStep f (s.atPhase .body) tok
    | .frameset | .afterFrameset | .afterFramesetHtml =>
      match tok with
      | .chars v => return s.text (String.ofList (v.toList.filter asciiWhite))
      | .start "html" as _ => return s.mergeAttrs s.htmlId as
      | .start "noframes" as _ => return s.element "noframes" as
      | .start "frameset" as _ =>
        return if s.phase == .frameset then s.element "frameset" as else s
      | .start "frame" as _ =>
        return if s.phase == .frameset then s.element "frame" as false else s
      | .stop "frameset" =>
        if s.phase != .frameset || s.here "html" then return s
        let s := s.pop
        return if s.here "frameset" then s else s.atPhase .afterFrameset
      | .stop "html" => return if s.phase == .afterFrameset then s.atPhase .afterFramesetHtml else s
      | _ => return s

private def breaksOut (t : String) (as : Attrs) :=
  ("b big blockquote body br center code dd div dl dt em embed h1 h2 h3 h4 h5 h6 head hr i img li listing menu meta nobr ol p pre ruby s small span strong strike sub sup table tt u ul var".splitOn " ").contains t ||
  (t == "font" && as.any (fun kv => ["color","face","size"].contains kv.1))

private def leaveForeign (s : State) : State :=
  {s with stack := s.stack.dropWhile fun i =>
    let n := s.atId i
    n.ns != "html" && !mathPoint n && !integration n}

private def foreignStep (s : State) (tok : Token) : State :=
  let n := s.current
  match tok with
  | .start t as sc =>
    if integration n || (mathPoint n && !["mglyph","malignmark"].contains t) ||
       (n.ns == "mathml" && n.tag == "annotation-xml" && t == "svg") then htmlStep 8 s tok
    else if breaksOut t as then htmlStep 8 (leaveForeign s) tok
    else s.foreignElement n.ns t as sc
  | .stop t =>
    match s.stack.find? (fun i => let a := s.atId i; a.ns == "html" || lower a.tag == t) with
    | some id => if (s.atId id).ns == "html" then htmlStep 8 s tok else s.popThrough id
    | none => s
  | .chars v =>
    if mathPoint n || integration n then htmlStep 8 s tok
    else {s.text (v.map clean) with framesetOk := s.framesetOk && Body.allWhite v}
  | .comment v => s.commentAt s.top v
  | _ => s

private def process (s : State) (tok : Token) : State :=
  let tok := if s.skipLF then
      match tok with
      | .chars v => if v.startsWith "\n" then .chars (String.ofList (v.toList.drop 1)) else tok
      | _ => tok
    else tok
  let s := {s with skipLF := false}
  if !s.rawTag.isEmpty then
    match tok with
    | .chars v => s.text v
    | .stop t => if s.here t then s.pop else s
    | _ => s
  else if s.current.ns != "html" then foreignStep s tok
  else htmlStep 8 s tok

-- Replacing an implied body by a frameset can detach an entire subtree.
-- Keep stable IDs during construction; compact only in that rare case.
private def reachable (d : Doc) : Doc :=
  let ids := (subtree d 0).toArray
  let remap := ids.zipIdx.foldl (fun (a : Array Nat) (old,i) => a.setIfInBounds old i) (Array.replicate d.size 0)
  ids.map fun i =>
    let n := node d i
    {n with parent := remap[n.parent]?.getD 0, children := n.children.map fun k => remap[k]?.getD 0}

private def finish (s : State) : Doc := Id.run do
  if s.discarded then return reachable s.doc
  if s.bodyId != 0 || s.phase == .frameset || s.phase == .afterFrameset || s.phase == .afterFramesetHtml then
    return s.doc
  let s := if s.htmlId == 0 then s.htmlOpen else s
  let s := {s with stack := [s.htmlId]}
  let s := if s.headId == 0 then s.headOpen.pop else s
  return s.bodyOpen.doc

-- Table character runs are fostered as a unit if they contain any
-- non-whitespace. A tokenizer error such as </> emits no token and must
-- not flush the run (nor consume the newline lookahead of a pre/textarea).
private def flushText (s : State) : List String → State
  | [] => s
  | [v] => process s (.chars v)
  | vs => process s (.chars (String.join vs.reverse))

private def build : Nat → State → List Char → List String → Doc
  | 0, s, _, vs | _+1, s, [], vs => finish (flushText s vs)
  | f+1, s, cs, vs =>
    let (tok,rest) := Tokenizer.next (f+1) s.rawTag (s.current.ns != "html") cs
    match tok with
    | .ignore => build f s rest vs
    | .chars v =>
      if tableParent s.current then build f s rest (v::vs)
      else build f (process (flushText s vs) tok) rest []
    | _ => build f (process (flushText s vs) tok) rest []

def parse (html : String) : Doc :=
  let cs := Tokenizer.input html
  let d := build cs.length {} cs []
  -- Template contents live in a separate DocumentFragment, not on the
  -- child axis of the template element in the queryable document.
  let tmpl := fun n => isTag n "template" && !(n : Node).children.isEmpty
  if d.any tmpl then reachable (d.map fun n => if tmpl n then {n with children := #[]} else n) else d

end Htmlq.Parser




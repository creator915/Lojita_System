import Htmlq.Types
import Htmlq.Tokenizer
import Htmlq.TreeBuilder
import Htmlq.Body
namespace Htmlq.Context

open Htmlq.Types Htmlq.Tokenizer Htmlq.TreeBuilder

private def sections := ["tbody","thead","tfoot"]
private def cells := ["th","td"]
private def tableScope (s : State) (tags : List String) :=
  s.findScoped tags fun n => isTag n "html" || isTag n "table" || isTag n "template"

private def clearTo (s : State) (tags : List String) : State :=
  {s with stack := s.stack.dropWhile fun i =>
    let n := s.atId i
    !(n.ns == "html" && (tags.contains n.tag || n.tag == "template" || n.tag == "html"))}

private inductive Action where
  | done (s : State)
  | again (s : State) (tok : Token)

private def mode (s : State) : String :=
  let rec find : List Nat → String
    | [] => "body"
    | i::is =>
      let n := s.atId i
      if n.ns != "html" then find is
      else if n.tag == "template" then s.templateModes.headD "template"
      else if sections.contains n.tag then "tbody"
      else if cells.contains n.tag then "td"
      else if ["select","caption","colgroup","tr","table","body","html"].contains n.tag then n.tag
      else find is
  find s.stack

private def fostered (s : State) (tok : Token) : Action :=
  .done {Body.step {s with foster := true} tok with foster := false}

private def inTable (s : State) (tok : Token) : Action := Id.run do
  match tok with
  | .chars v =>
    if tableParent s.current then
      let v := Body.notNull v
      if Body.allWhite v then return .done (s.text v)
      return fostered s (.chars v)
  | .start t as _ =>
    if t == "caption" then return .done (((clearTo s ["table"]).element t as).marker)
    if t == "colgroup" || sections.contains t then return .done ((clearTo s ["table"]).element t as)
    if t == "col" then return .again ((clearTo s ["table"]).element "colgroup") tok
    if t == "tr" || cells.contains t then return .again ((clearTo s ["table"]).element "tbody") tok
    if t == "table" then
      if let some i := tableScope s ["table"] then return .again (s.popThrough i) tok
      return .done s
    if ["style","script","template"].contains t then return .done (Body.step s tok)
    if t == "input" && as.any (fun (k,v) => k == "type" && lower v == "hidden") then
      return .done (s.element t as false)
    if t == "form" then
      if s.formId.isSome || Body.hasTemplate s then return .done s
      return .done {s.element t as false with formId := some s.doc.size}
  | .stop t =>
    if t == "table" then
      if let some i := tableScope s [t] then return .done (s.popThrough i)
      return .done s
    if ["body","html"].contains t || Body.tableTags.contains t then return .done s
    if t == "template" then return .done (Body.closeTemplate s)
  | _ => return .done (Body.step s tok)
  return fostered s tok

private def inSection (s : State) (tok : Token) : Action := Id.run do
  match tok with
  | .start t as _ =>
    if t == "tr" then return .done ((clearTo s sections).element t as)
    if cells.contains t then return .again ((clearTo s sections).element "tr") tok
    if ["caption","col","colgroup"].contains t || sections.contains t then
      if let some i := tableScope s sections then return .again (s.popThrough i) tok
      return .done s
  | .stop t =>
    if sections.contains t then
      if let some i := tableScope s [t] then return .done (s.popThrough i)
      return .done s
    if t == "table" then
      if let some i := tableScope s sections then return .again (s.popThrough i) tok
      return .done s
    if ["body","caption","col","colgroup","html","td","th","tr"].contains t then return .done s
  | _ => pure ()
  return inTable s tok

private def inRow (s : State) (tok : Token) : Action := Id.run do
  match tok with
  | .start t as _ =>
    if cells.contains t then return .done (((clearTo s ["tr"]).element t as).marker)
    if ["tr","caption","col","colgroup"].contains t || sections.contains t then
      if let some i := tableScope s ["tr"] then return .again (s.popThrough i) tok
      return .done s
  | .stop t =>
    if t == "tr" then
      if let some i := tableScope s [t] then return .done (s.popThrough i)
      return .done s
    if t == "table" || sections.contains t then
      if (sections.contains t && (tableScope s [t]).isNone) then return .done s
      if let some i := tableScope s ["tr"] then return .again (s.popThrough i) tok
      return .done s
    if ["body","caption","col","colgroup","html","td","th"].contains t then return .done s
  | _ => pure ()
  return inTable s tok

private def inCell (s : State) (tok : Token) : Action := Id.run do
  match tok with
  | .start t _ _ =>
    if Body.tableTags.contains t then
      if let some i := tableScope s cells then return .again ((s.popThrough i).clearMarker) tok
      return .done s
  | .stop t =>
    if cells.contains t then
      if let some i := tableScope s [t] then return .done ((s.popThrough i).clearMarker)
      return .done s
    if ["body","caption","col","colgroup","html"].contains t then return .done s
    if t == "table" || t == "tr" || sections.contains t then
      if (tableScope s [t]).isNone then return .done s
      if let some i := tableScope s cells then return .again ((s.popThrough i).clearMarker) tok
      return .done s
  | _ => pure ()
  return .done (Body.step s tok)

private def inCaption (s : State) (tok : Token) : Action := Id.run do
  let ends := match tok with | .stop "caption" => true | _ => false
  let forces := match tok with
    | .start t _ _ => Body.tableTags.contains t
    | .stop "table" => true
    | _ => false
  if ends || forces then
    if let some i := tableScope s ["caption"] then
      let s := (s.popThrough i).clearMarker
      return if ends then .done s else .again s tok
    return .done s
  if let .stop t := tok then
    if ["body","col","colgroup","html","tbody","td","tfoot","th","thead","tr"].contains t then return .done s
  return .done (Body.step s tok)

private def inCols (s : State) (tok : Token) : Action :=
  match tok with
  | .start "col" as _ => .done (s.element "col" as false)
  | .start "html" _ _ | .start "template" _ _ | .stop "template" => .done (Body.step s tok)
  | .stop "col" => .done s
  | .stop "colgroup" => .done (if s.here "colgroup" then s.pop else s)
  | .chars v =>
    let cs := v.toList
    let s := s.text (String.ofList (cs.takeWhile asciiWhite))
    let rest := String.ofList (cs.dropWhile asciiWhite)
    if rest.isEmpty || !s.here "colgroup" then .done s else .again s.pop (.chars rest)
  | .comment _ | .ignore | .doctype _ _ _ => .done (Body.step s tok)
  | _ => if s.here "colgroup" then .again s.pop tok else .done s

private def inSelect (s : State) (tok : Token) : Action := Id.run do
  let select := s.stack.find? (fun i => isTag (s.atId i) "select")
  let tableTok := match tok with
    | .start t _ _ => t == "table" || t == "caption" || t == "tr" || cells.contains t || sections.contains t
    | .stop t => (t == "table" || t == "caption" || t == "tr" || cells.contains t || sections.contains t) &&
        (tableScope s [t]).isSome
    | _ => false
  if tableTok && (tableScope s ["table"]).isSome then
    if let some i := select then return .again (s.popThrough i) tok
  match tok with
  | .chars v => return .done (s.text (Body.notNull v))
  | .start "option" as _ => return .done ((if s.here "option" then s.pop else s).element "option" as)
  | .start "optgroup" as _ =>
    let s := if s.here "option" then s.pop else s
    let s := if s.here "optgroup" then s.pop else s
    return .done (s.element "optgroup" as)
  | .stop "option" => return .done (if s.here "option" then s.pop else s)
  | .stop "optgroup" =>
    let s := if s.here "option" && s.pop.here "optgroup" then s.pop else s
    return .done (if s.here "optgroup" then s.pop else s)
  | .start "select" _ _ | .stop "select" =>
    return .done (select.elim s fun i => s.popThrough i)
  | .start "input" _ _ | .start "keygen" _ _ | .start "textarea" _ _ =>
    return select.elim (.done s) fun i => .again (s.popThrough i) tok
  | .start "html" _ _ | .start "script" _ _ | .start "template" _ _ | .stop "template" | .comment _ =>
    return .done (Body.step s tok)
  | _ => return .done s

private def inTemplate (s : State) (tok : Token) : Action :=
  match tok with
  | .start t _ _ =>
    if ["base","basefont","bgsound","link","meta","noframes","script","style","template","title"].contains t then
      .done (Body.step s tok)
    else
      let m := if t == "caption" || t == "colgroup" || sections.contains t then "table"
        else if t == "col" then "colgroup" else if t == "tr" then "tbody"
        else if cells.contains t then "tr" else "body"
      .again {s with templateModes := m :: s.templateModes.drop 1} tok
  | .stop t => .done (if t == "template" then Body.closeTemplate s else s)
  | _ => .done (Body.step s tok)

private def applyMode : Nat → State → Token → State
  | 0, s, _ => s
  | fuel+1, s, tok =>
    if !s.contextual then Body.step s tok else
    let action := match mode s with
      | "table" => inTable s tok
      | "tbody" => inSection s tok
      | "tr" => inRow s tok
      | "td" => inCell s tok
      | "colgroup" => inCols s tok
      | "caption" => inCaption s tok
      | "select" => inSelect s tok
      | "template" => inTemplate s tok
      | _ => Action.done (Body.step {s with contextual := Body.hasTemplate s} tok)
    match action with
    | .done s => s
    | .again s tok => applyMode fuel s tok

def step (s : State) (tok : Token) := applyMode 16 s tok

end Htmlq.Context



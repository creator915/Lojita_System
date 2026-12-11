import Std
import Ag.Syntax
namespace Ag.Markup
open Ag.Syntax

abbrev Chars := List Char

def skipWs (xs : Chars) (p : Pos) : Chars × Pos :=
  let (ws,r) := xs.span Char.isWhitespace
  (r,move p ws)

def untilCurly (fuel depth : Nat) (cs : Chars) (acc : Chars) : Chars × Chars × Bool :=
  match fuel,cs with
  | 0,_ | _,[] => (acc.reverse,cs,false)
  | m+1,c::r =>
    if c == '}' && depth == 0 then (acc.reverse,r,true)
    else if ['\'','"','`'].contains c then
      let (s,t) := quoted [c] r
      let take := c::s++t.take 1
      untilCurly m depth (t.drop 1) (take.reverse ++ acc)
    else if c == '/' && r.head? == some '*' then
      let (s,t) := takeUntil ['*','/'] (r.drop 1)
      let take := ['/','*'] ++ s ++ t.take 2
      untilCurly m depth (t.drop 2) (take.reverse ++ acc)
    else untilCurly m (if c == '{' then depth+1 else if c == '}' then depth-1 else depth) r (c::acc)

def brace (fuel : Nat) (p : Pos) (r : Chars) : N × Chars :=
  let (s,t,closed) := untilCurly fuel 0 r []
  let op := atom "{" ['{'] false p
  let sub := atom "@jsxInner" s true op.b
  (node "jsx_expression" ([op] ++ (if s.isEmpty then [] else [sub]) ++
    (if closed then [atom "}" ['}'] false sub.b] else [])),t)

def jsxName (p : Pos) (v : Chars) (prop : Bool) : N :=
  let (first,tailC) := v.span (fun c => c != '.' && c != ':')
  let h := atom (if prop then "property_identifier" else "identifier") first true p
  let step := fun (n : N) (seg : Char × String) =>
    let op := atom (String.singleton seg.1) [seg.1] false n.b
    node (if seg.1 == ':' then "jsx_namespace_name" else "member_expression")
      [n,op,atom (if seg.1 == ':' then "identifier" else "property_identifier") seg.2.toList true op.b]
  let (xs,op,w) := tailC.foldl (fun (st : List (Char × String) × Char × Chars) c =>
    if c == '.' || c == ':' then
      ((if st.2.2.isEmpty then st.1 else (st.2.1,String.ofList st.2.2.reverse)::st.1),c,[])
    else (st.1,st.2.1,c::st.2.2)) ([],'.',[])
  let segs := if w.isEmpty then xs else (op,String.ofList w.reverse)::xs
  segs.reverse.foldl step h

def nameEnd (c : Char) :=
  c.isWhitespace || ['>','<','/','=','{','}', '\'','"'].contains c

def attrValue (fuel : Nat) (jsx : Bool) (cs : Chars) (p : Pos) : Option (N × Chars) :=
  match cs with
  | [] => none
  | c::r =>
    if jsx && c == '{' then some (brace fuel p r)
    else if c == '"' || c == '\'' then
      let (s,t) := takeUntil [c] r
      let a := atom (String.singleton c) [c] false p
      let v := atom (if jsx then "string_fragment" else "attribute_value") s true a.b
      some (node (if jsx then "string" else "quoted_attribute_value")
        ([a] ++ (if s.isEmpty then [] else [v]) ++
        (if t.isEmpty then [] else [atom (String.singleton c) [c] false v.b])), t.drop 1)
    else
      let (chars,rest) := cs.span (fun ch => !ch.isWhitespace && ch != '>')
      if chars.isEmpty then none else some (atom "attribute_value" chars true p,rest)

def attrs (fuel : Nat) (jsx : Bool) (xs : Chars) (a : Pos) (acc : List N)
    : Option (List N × Chars × Bool) :=
  let (cs,p) := skipWs xs a
  match fuel, cs with
  | 0,_ | _,[] => none
  | _+1,'>'::t => some ((atom ">" ['>'] false p :: acc).reverse,t,false)
  | _+1,'/'::'>'::t => some ((atom "/>" ['/','>'] false p :: acc).reverse,t,true)
  | m+1,'{'::t => if jsx then
      let (n,r) := brace m p t
      attrs m jsx r n.b (n::acc) else none
  | m+1,_ => do
    let (key,r) := cs.span (!nameEnd ·)
    if key.isEmpty then none else
      let k := if jsx then jsxName p key true else atom "attribute_name" key true p
      let (t,q) := skipWs r k.b
      let (nv,next) ← if t.head? == some '=' then do
           let eq := atom "=" ['='] false q
           let (rest,newPos) := skipWs (t.drop 1) eq.b
           let (val,more) ← attrValue m jsx rest newPos
           some ([k,eq,val],more)
        else some ([k],r)
      let n := node (if jsx then "jsx_attribute" else "attribute") nv
      attrs m jsx next n.b (n::acc)

structure Entry where
  tag : String
  op : N
  before : List N

def element (jsx : Bool) (n : N) (kids : List N) (cl : Option N) (stop : Pos) : N :=
  let kind := if jsx then "jsx_element" else
    let nm := (n.cs[1]?.map N.v).getD ""
    if ["script","style"].contains nm.toLower then nm.toLower ++ "_element" else "element"
  let e := node kind ([n] ++ kids ++ cl.toList)
  .mk {e.d with b := stop} e.cs

def closePending (jsx : Bool) (p : Pos) (acc : List N) : List Entry → List N
  | [] => acc
  | e::s => closePending jsx p (element jsx e.op acc.reverse none p :: e.before) s

def closeTag (jsx : Bool) (cl : N) (name : String) (acc : List N) :
    List Entry → List Entry × List N
  | [] => ([],cl :: acc)
  | e::es =>
    if (if jsx then e.tag == name else e.tag.toLower == name.toLower) then
      (es,element jsx e.op acc.reverse (some cl) cl.b :: e.before)
    else closeTag jsx cl name (element jsx e.op acc.reverse none cl.a :: e.before) es

def textNode (jsx : Bool) (cs : Chars) (p : Pos) : Option N :=
  if jsx then
    if cs.all Char.isWhitespace && cs.contains '\n' then none else some (atom "jsx_text" cs true p)
  else
    let (sp,r) := cs.span Char.isWhitespace
    let body := (r.reverse.dropWhile Char.isWhitespace).reverse
    if body.isEmpty then none else some (atom "text" body true (move p sp))

def parsePieces (fuel : Nat) (jsx onlyOne : Bool) (cs : Chars) (p : Pos)
    (stack : List Entry) (acc : List N) : Option (List N × Chars) :=
  if onlyOne && stack.isEmpty && !acc.isEmpty then some (acc.reverse,cs)
  else match fuel,cs with
  | 0, _ | _, [] => if onlyOne && !stack.isEmpty then none
    else some ((closePending jsx p acc stack).reverse,cs)
  | m+1, '<'::rest => do
    if ['!','-','-'].isPrefixOf rest then
      let (s,t) := takeUntil ['-','-','>'] (rest.drop 3)
      let n := atom "comment" (['<','!','-','-'] ++ s ++ t.take 3) true p
      parsePieces m jsx onlyOne (t.drop 3) n.b stack (n::acc)
    else if !jsx && rest.head? == some '!' then
      let (s,t) := takeUntil ['>'] rest
      let n := atom "doctype" ('<' :: (s++t.take 1)) true p
      parsePieces m jsx onlyOne (t.drop 1) n.b stack (n::acc)
    else
      let close := rest.head? == some '/'
      let op := if close then atom "</" ['<','/'] false p else atom "<" ['<'] false p
      let t := if close then rest.drop 1 else rest
      let (v,r) := t.span (!nameEnd ·)
      let nm := String.ofList v
      if v.isEmpty && (!jsx || t.head? != some '>') then none else
        let nameN := if jsx then jsxName op.b v false else atom "tag_name" v true op.b
        let first := [op] ++ (if v.isEmpty then [] else [nameN])
        let (all,rem,self) ← attrs m jsx r (move op.b v) first.reverse
        let k := if jsx then
             (if close then "jsx_closing_element" else if self then "jsx_self_closing_element" else "jsx_opening_element")
           else if close then "end_tag" else if self then "self_closing_tag" else "start_tag"
        let tag := node k all
        let (stack,acc) := if !jsx && !close then
          match stack with
          | e::es =>
            let old := e.tag.toLower
            let newTag := nm.toLower
            let voidTag := ["area","base","br","col","embed","hr","img","input","link","meta","param","source","track","wbr"].contains old
            if voidTag || old == newTag && ["li","dt","dd","p","th","td","tr","option"].contains old ||
                old == "p" && ["div","ul","ol","article","section","h1","h2","form","table"].contains newTag then
              (es,element false e.op acc.reverse none p :: e.before) else (stack,acc)
          | [] => (stack,acc)
          else (stack,acc)
        if close then
          let (st,out) := closeTag jsx tag nm acc stack
          parsePieces m jsx onlyOne rem tag.b st out
        else if self then
          let el := if jsx then tag else node "element" [tag]
          parsePieces m jsx onlyOne rem tag.b stack (el :: acc)
        else if !jsx && ["script","style"].contains nm.toLower then
          let (body,rr) := takeUntil ("</"++nm).toList rem
          let rb := atom "raw_text" body true tag.b
          parsePieces m jsx onlyOne rr rb.b (⟨nm,tag,acc⟩ :: stack) (if body.isEmpty then [] else [rb])
        else parsePieces m jsx onlyOne rem tag.b (⟨nm,tag,acc⟩ :: stack) []
  | m+1,c::rest =>
    if jsx && c == '{' then
      let (n,rr) := brace m p rest
      parsePieces m jsx onlyOne rr n.b stack (n::acc)
    else if c == '&' && (rest.takeWhile (fun x => x.isAlphanum || x == '#')).length > 0 then
      let (a,t) := rest.span (fun x => x.isAlphanum || x == '#')
      let hasSemi := t.head? == some ';'
      let vals := '&':: (a ++ (if hasSemi then [';'] else []))
      let n := atom (if jsx then "html_character_reference" else "entity") vals true p
      parsePieces m jsx onlyOne (if hasSemi then t.drop 1 else t) n.b stack (n::acc)
    else
      let (v,t) := rest.span (fun x => x != '<' && x != '&' && (!jsx || x != '{'))
      let n := textNode jsx (c::v) p
      parsePieces m jsx onlyOne t (move p (c::v)) stack (n.toList ++ acc)

def htmlTree (s : String) : N :=
  let pos := move {} s.toList
  let xs := (parsePieces (s.length + 4) false false s.toList {} [] []).map Prod.fst
  let cs := xs.getD [tok "ERROR" s true {} pos]
  .mk { k := "document", a := (cs.head?.map N.a).getD pos, b := pos } cs

def mixLoop (fuel : Nat) (l : String) (cs : Chars) (p : Pos) (rx : Bool) (acc : List N) : List N :=
  match fuel,cs with
  | 0,_ | _,[] => acc.reverse
  | m+1,c::t =>
    if c.isWhitespace then mixLoop m l t (bump p c) rx acc else
    let shape := if c == '<' && rx && ((t.headD ' ').isAlpha || t.head? == some '>' || t.head? == some '$') then
      (parsePieces (m+2) true true cs p [] []).bind (fun (ns,rest) => ns.head?.map (·,rest))
      else none
    let (n,rest) := shape.getD (lexStep l rx p c t)
    mixLoop m l rest n.b (if n.k.endsWith "comment" then rx else nextRx n) (n::acc)

def codeLex (l s : String) (p : Pos := {}) : List N :=
  if ["js","tsx"].contains l && s.contains '<' then mixLoop (s.length+1) l s.toList p true []
  else lex l s p

end Ag.Markup

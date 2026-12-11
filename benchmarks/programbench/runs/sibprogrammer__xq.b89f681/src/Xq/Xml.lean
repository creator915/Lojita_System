import Xq.Types
import Xq.Scan
import Xq.Charset
import Xq.XmlLex
namespace Xq.Xml
open Xq.Types Xq.Scan Xq.XmlLex

structure Tokens where
  list : List Tok
  error : Option String := none
  deriving Inhabited

def lastLine (t : Tok) := t.line + (t.raw.toList.count '\n')

def popStop (t : Tok) (n : String) : Tok := {t with name := n, raw := "</" ++ n ++ ">"}

def showNs (p : String) := if p == "" then "\"\"" else p

def closeTags (strict : Bool) (t : Tok) : List Tok → List Tok → List Tok × List Tok × Option String
  | [], acc => ([], acc, some (syntaxMsg (lastLine t) ("unexpected end element </" ++ xlocal t.name ++ ">")))
  | h :: hs, acc =>
    if xlocal h.name != xlocal t.name then
      if strict then (h::hs,acc,some (syntaxMsg (lastLine t) ("element <" ++ xlocal h.name ++ "> closed by </" ++ xlocal t.name ++ ">")))
      else closeTags strict t hs (popStop t h.name :: acc)
    else if xpfx h.name != xpfx t.name then
      (h::hs,acc,some (syntaxMsg (lastLine t) ("element <" ++ xlocal h.name ++ "> in space " ++ xpfx h.name ++
        " closed by </" ++ xlocal t.name ++ "> in space " ++ showNs (xpfx t.name))))
    else (hs,t::acc,none)

def nsBound (p : String) (t : Tok) (stack : List Tok) : Bool :=
  p == "" || p == "xml" || (t::stack).any (fun tag => tag.attrs.any (fun (k,_) => k == "xmlns:" ++ p))

def parseTokens (s : String) (strict : Bool) : Tokens :=
  let a := s.toList.toArray
  let rec loop : Nat → Nat → Nat → List Tok → List Tok → Tokens
    | 0, _, line, stack, acc => ⟨acc.reverse,if stack.isEmpty then none else some (syntaxMsg line "unexpected EOF")⟩
    | f+1, i, line, stack, acc =>
      if i >= a.size then ⟨acc.reverse, if stack.isEmpty then none else some (syntaxMsg line "unexpected EOF")⟩ else
      match readTok a i strict with
      | .error msg => ⟨acc.reverse,some msg⟩
      | .ok (tok,j) =>
        let t := {tok with line}
        let ln := lastLine t
        match t.kind with
        | .start =>
          let p := xpfx t.name
          if strict && !nsBound p t stack then ⟨acc.reverse, some ("xmlquery: invalid XML document, namespace " ++ p ++ " is missing")⟩
          else loop f j ln (if t.single then stack else t::stack) (t::acc)
        | .stop =>
          let (next,rev,err) := closeTags strict t stack acc
          if err.isSome then ⟨rev.reverse,err⟩ else loop f j ln next rev
        | .pi =>
          let enc := if t.name == "xml" then pseudoAttr t.value "encoding" else ""
          if !Xq.Charset.supports enc strict then
            ⟨acc.reverse,some ("xml: opening charset \"" ++ enc ++ "\": " ++
               (if strict then "unsupported charset: \"" ++ enc ++ "\"" else "ianaindex: invalid encoding name"))⟩
          else loop f j ln stack (t::acc)
        | _ => loop f j ln stack (t::acc)
  loop (a.size+1) 0 1 [] []

abbrev Frame := Tok × List Node

def document (ts : List Tok) (resolve : Bool := false) : Node :=
  let rec loop : List Tok → List Frame → List Node → List Node
    | [], _, ns => ns.reverse
    | t :: more, stack, ns =>
      match t.kind with
      | .start =>
        let tag := if resolve && xpfx t.name != "" && !nsBound (xpfx t.name) t (stack.map Prod.fst) then
          {t with name := xlocal t.name} else t
        if !tag.single then loop more ((tag,[])::stack) ns else
          let n := Node.mk tag []
          match stack with
          | [] => loop more [] (n::ns)
          | (h,cs)::parents => loop more ((h,n::cs)::parents) ns
      | .stop =>
        match stack with
        | [] => loop more [] ns
        | (h,cs)::parents =>
          let n := Node.mk h cs.reverse
          match parents with
          | [] => loop more [] (n::ns)
          | (k,ks)::rest => loop more ((k,n::ks)::rest) ns
      | _ =>
        let n := Node.mk t []
        match stack with
        | [] => loop more [] (n::ns)
        | (h,cs)::parents => loop more ((h,n::cs)::parents) ns
  .mk {kind := .doc} (loop ts [] [])

def parseDoc (s : String) (strict : Bool) : Except String Node :=
  let ts := parseTokens s strict
  match ts.error with
  | some m => .error m
  | none =>
    if !ts.list.any (·.kind == .start) then .error "xmlquery: invalid XML document" else
    .ok (document ts.list (!strict))

end Xq.Xml

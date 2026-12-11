import Xq.Types
import Xq.XmlLex
namespace Xq.XmlNames
open Xq.Types Xq.XmlLex

abbrev Env := List (String × String)

def xmlURI := "http://www.w3.org/XML/1998/namespace"

def bindDecl (env : Env) (a : String × String) : Env :=
  if a.1 == "xmlns" then ("",a.2)::env
  else if a.1.startsWith "xmlns:" then (xlocal a.1,a.2)::env
  else env

def uriOf (ns : Env) (k : String) (attr : Bool) : String :=
  let p := xpfx k
  if p == "xml" then xmlURI
  else if p == "" && attr then ""
  else (ns.lookup p).getD p

def spell (display : Env) (uri k : String) : String :=
  let p := (display.lookup uri).getD uri
  if uri.isEmpty || p.isEmpty then xlocal k else p ++ ":" ++ xlocal k

def attrStep (scope : Env) (st : Env × Attrs) (a : String × String) : Env × Attrs :=
  let (k,v) := a
  if k == "xmlns" then ((v,"")::st.1, a::st.2)
  else if k.startsWith "xmlns:" then
    let book := if (st.1.lookup v).getD "" == "" then (v,xlocal k)::st.1 else st.1
    (book,a::st.2)
  else (st.1,(spell st.1 (uriOf scope k true) k, v)::st.2)

def rewrite (ts : List Tok) : List Tok :=
  let rec loop : List Tok → List Env → Env → List Tok → List Tok
    | [], _, _, acc => acc.reverse
    | t::rest, scopes, book, acc =>
      let current := scopes.headD []
      match t.kind with
      | .start =>
        let entered := t.attrs.foldl bindDecl current
        let (book,attrs) := t.attrs.foldl (attrStep entered) (book,[])
        let name := spell book (uriOf entered t.name false) t.name
        loop rest (if t.single then scopes else entered::scopes) book ({t with name, attrs := attrs.reverse}::acc)
      | .stop =>
        let name := spell book (uriOf current t.name false) t.name
        loop rest (scopes.drop 1) book ({t with name}::acc)
      | _ => loop rest scopes book (t::acc)
  loop ts [] [(xmlURI,"xml")] []

end Xq.XmlNames

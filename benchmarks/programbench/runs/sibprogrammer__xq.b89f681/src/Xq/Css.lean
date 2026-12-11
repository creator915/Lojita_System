import Xq.Types
import Xq.CssDom
import Xq.CssMatch
import Xq.CssQuery
namespace Xq.Css

open Xq.Types

def trimSpace (s : String) :=
  let space := fun (c : Char) =>
    let n := c.toNat
    (9 <= n && n <= 13) || n == 32 || n == 0x85 || n == 0xa0 || n == 0x1680 ||
    (0x2000 <= n && n <= 0x200a) || n == 0x2028 || n == 0x2029 || n == 0x202f ||
    n == 0x205f || n == 0x3000
  String.ofList (((s.toList.dropWhile space).reverse.dropWhile space).reverse)

def escapeText (s : String) : String :=
  s.foldl (fun acc c =>
    match c with
    | '&' => acc ++ "&amp;"
    | '<' => acc ++ "&lt;"
    | '>' => acc ++ "&gt;"
    | '"' => acc ++ "&#34;"
    | '\'' => acc ++ "&#39;"
    | _ => acc.push c) ""

/-- A selected element's *contents* are serialized on their own before being
    placed back between the selected start/end tags. This escapes text that
    would have been literal had its raw-text parent been serialized with it.
    RCDATA, unlike raw text, decodes that escape layer on the formatter pass. -/
def fragment (n : Node) : Node :=
  if n.tok.single && CssDom.voidName n.name then
    .mk {kind := .doc} [n, .mk {kind := .stop, name := n.name} []]
  else if CssDom.rawTag n.name && !CssDom.rcdata n.name then
    let cs := n.kids.map fun c =>
      if c.kind == .txt then
        let escaped := escapeText c.value
        .mk {c.tok with value := escaped, raw := escaped} []
      else c
    .mk n.tok cs
  else n

def rendered (render : Node → Result) (n : Node) : Result :=
  let r := render (fragment n)
  if r.code != 0 || r.out.isEmpty || r.out.endsWith "\n" then r else {r with out := r.out ++ "\n"}

def one (o : Opts) (render : Node → Result) (n : Node) :=
  if !o.attr.isEmpty then ok (((CssMatch.attr? n o.attr).getD "") ++ "\n")
  else if o.node then rendered render n
  else ok (trimSpace n.text ++ "\n")

def run (o : Opts) (ts : List Tok) (render : Node → Result) : Result :=
  match CssQuery.compile o.query with
  | none => ok ""
  | some test =>
    (CssMatch.allElements (CssDom.document ts)).foldl (fun r p =>
      match p with
      | [] => r
      | m :: _ =>
        if r.code != 0 || !test p then r else
        let part := one o render m.node
        {out := r.out ++ part.out, err := r.err ++ part.err, code := part.code}) (ok "")

end Xq.Css

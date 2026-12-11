import Xq.Types
import Xq.Codec
import Xq.Xml
import Xq.XmlNames
import Xq.Format
import Xq.HtmlLex
import Xq.JsonFmt
import Xq.Json
import Xq.XPath
import Xq.Css
import LojitaCtx.Posix.Types
namespace Xq.Convert
open Xq.Types LojitaCtx.Posix

def renderSelected (layout : Opts) (n : Node) : Result :=
  let r := Xq.Format.formatXml layout (Xq.XmlNames.rewrite n.tokens)
  if r.code == 2 then {out := r.out ++ (fail "XPath error: runtime error: index out of range [1] with length 1").out, written := r.out.length, code := 1}
  else r

def run (o : Opts) (bs : Bytes) : Result := Id.run do
  let hdr := (Xq.Codec.latinString (bs.take 10)).toLower
  let jsonInput := hdr.contains '{' || hdr.contains '['
  let autoHtml := hdr.contains "html" || hdr.contains "<!d" || hdr.contains "<body"
  let layout := {o with compact := o.indent == 0 && !o.tab}
  if !o.xpath.isEmpty || !o.extract.isEmpty then
    match Xq.Xml.parseDoc (Xq.Codec.xmlString bs false) false with
    | .error m => return fail m
    | .ok doc => return Xq.XPath.run o doc (renderSelected layout)
  if !o.query.isEmpty then
    return Xq.Css.run o (Xq.HtmlLex.lex (Xq.Codec.utf8 bs)) (fun n => Xq.Format.formatHtml layout n.tokens)
  if o.json then
    if jsonInput then return Xq.Json.fromJson o (Xq.Codec.utf8 bs)
    if bs.isEmpty then return Xq.Json.run o (.mk {kind := .doc} [])
    match Xq.Xml.parseDoc (Xq.Codec.xmlString bs true) true with
    | .error m => return fail ("error while parsing XML: " ++ m)
    | .ok doc => return Xq.Json.run o doc
  if o.html then return Xq.Format.formatHtml layout (Xq.HtmlLex.lex (Xq.Codec.utf8 bs))
  if jsonInput then return Xq.JsonFmt.format o (Xq.Codec.utf8 bs)
  if autoHtml then return Xq.Format.formatHtml layout (Xq.HtmlLex.lex (Xq.Codec.utf8 bs))
  if bs.isEmpty then return fail "unknown content type: 3"
  let ts := Xq.Xml.parseTokens (Xq.Codec.xmlString bs false) false
  if let some m := ts.error then
    let partialResult := Xq.Format.formatXmlPrefix layout (Xq.XmlNames.rewrite ts.list)
    if partialResult.code != 0 then return partialResult
    let pre := if o.inPlace then "" else partialResult.out
    return { code := 1, out := pre ++ (fail m).out, written := pre.length }
  return Xq.Format.formatXml layout (Xq.XmlNames.rewrite ts.list)

end Xq.Convert

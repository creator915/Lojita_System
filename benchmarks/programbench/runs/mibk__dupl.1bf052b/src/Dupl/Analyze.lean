import Dupl.Types
import Dupl.Lex
import Dupl.Expr
import Dupl.Parse
import Dupl.Directives
import Dupl.ScanErrors
namespace Dupl.Analyze
open Dupl.Types

private def normalized (ts : Toks) : Toks := ts.map fun t =>
  if t.tag == "literal" && t.val.startsWith "`" && t.val.contains '\r' then
    let v := t.val.replace "\r" ""
    {t with val := v, hi := t.lo + v.utf8ByteSize}
  else t

def tree (src : Source) : Except String Node :=
  Dupl.Directives.applyMap src <|
    match Dupl.Lex.scan src with
    | .ok ts => Dupl.Parse.parse Dupl.Expr.ops src (normalized ts)
    | .error err => .error (Dupl.ScanErrors.message Dupl.Expr.ops src err)

end Dupl.Analyze

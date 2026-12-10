import Sd.Types
import Sd.Cli
import Sd.Pattern
import Sd.Matcher
import Sd.Literal
import Sd.Subst
import Sd.Files
import Sd.Driver
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
namespace Sd.Main
open Sd.Types LojitaCtx.Posix

private def literalTransform (n : Sd.Literal.Needle) (tmpl : Sd.Subst.Template) (limit : Nat) :=
  let key := n.data
  let fake : Hit := ⟨0,key.size,#[some (0,key.size)]⟩
  let repl := Sd.Subst.render tmpl key [fake]
  fun input => Sd.Literal.replace n repl input limit

private def transformer (opts : Options) : Except String (ByteArray → ByteArray) := do
  match Sd.Pattern.compile opts with
  | .error patternError =>
    -- Ambiguous replacement syntax is diagnosed before a malformed pattern.
    let _ ← Sd.Subst.compile opts ⟨.epsilon,0,[]⟩
    throw patternError
  | .ok pat =>
    let tmpl ← Sd.Subst.compile opts pat
    if let some key := Sd.Literal.ofExpr? pat.expr then
      return literalTransform key tmpl opts.limit
    return fun input => Sd.Subst.finish input <|
      Sd.Matcher.foldHits pat input opts.limit {} (Sd.Subst.pushHit tmpl input)

def select (args : List Bytes) : PosixMachine CoreCaps Sd.Files.State UInt32 :=
  match args.mapM (fun bs => String.fromUTF8? bs.toByteArray) with
  | none => Sd.Files.emit 2 "" "error: invalid UTF-8 was detected in one or more arguments\n"
  | some ss => match Sd.Cli.parse ss with
    | .exit c out err => Sd.Files.emit c out err
    | .run opts => match transformer opts with
      | .error e => Sd.Files.emit 1 "" e
      | .ok f => Sd.Files.run opts f

def app := Sd.Driver.launch select

end Sd.Main

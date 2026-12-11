import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import Hush.Types
import Hush.CmdFS
import Hush.Glob
import Hush.Raw
namespace Hush.CmdWords
open LojitaCtx.Posix Hush.Types Hush.CmdFS

abbrev Resolver := String → Except String (List String)

-- Only the lexer may introduce wildcard operators. A '*' arriving from a quoted
-- literal or from a variable is an ordinary character, including next to a glob.
inductive Atom where
  | ch (c : Char)
  | star
  | one
  deriving BEq, Inhabited

abbrev Pat := List Atom
private def literal (s : String) : Pat := s.toList.map Atom.ch

def varName (s : String) : String :=
  if s.startsWith "${" && s.endsWith "}" then ((s.drop 2).dropEnd 1).toString
  else if s.startsWith "$" then (s.drop 1).toString else s

private def extend (base add : List Pat) : List Pat :=
  add.flatMap fun suf => base.map (· ++ suf)

private def build (env : Env) (resolve : Resolver) (base : List Pat) :
    List Node → Except Diag (List Pat)
  | [] => .ok base
  | frag :: rest => do
    let choices ← match frag.tag with
      | "var" => match resolve (varName frag.val) with
        | .ok xs => .ok (xs.map literal)
        | .error msg => .error ⟨frag.pos, msg⟩
      | "star" => .ok [[.star]]
      | "one" => .ok [[.one]]
      | "home" => .ok [literal ((envVal env "HOME").getD "~")]
      | "eq" => .ok [[.ch '=']]
      | _ => .ok [literal frag.val]
    build env resolve (extend base choices) rest

def wordPatterns (env : Env) (resolve : Resolver) (w : Node) : Except Diag (List Pat) :=
  if w.kids.isEmpty then
    .ok [literal (if w.val == "\"\"" || w.val == "''" then "" else w.val)]
  else build env resolve [[]] w.kids

def plain (p : Pat) : String := String.ofList (p.map fun
  | .ch c => c | .star => '*' | .one => '?')

private def wild (p : Pat) := p.any fun | .ch _ => false | _ => true

private def escapedPat (p : Pat) : String := String.join (p.map fun
  | .one => "?"
  | .star => "*"
  | .ch c =>
    if ['*','?','[',']'].contains c then "[" ++ String.singleton c ++ "]"
    else String.singleton c)

private def patDiag (p : Pat) (pos : Pos) : Diag :=
  let s := plain p
  let dbg := String.join (s.toList.map fun c =>
    if Hush.Raw.marked c then "\\x" ++ (Hush.Raw.hex (c.toNat % 256)).toUpper
    else Hush.Raw.escape (String.singleton c))
  ⟨pos, "pattern (\"" ++ dbg ++ "\") has invalid UTF-8"⟩

private def expandList (cmdPos : Pos) : List Pat → Act (Except Diag (List String))
  | [] => pure (.ok [])
  | p::ps => do
    let xs ← if wild p then do
        let pat := escapedPat p
        if pat.toList.any Hush.Raw.marked then return .error (patDiag p cmdPos)
        match ← (Hush.Glob.paths pat).run with
        | .error _ => return .error (patDiag p cmdPos)
        | .ok names => pure (names.map fun z => if z.startsWith "/" then z else "./" ++ z)
      else pure [plain p]
    return (← expandList cmdPos ps).map (xs ++ ·)

def expandWord (env : Env) (resolve : Resolver) (w : Node) (cmdPos : Pos) : Act (Except Diag (List String)) := do
  match wordPatterns env resolve w with
  | .error e => return .error e
  | .ok pats => expandList cmdPos pats

def expandOne (env : Env) (resolve : Resolver) (w : Node) (cmdPos : Pos) (role : String) :
    Act (Except Diag String) := do
  match wordPatterns env resolve w with
  | .error d => return .error d
  | .ok pats =>
    if pats.length != 1 then
      return .error ⟨w.pos,role ++ " expansion resulted in " ++ toString (pats.length-1) ++ " items"⟩
    match ← expandList cmdPos pats with
    | .ok [v] => return .ok v
    | .ok vs => return .error ⟨cmdPos, (if role == "env" then "env variable" else role) ++ " expansion resulted in " ++ toString vs.length ++ " items"⟩
    | .error e => return .error e

-- Environment assignments are recognized from unquoted '=' fragments only, and
-- only in prefix position. '=' after the program name is passed as an argument.
def envAssignment (n : Node) : Option (String × Node) := do
  let keyParts := n.kids.takeWhile (·.tag != "eq")
  let eq :: rhs := n.kids.drop keyParts.length | none
  if eq.tag != "eq" || !(keyParts.all (·.tag == "lit")) then none
  else
    let key := String.join (keyParts.map Node.val)
    if !key.isEmpty && n.val.startsWith (key ++ "=") then
      some (key, Node.mk "word" "" n.pos rhs)
    else none

end Hush.CmdWords


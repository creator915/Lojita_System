import Std
namespace Ag.Glob

def stripDot (path : String) : String :=
  String.intercalate "/" ((path.splitOn "/").filter (· != "."))

def normalize (p : String) : String :=
  let p := stripDot p
  if p.isEmpty then "." else if p != "/" then (p.dropEndWhile (· == '/')).toString else p

def join (a b : String) : String :=
  if b.startsWith "/" || a == "" || a == "." then b
  else if a.endsWith "/" then a ++ b else a ++ "/" ++ b

def dir (p : String) : String :=
  let d := String.intercalate "/" (p.splitOn "/").dropLast
  if d.isEmpty then (if p.startsWith "/" then "/" else ".") else d

def absolute (cwd p : String) : String :=
  let comps := ((join cwd p).splitOn "/").foldl (fun (xs : List String) x =>
    if x == "." || x == "" then xs else if x == ".." then xs.drop 1 else x :: xs) []
  "/" ++ String.intercalate "/" comps.reverse

inductive Atom where
  | charLit (c : Char)
  | anyOne | star | deep | dirs
  | cls (neg : Bool) (chars : List Char)
  deriving Inhabited

private def classHas (c : Char) : List Char → Bool
  | a :: '-' :: b :: cs => (a ≤ c && c ≤ b) || classHas c cs
  | a :: cs => a == c || classHas c cs
  | [] => false

private def lex (fuel : Nat) (xs : List Char) : List Atom :=
  match fuel,xs with
  | n+1, '*' :: '*' :: '/' :: tail => .dirs :: lex n tail
  | n+1, '*' :: '*' :: tail => .deep :: lex n tail
  | n+1, '*' :: tail => .star :: lex n tail
  | n+1, '?' :: tail => .anyOne :: lex n tail
  | n+1, '\\' :: c :: tail => .charLit c :: lex n tail
  | n+1, '[' :: tail =>
    let body := tail.takeWhile (· != ']')
    let rem := tail.drop (body.length + 1)
    if body.head? == some '!' || body.head? == some '^'
    then .cls true (body.drop 1) :: lex n rem
    else .cls false body :: lex n rem
  | n+1, c :: tail => .charLit c :: lex n tail
  | _, _ => []

private def advance (s : Array Char) (a : Atom) (prev : Array Bool) : Array Bool := Id.run do
  let mut next := #[false]
  match a with
  | .star | .dirs | .deep => next := #[prev[0]?.getD false]
  | _ => pure ()
  let mut seen := false
  for i in [:s.size] do
    let c := s[i]?.getD '/'
    let here := prev[i]?.getD false
    let later := prev[i+1]?.getD false
    seen := seen || here
    let bit := match a with
      | .charLit v => here && c == v
      | .anyOne => here && c != '/'
      | .cls neg cs => here && c != '/' && (neg != classHas c cs)
      | .star => later || ((next[i]?.getD false) && c != '/')
      | .deep => later || seen
      | .dirs => later || (seen && c == '/')
    next := next.push bit
  return next

private def basic (pat value : String) : Bool :=
  let cs := value.toList.toArray
  let atoms := lex (pat.length + 1) pat.toList
  let states := atoms.foldl (fun st a => advance cs a st) (#[true] ++ Array.replicate cs.size false)
  states[cs.size]?.getD false

private def alternate (fuel : Nat) (pat value : String) : Bool :=
  match fuel with
  | 0 => basic pat value
  | n+1 =>
    match pat.splitOn "{" with
    | left :: h :: t =>
      match (String.intercalate "{" (h :: t)).splitOn "}" with
      | mid :: t' :: ts =>
        (mid.splitOn ",").any fun word => alternate n (left ++ word ++ String.intercalate "}" (t' :: ts)) value
      | _ => basic pat value
    | _ => basic pat value

def globMatch (pat path : String) : Bool :=
  let p := (pat.dropEndWhile (· == '/')).toString
  let target := if p.contains '/' then (stripDot path).dropWhile (· == '/') |>.toString
    else (path.splitOn "/").getLastD path
  alternate ((p.splitOn "{").length) ((p.dropWhile (· == '/')).toString) target

def dirParts (p : String) : List String :=
  let xs := (stripDot p).splitOn "/"
  (xs.dropLast.foldl (fun (st : String × List String) x =>
    let a := join st.1 x
    (a, a::st.2)) ("",[])).2

def matchesPath (p path : String) : Bool :=
  (!(p.endsWith "/") && globMatch p path) || (dirParts path).any (globMatch p)

def cliAccept (ps : List String) (path : String) : Bool :=
  ps.foldl (fun acc p =>
    let neg := p.startsWith "!"
    if matchesPath ((if neg then p.drop 1 else p.toSlice).toString) path then !neg else acc)
    (!(ps.any (!·.startsWith "!")))

def ignoreLine (p path : String) : Option Bool :=
  let s := p.trimAsciiEnd.toString
  if s.isEmpty || s.startsWith "#" then none
  else
    let neg := s.startsWith "!"
    let pat := (if neg then s.drop 1 else s.toSlice).toString
    if matchesPath pat path then some (!neg) else none

def invalid (p : String) : Option String :=
  if p.contains '[' && !(p.contains ']') then some "unclosed character class; missing ']'"
  else if p.contains '{' && !(p.contains '}') then some "unclosed alternate group; missing '}' (maybe escape '{' with '[{]'?)"
  else if p.contains '}' && !(p.contains '{') then some "unopened alternate group; missing '{' (maybe escape '}' with '[}]'?)"
  else if p.endsWith "\\" then some "dangling '\\'"
  else none

end Ag.Glob

import Cheat.ColorStyle
namespace Cheat.ColorLex
open Cheat.ColorStyle

abbrev Source := Array Char
abbrev Rule (S : Type) := Source → Nat → S → Kind × Nat × S

def ch (a : Source) (i : Nat) : Char := a[i]?.getD '\x00'
def part (a : Source) (i j : Nat) : String := String.ofList (a.extract i j).toList
def among (c : Char) (s : String) : Bool := s.toList.contains c
def space (c : Char) : Bool := c.isWhitespace || c == '\x0b' || c == '\x0c'
def horizontal (c : Char) : Bool := c == ' ' || c == '\t'
def word (c : Char) : Bool := c.isAlpha || c.isDigit || c == '_' || c.toNat >= 128
def ident (c : Char) : Bool := word c && !c.isDigit

def scanWhileAux (a : Source) (p : Char → Bool) : Nat → Nat → Nat
  | 0, i => i
  | n+1, i => if p (ch a i) then scanWhileAux a p n (i+1) else i
def skip (a : Source) (i : Nat) (p : Char → Bool) : Nat := scanWhileAux a p (a.size-i) i
def eol (a : Source) (i : Nat) := skip a i (· != '\n')
def afterLine (a : Source) (i : Nat) := min a.size (eol a i + 1)
def bol (a : Source) (i : Nat) := i == 0 || ch a (i-1) == '\n'
def startsList (a : Source) : List Char → Nat → Bool
  | [], _ => true
  | c::cs, i => i < a.size && ch a i == c && startsList a cs (i+1)
def atStr (a : Source) (i : Nat) (s : String) := startsList a s.toList i
def inWords (s words : String) := (words.splitOn " ").contains s

-- Return the position just after the first matching delimiter, optionally
-- respecting backslash escapes and single-line quote rules.
def closeAux (a : Source) (pat : List Char) (esc oneLine : Bool) : Nat → Nat → Option Nat
  | 0, _ => none
  | n+1, i =>
    if i >= a.size then none
    else if startsList a pat i then some (i+pat.length)
    else if oneLine && ch a i == '\n' then none
    else closeAux a pat esc oneLine n (i + (if esc && ch a i == '\\' then 2 else 1))
def close (a : Source) (i : Nat) (pat : String) (esc := false) (oneLine := false) :=
  closeAux a pat.toList esc oneLine (a.size-i) i

structure Span where
  kind : Kind
  lo : Nat
  hi : Nat

def insertSpan (k : Kind) (i j : Nat) (rev : List Span) : List Span :=
  match rev with
  | s::rest => if kindIndex s.kind == kindIndex k then {s with hi := j}::rest
               else ⟨k,i,j⟩::rev
  | [] => [⟨k,i,j⟩]

-- The budget counts codepoints, not tokens: each transition advances by at
-- least one, and no token text is copied during the classification pass.
def scanAux {S : Type} (rule : Rule S) (a : Source) : Nat → Nat → S → List Span → List Span
  | 0, _, _, rev => rev.reverse
  | n+1, i, s, rev =>
    if i >= a.size then rev.reverse else
    let (k, stop, s') := rule a i s
    let j := min a.size (max (i+1) stop)
    scanAux rule a n j s' (insertSpan k i j rev)
def scan {S : Type} (rule : Rule S) (init : S) (a : Source) :=
  scanAux rule a a.size 0 init []

def wrapLines (code : String) : List String → String → String
  | [], acc => acc
  | [s], acc => if s.isEmpty then acc else acc ++ code ++ s ++ "\x1b[0m"
  | s::ss, acc => wrapLines code ss (acc ++ code ++ s ++ "\x1b[0m\n")
def paint (pal : Array String) (k : Kind) (s : String) : String :=
  let code := pal[kindIndex k]?.getD ""
  if code.isEmpty || s.isEmpty then s else wrapLines code (s.splitOn "\n") ""
def colored {S : Type} (pal : Array String) (rule : Rule S) (init : S) (body : String) : String :=
  let a := body.toList.toArray
  (scan rule init a).foldl (init := "") fun out s => out ++ paint pal s.kind (part a s.lo s.hi)

inductive ShMode | dq | par | tick | param | math
  deriving BEq, Inhabited
abbrev ShStack := List ShMode
private def kwShell (s : String) :=
  inWords s "if fi else while continue done for do until then elif return esac case select function"
private def builtinShell (s : String) :=
  inWords s "alias bg bind break builtin caller cd command compgen complete declare dirs disown echo enable eval exec exit export false fc fg getopts hash help history jobs kill let local logout popd printf pushd pwd read readonly set shift shopt source suspend test time times trap true type typeset ulimit umask unalias unset wait"
private def ordinaryShell (c : Char) :=
  !space c && !among c "\\'\"\x60$<=(){}[]|&;"

private def heredocAux (a : Source) (marker : String) : Nat → Nat → Option Nat
  | 0, _ => none
  | n+1, i =>
    if i >= a.size then none else
    let j := skip a i horizontal
    if atStr a j marker && (j+marker.length == a.size || ch a (j+marker.length) == '\n') then
      some (j+marker.length)
    else heredocAux a marker n (afterLine a i)

private def heredocEnd (a : Source) (i : Nat) : Option Nat := Id.run do
  let j := i+2+(if ch a (i+2) == '-' then 1 else 0)
  let j := skip a j horizontal
  let j := if among (ch a j) "'\"\\" then j+1 else j
  let k := skip a j word
  if k == j then return none
  return heredocAux a (part a j k) (a.size-k) (afterLine a k)

private def dollar (a : Source) (i : Nat) (s : ShStack) (fallback : Kind) : Kind × Nat × ShStack := Id.run do
  let c := ch a (i+1)
  if c == '(' then
    if ch a (i+2) == '(' then return (.kw, i+3, .math::s)
    return (.kw, i+2, .par::s)
  if c == '{' then
    return (.interp, i+2+(if ch a (i+2) == '#' then 1 else 0), .param::s)
  if c.isDigit then return (.variable, skip a (i+1) Char.isDigit, s)
  if ident c then return (.variable, skip a (i+1) word, s)
  if among c "!#$*@?-" then return (.variable,i+2,s)
  return (fallback,i+1,s)

private def shellDQ (a : Source) (i : Nat) (s : ShStack) : Kind × Nat × ShStack :=
  match ch a i with
  | '"' => (.doubleQ, i+1, s.drop 1)
  | '\\' => (.doubleQ, i+2, s)
  | '$' => dollar a i s .doubleQ
  | _ => (.doubleQ, skip a i (fun c => !among c "\"\\$"), s)

private def shellParam (a : Source) (i : Nat) (s : ShStack) : Kind × Nat × ShStack :=
  let c := ch a i
  if c == '}' then (.interp,i+1,s.drop 1)
  else if atStr a i ":-" then (.kw,i+2,s)
  else if word c then (.variable,skip a i word,s)
  else if c == '$' then dollar a i s .text
  else if c == '"' then (.doubleQ,i+1,.dq::s)
  else if c == '\'' then match close a (i+1) "'" with
    | some j => (.single,j,s)
    | none => (.errorTok,i+1,s)
  else if c == ':' && (ch a (i+1)).isDigit then (.text,i+1,s)
  else (.text,skip a (i+1) (fun d => !among d "$}\"'"),s)

def shellStep (a : Source) (i : Nat) (s : ShStack) : Kind × Nat × ShStack := Id.run do
  let c := ch a i
  let m := s.head?
  if m == some .dq then return shellDQ a i s
  if m == some .param then return shellParam a i s
  if m == some .par && c == ')' then return (.kw,i+1,s.drop 1)
  if m == some .math && atStr a i "))" then return (.kw,i+2,s.drop 1)
  if m == some .tick && c == '\x60' then return (.backtick,i+1,s.drop 1)
  if i == 0 && atStr a i "#!" then return (.shebang,afterLine a i,s)
  if c == '#' then return (.shellComment,eol a i,s)
  if space c then return (.text,skip a i space,s)
  if c == '\'' || atStr a i "$'" then
    let start := i+(if c == '$' then 2 else 1)
    if let some j := close a start "'" (c == '$') then return (.single,j,s)
    return (if c == '$' then .text else .errorTok,i+1,s)
  if c == '"' then return (.doubleQ,i+1,.dq::s)
  if c == '$' then
    if atStr a i "$\"" then
      if let some j := close a (i+2) "\"" true then
        if !(part a (i+2) (j-1)).contains '$' then return (.doubleQ,j,s)
    return dollar a i s .text
  if c == '\x60' then return (.backtick,i+1,.tick::s)
  if c == '\\' then return (.escape,i+2,s)
  if atStr a i "&&" || atStr a i "||" || atStr a i "+=" then return (.op,i+2,s)
  if atStr a i "<<<" then return (.op,i+3,s)
  if atStr a i "<<" then
    if let some j := heredocEnd a i then return (.here,j,s)
  if among c "|&;" then return (.shellPunc,i+1,s)
  if among c "=()[]{}" then return (.op,i+1,s)
  if m == some .math then
    if c.isDigit then return (.num,skip a i (fun d => d.isDigit || d == '#'),s)
    if among c "*/+-%!<>&|^~?:" then return (.op,i+1,s)
  if word c then
    let j := skip a i word
    let w := part a i j
    let d := ch a j
    if kwShell w then return (.kw,j,s)
    if (space d || d == ')' || d == '\x60') && builtinShell w then return (.builtin,j,s)
    let t := skip a j space
    if ch a t == '=' || atStr a t "+=" then return (.variable,j,s)
    if (space d || j == a.size) && c.isDigit && w.toList.all Char.isDigit then return (.num,j,s)
  return (.text,if ordinaryShell c then skip a i ordinaryShell else i+1,s)

def shell (pal : Array String) (s : String) := colored pal shellStep [] s

end Cheat.ColorLex

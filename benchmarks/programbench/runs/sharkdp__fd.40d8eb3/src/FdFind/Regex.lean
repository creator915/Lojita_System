import LojitaCtx.CharClass
import FdFind.CharSets
import FdFind.RxMachine
import FdFind.PatternInput
import FdFind.RegexAtom
import FdFind.RegexClass
namespace FdFind.Regex
open FdFind.CharSets FdFind.RxMachine FdFind.PatternInput FdFind.RegexAtom

private def countSpaces (a : Source) (i : Nat) := scan a i whitespace

private def natural (a : Source) (i : Nat) : Parsed (Nat × Nat) := do
  let j := scan a i Char.isDigit
  if j == i then bad i (i+1) "repetition quantifier expects a valid decimal"
  else
    let some n := (segment a i j).toNat? | bad i j "invalid decimal literal"
    if n ≥ 4294967296 then bad i j "decimal literal invalid"
    else return (n,j)

private def counted (a : Source) (i : Nat) : Parsed (Nat × Option Nat × Nat) := do
  let j := countSpaces a (i+1)
  if j == a.size then bad i j "unclosed counted repetition"
  else
    let (lo,j) ← natural a j
    let k := countSpaces a j
    if atChar a k '}' then return (lo,some lo,k+1)
    if !atChar a k ',' then bad i k "unclosed counted repetition"
    else
      let m := countSpaces a (k+1)
      if atChar a m '}' then return (lo,none,m+1)
      if m == a.size then bad i m "unclosed counted repetition"
      else
        let (hi,n) ← natural a m
        let t := countSpaces a n
        if !atChar a t '}' then bad i t "unclosed counted repetition"
        else if hi < lo then bad i (t+1) "invalid repetition count range, the start must be <= the end"
        else return (lo,some hi,t+1)

private def quant (a : Source) (i : Nat) (f : Flags) (c : Char) (cur : Parts) :
    Parsed (Parts × Nat) := do
  let e::rest := cur.atoms | bad i (i+1) "repetition operator missing expression"
  let (lo,hi,j) ← match c with
    | '*' => pure (0,none,i+1)
    | '+' => pure (1,none,i+1)
    | '?' => pure (0,some 1,i+1)
    | _ => counted a i
  let j := skipSpace a j f
  let k := if atChar a j '?' then j+1 else j
  return ({ cur with atoms := repeatOf e lo hi :: rest },k)

private structure Header where
  flags : Flags
  next : Nat
  onlyFlags : Bool := false
  name : Option (String × Nat) := none

private def setFlag (f : Flags) (c : Char) (on : Bool) : Option Flags :=
  match c with
  | 'i' => some { f with sensitive := !on }
  | 'm' => some { f with multiline := on }
  | 's' => some { f with dotAll := on }
  | 'R' => some { f with crlf := on }
  | 'u' => some { f with unicode := on }
  | 'x' => some { f with extended := on }
  | 'U' => some f
  | _ => none

private def flagsHeader (a : Source) (openAt j : Nat) (f : Flags) : Parsed Header :=
  loop (a.size-j+1) j f true [] false
where
  loop : Nat → Nat → Flags → Bool → List (Char × Nat) → Bool → Parsed Header
    | 0, _, _, _, _, _ => bad openAt (openAt+1) "unclosed group"
    | fuel+1, i, flags, on, seen, afterDash => do
      let some c := peek a i | bad openAt (openAt+1) "unclosed group"
      if c == ':' || c == ')' then
        if afterDash then bad (i-1) i "dangling flag negation operator"
        else if seen.isEmpty && c == ')' then bad i (i+1) "repetition operator missing expression"
        else return ⟨flags,i+1,c == ')',none⟩
      else if c == '-' then
        if !on then bad i (i+1) "flag negation operator repeated"
        else loop fuel (i+1) flags false seen true
      else
        let some next := setFlag flags c on | bad i (i+1) "unrecognized flag"
        if let some (_,j) := seen.find? (fun (ch,_) => ch == c) then
          alsoBad i (i+1) j (j+1) "duplicate flag"
        else loop fuel (i+1) next on ((c,i)::seen) false

private def namedHeader (a : Source) (j : Nat) (f : Flags) (names : List (String × Nat)) :
    Parsed Header := do
  let k := scan a j (· != '>')
  if k == a.size then bad j k "unclosed capture group name"
  else if j == k then bad j k "empty capture group name"
  else
    let startOK := fun c => c == '_' || LojitaCtx.CharClass.alpha c
    let moreOK := fun c => startOK c || decimal c || c == '.' || c == '[' || c == ']'
    if !(peek a j).any startOK then bad j (j+1) "invalid capture group character"
    else
      let stop := scan a (j+1) moreOK
      let name := segment a j k
      if stop != k then bad stop (stop+1) "invalid capture group character"
      else if let some (_,old) := names.find? (fun (s,_) => s == name) then
        alsoBad j k old (old+name.length) "duplicate capture group name"
      else return ⟨f,k+1,false,some (name,j)⟩

private def header (a : Source) (i : Nat) (f : Flags) (names : List (String × Nat)) : Parsed Header :=
  if !atChar a (i+1) '?' then .ok ⟨f,i+1,false,none⟩ else
  let j := i+2
  let angle := atChar a j '<'
  let look := if angle then j+1 else j
  if atChar a look '=' || atChar a look '!' then
    bad i (look+1) "look-around, including look-ahead and look-behind, is not supported"
  else if angle then namedHeader a (j+1) f names
  else if atChar a j 'P' && atChar a (j+1) '<' then namedHeader a (j+2) f names
  else flagsHeader a i j f

private structure Frame where
  opening : Nat
  parent : Parts
  saved : Flags

private def parseExpr (a : Source) (sensitive : Bool) : Parsed Expr :=
  loop (a.size+1) 0 { sensitive := sensitive } {} [] []
where
  loop : Nat → Nat → Flags → Parts → List Frame → List (String × Nat) → Parsed Expr
    | 0, _, _, _, _, _ => bad a.size a.size "incomplete expression"
    | fuel+1, raw, f, cur, stack, names => do
      let i := skipSpace a raw f
      match peek a i with
      | none =>
        match stack with
        | [] => return cur.finish
        | fr::_ => bad fr.opening (fr.opening+1) "unclosed group"
      | some '(' =>
        let h ← header a i f names
        if h.onlyFlags then loop fuel h.next h.flags cur stack names
        else
          let names := if let some name := h.name then name::names else names
          loop fuel h.next h.flags {} (⟨i,cur,f⟩::stack) names
      | some ')' =>
        let fr::more := stack | bad i (i+1) "unopened group"
        loop fuel (i+1) fr.saved (fr.parent.add cur.finish) more names
      | some '|' => loop fuel (i+1) f cur.branch stack names
      | some '[' =>
        let (p,j) ← FdFind.RegexClass.parse a i f
        loop fuel j f (cur.add (.eat p)) stack names
      | some '\\' =>
        let (it,j) ← escape a i f false
        loop fuel j f (cur.add (it.expr f)) stack names
      | some '^' => loop fuel (i+1) f (cur.add (.guardPos f.bol)) stack names
      | some '$' => loop fuel (i+1) f (cur.add (.guardPos f.eol)) stack names
      | some '.' => loop fuel (i+1) f (cur.add (.eat f.dot)) stack names
      | some c =>
        if c == '*' || c == '?' || c == '+' || c == '{' then
          let (p,j) ← quant a i f c cur
          loop fuel j f p stack names
        else loop fuel (i+1) f (cur.add (.eat (f.lit c))) stack names

def parse (pat : String) (sensitive : Bool) : Except String Expr :=
  match parseExpr pat.toList.toArray sensitive with
  | .error e => .error (regexError pat e)
  | .ok e => .ok e

end FdFind.Regex

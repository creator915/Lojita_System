import LojitaCtx.CharClass
import Xsv.RegexChars
import Xsv.RegexVM
import Xsv.RegexAtom
namespace Xsv.Regex
open Xsv.RegexChars Xsv.RegexVM Xsv.RegexAtom

private structure Frame where
  flags : Flags := {}
  terms : List Expr := []
  branches : List Expr := []
  repeatable : Bool := false

private def Frame.add (frame : Frame) (e : Expr) : Frame :=
  {frame with terms := e :: frame.terms, repeatable := true}

private def Frame.term (f : Frame) : Expr :=
  f.terms.foldl (fun rest e => joinSeq e rest) .eps

private def Frame.close (f : Frame) :=
  f.branches.foldl (fun acc e => Expr.alt e acc) f.term

private def Frame.branch (f : Frame) : Frame :=
  {f with terms := [], branches := f.term :: f.branches, repeatable := false}

private inductive GroupHead where
  | enter (f : Flags) (name : Option String) (next : Nat)
  | set (f : Flags) (next : Nat)

private def setFlag (f : Flags) (v : Bool) : Char → Option Flags
  | 'i' => some {f with insensitive := v}
  | 'm' => some {f with multi := v}
  | 's' => some {f with dotNL := v}
  | 'u' => some {f with unicode := v}
  | 'x' => some {f with spaced := v}
  | 'U' => some f -- matching is existential; preference does not affect the language
  | _ => none

private def readFlags (s : Source) (openAt : Nat) :
    Nat → Nat → Flags → Bool → List Char → Result GroupHead
  | 0, _, _, _, _ => bad openAt 1 "unclosed group"
  | k+1, j, f, positive, seen => do
    let some c := s[j]? | return ← bad openAt 1 "unclosed group"
    if c == ')' || c == ':' then
      if seen.head? == some '-' then return ← bad (j-1) 1 "dangling flag negation operator"
      if c == ':' then return .enter f none (j+1)
      if seen.isEmpty then return ← bad openAt (j-openAt+1) "repetition operator missing expression"
      return .set f (j+1)
    if seen.contains c then return ← bad j 1 "duplicate flag"
    if c == '-' then return ← readFlags s openAt k (j+1) f false (c::seen)
    let some f := setFlag f positive c | return ← bad j 1 "unrecognized flag"
    readFlags s openAt k (j+1) f positive (c::seen)

private def group (s : Source) (f : Flags) (i : Nat) : Result GroupHead := do
  if s[i+1]? != some '?' then return .enter f none (i+1)
  let j := i+2
  let ch := s[j]?
  let behind := ch == some '<' && (s[j+1]? == some '=' || s[j+1]? == some '!')
  if ch == some '=' || ch == some '!' || behind then
    return ← bad i (if behind then 4 else 3) "look-around, including look-ahead and look-behind, is not supported"
  if ch == some '<' || (ch == some 'P' && s[j+1]? == some '<') then
    let a := if ch == some 'P' then j+2 else j+1
    let z := skipWhile s (· != '>') a
    if s[z]? != some '>' then return ← bad a (z-a) "unclosed capture group name"
    let name := slice s a z
    let some first := name.toList.head? | return ← bad a 1 "empty capture group name"
    if !(first == '_' || LojitaCtx.CharClass.alpha first) then
      return ← bad a 1 "invalid capture group character"
    let ok := fun c => word true c || c == '.' || c == '[' || c == ']'
    let endName := skipWhile s ok a
    if endName < z then return ← bad endName 1 "invalid capture group character"
    return .enter f (some name) (z+1)
  readFlags s i (s.size-j+1) j f true []

private def decimal (s : Source) (j : Nat) : Result (Nat × Nat) := do
  let z := skipWhile s Char.isDigit j
  if j == z then return ← bad j 1 "repetition quantifier expects a valid decimal"
  let n := ((slice s j z).toNat?).getD 0
  if n > 4294967295 then return ← bad j (z-j) "decimal literal invalid"
  return (n,z)

private def bounds (s : Source) (i : Nat) : Result (Nat × Option Nat × Nat) := do
  let a := skipWhile s (white true) (i+1)
  if a ≥ s.size then return ← bad i 1 "unclosed counted repetition"
  let (lo,z) ← decimal s a
  let j := skipWhile s (white true) z
  if s[j]? == some '}' then return (lo,some lo,j+1)
  if s[j]? != some ',' then return ← bad i (j-i) "unclosed counted repetition"
  let b := skipWhile s (white true) (j+1)
  if s[b]? == some '}' then return (lo,none,b+1)
  if b ≥ s.size then return ← bad i (b-i) "unclosed counted repetition"
  let (hi,z) ← decimal s b
  let stop := skipWhile s (white true) z
  if s[stop]? != some '}' then return ← bad i (stop-i) "unclosed counted repetition"
  if hi < lo then return ← bad i (stop-i+1) "invalid repetition count range, the start must be <= the end"
  return (lo,some hi,stop+1)

private def quantify (s : Source) (frame : Frame) (i : Nat) (c : Char) :
    Result (Frame × Nat) := do
  let e :: es := frame.terms | return ← bad i 1 "repetition operator missing expression"
  if !frame.repeatable then return ← bad i 1 "repetition operator missing expression"
  let (lo,hi,z) ← match c with
    | '*' => pure (0,none,i+1)
    | '+' => pure (1,none,i+1)
    | '?' => pure (0,some 1,i+1)
    | _ => bounds s i
  let lazyAt := trivia s frame.flags z
  let next := if s[lazyAt]? == some '?' then lazyAt+1 else z
  return ({frame with terms := repeatExpr e lo hi :: es}, next)

-- The saved frames are lexical flag scopes as well as group delimiters. Every
-- iteration consumes pattern text; no host parser or matching primitive is used.
private def scan (s : Source) : Nat → Nat → Frame → List (Nat × Frame) → List String → Result Expr
  | 0, j, _, _, _ => bad j 1 "unclosed group"
  | fuel+1, cursor, frame, stack, names => do
    let f := frame.flags
    let i := trivia s f cursor
    let some c := s[i]? | match stack with
      | (openAt,_) :: _ => bad openAt 1 "unclosed group"
      | [] => return frame.close
    match c with
    | '(' =>
      match ← group s f i with
      | .set flags z => scan s fuel z {frame with flags, repeatable := false} stack names
      | .enter flags name z =>
        if name.any (fun n => names.contains n) then return ← bad i (z-i) "duplicate capture group name"
        let names := name.elim names (· :: names)
        scan s fuel z {flags} ((i,frame)::stack) names
    | ')' =>
      let (_,outer)::stack := stack | return ← bad i 1 "unopened group"
      scan s fuel (i+1) (outer.add frame.close) stack names
    | '|' => scan s fuel (i+1) frame.branch stack names
    | '*' | '+' | '?' | '{' =>
      let (frame,z) ← quantify s frame i c
      scan s fuel z frame stack names
    | _ =>
      let (e,z) ← match c with
        | '\\' => do
          let (esc,z) ← escape s f i
          pure (esc.expr f,z)
        | '[' => bracket s f i
        | '.' => pure (.atom f.unicode (fun ch => f.dotNL || ch != '\n'),i+1)
        | '^' => pure (.check (.start f.multi),i+1)
        | '$' => pure (.check (.stop f.multi),i+1)
        | _ => pure (literal f c,i+1)
      scan s fuel z (frame.add e) stack names

private def pad (c : Char) (n : Nat) := String.ofList (List.replicate n c)

private def diagnostic (pat : String) (d : Diag) : String :=
  let bar := pad '~' 79
  let before := pat.toList.take d.pos
  let col := (before.reverse.takeWhile (· != '\n')).length
  let lines := pat.splitOn "\n"
  let mark := pad ' ' col ++ pad '^' d.width
  let body := if lines.length ≤ 1 then "    " ++ pat ++ "\n    " ++ mark else
    let lineNo := before.count '\n'
    String.intercalate "\n" <| lines.zipIdx.map fun (line,n) =>
      let label := toString (n+1) ++ ": "
      label ++ line ++ (if n == lineNo then "\n" ++ pad ' ' label.length ++ mark else "")
  "Syntax(\n" ++ bar ++ "\nregex parse error:\n" ++ body ++ "\nerror: " ++ d.reason ++ "\n" ++ bar ++ "\n)"

/-- Compile a row-search pattern once, before reading/filtering body records. -/
def compile (pattern : String) (ignoreCase : Bool := false) : Except String Program :=
  let s := pattern.toList.toArray
  match scan s (s.size + 1) 0 {flags := {insensitive := ignoreCase}} [] [] with
  | .error d => .error (diagnostic pattern d)
  | .ok e => Xsv.RegexVM.compile e

end Xsv.Regex

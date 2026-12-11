import Srgn.Types
namespace Srgn.FilePattern
open Srgn.Types

/-- Command-line globs match the relative path; ignore-file wildcards are
    component-local, except for a whole-component double star. -/
inductive Token where
  | literal (value : Char)
  | one
  | cls (neg : Bool) (ranges : List (Char × Char))
  | star (crossSlash : Bool)
  | dirs
  deriving Repr

structure Pattern where
  pathMode : Bool
  tokens : List Token
  deriving Repr

private def syntaxError (i : Nat) (why : String) : String :=
  "Pattern syntax error near position " ++ toString i ++ ": " ++ why

private def doubleStarError :=
  "recursive wildcards must form a single path component"

private def ranges : List (Char × Bool) → List (Char × Char)
  | a :: ('-', false) :: b :: rest => (a.1, b.1) :: ranges rest
  | a :: rest => (a.1, a.1) :: ranges rest
  | [] => []

-- The first ']' of a class is literal, as is a '-' without two endpoints.
private def classBody (git : Bool) (p : Array Char) :
    Nat → Nat → List (Char × Bool) → Option (Nat × List (Char × Char))
  | 0, _, _ => none
  | k+1, i, rev =>
    match p[i]? with
    | none => none
    | some c =>
      if c == ']' && !rev.isEmpty then some (i+1, ranges rev.reverse)
      else if git && c == '\\' then
        match p[i+1]? with
        | some d => classBody git p k (i+2) ((d,true) :: rev)
        | none => none
      else classBody git p k (i+1) ((c,false) :: rev)

private def starsEnd (p : Array Char) : Nat → Nat → Nat
  | 0, i => i
  | k+1, i => if p[i]? == some '*' then starsEnd p k (i+1) else i

-- i advances by at least one character per iteration, so the original
-- character count suffices (there is no fixed pattern- or path-length cap).
private def scan (git : Bool) (p : Array Char) :
    Nat → Nat → List Token → Except String Pattern
  | 0, _, rev => .ok ⟨git, rev.reverse⟩
  | k+1, i, rev =>
    match p[i]? with
    | none => .ok ⟨git, rev.reverse⟩
    | some '*' =>
      let j := starsEnd p (p.size - i) i
      let n := j - i
      let atStart := i == 0 || p[i-1]? == some '/'
      let atEnd := j == p.size || p[j]? == some '/'
      if !git && n > 2 then
        .error (syntaxError (i+2) "wildcards are either regular `*` or recursive `**`")
      else if n == 2 && !atStart && !git then .error (syntaxError (i-1) doubleStarError)
      else if n == 2 && !atEnd && !git then .error (syntaxError j doubleStarError)
      else if n >= 2 && atStart && atEnd then
        if j < p.size then scan git p k (j+1) (.dirs :: rev)
        else scan git p k j (.star true :: rev)
      else scan git p k j (.star (!git) :: rev)
    | some '?' => scan git p k (i+1) (.one :: rev)
    | some '[' =>
      let neg := p[i+1]? == some '!' || (git && p[i+1]? == some '^')
      let j := i + (if neg then 2 else 1)
      match classBody git p (p.size - j) j [] with
      | some (endPos, rs) => scan git p k endPos (.cls neg rs :: rev)
      | none => .error (syntaxError i "invalid range pattern")
    | some c =>
      if git && c == '\\' then
        match p[i+1]? with
        | some d => scan git p k (i+2) (.literal d :: rev)
        | none => .error (syntaxError i "dangling escape")
      else scan git p k (i+1) (.literal c :: rev)

def compile (git : Bool) (pat : String) : Except String Pattern :=
  let p := pat.toList.toArray
  scan git p p.size 0 []

def fromConfig (cfg : Config) : Except String (Option Pattern) := do
  let some pat := cfg.glob | return none
  match compile false pat with
  | .ok p => return some p
  | .error e =>
    .error ("error: invalid value '" ++ pat ++ "' for '--glob <GLOB>': " ++ e ++
      "\n\nFor more information, try '--help'.\n")

-- Each row records which prefixes of the path can be consumed by the tokens
-- so far. Stars propagate reachability, without backtracking on the filename.
private def starRow (cross : Bool) (last : Bool) (acc : List Bool) :
    List Char → List Bool → List Bool
  | c :: cs, b :: bs =>
    let next := b || (last && (cross || c != '/'))
    starRow cross next (next :: acc) cs bs
  | _, _ => acc.reverse

private def dirsRow (seen : Bool) (acc : List Bool) :
    List Char → List Bool → List Bool
  | c :: cs, b :: bs =>
    let next := b || (seen && c == '/')
    dirsRow (seen || b) (next :: acc) cs bs
  | _, _ => acc.reverse

private def advance (git : Bool) (s : List Char) (prev : List Bool) : Token → List Bool
  | .star cross =>
    let b := prev.headD false
    starRow cross b [b] s (prev.drop 1)
  | .dirs =>
    let b := prev.headD false
    dirsRow b [b] s (prev.drop 1)
  | .literal d => false :: List.zipWith (fun c b => b && c == d) s prev
  | .one => false :: List.zipWith (fun c b => b && (!git || c != '/')) s prev
  | .cls neg rs =>
    false :: List.zipWith (fun c b =>
      b && (!git || c != '/') && (neg != rs.any (fun r => r.1 ≤ c && c ≤ r.2))) s prev

def Pattern.matches (p : Pattern) (path : String) : Bool :=
  let s := path.toList
  let row := p.tokens.foldl (advance p.pathMode s) (true :: s.map (fun _ => false))
  row.getLastD false

end Srgn.FilePattern

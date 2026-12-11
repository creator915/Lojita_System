import Xcp.Types
namespace Xcp.Patterns
open Xcp.Types

-- Only the last star needs to be retried. Each retry advances its input
-- position; between retries each step consumes a pattern token.
private def wildcard {A B : Type} (star : A → Bool) (accept : A → B → Bool)
    (ps : List A) (xs : List B) : Bool :=
  go ((ps.length + 1) * (xs.length + 1)) ps xs none where
  go : Nat → List A → List B → Option (List A × List B) → Bool
    | 0, _, _, _ => false
    | n+1, pat, inp, back =>
      match pat, inp with
      | [], [] => true
      | p :: rest, ys =>
        if star p then rest.isEmpty || go n rest ys (some (rest, ys))
        else match ys with
          | [] => false
          | y :: ys' =>
            if accept p y then go n rest ys' back
            else match back with
              | some (r, _ :: zs) => go n r zs (some (r, zs))
              | _ => false
      | [], _ :: _ =>
        match back with
        | some (r, _ :: zs) => go n r zs (some (r, zs))
        | _ => false

inductive Atom where
  | lit (c : Char)
  | one
  | star
  | group (neg : Bool) (chars : List (Char × Bool))

private def inGroup (c : Char) : List (Char × Bool) → Bool
  | (a,_) :: ('-',false) :: (b,_) :: cs => (a <= c && c <= b) || inGroup c cs
  | (x,_) :: cs => x == c || inGroup c cs
  | [] => false

-- A leading ] is a member, not the closing bracket. Only ignore rules
-- give backslash special meaning.
private def bracket (git : Bool) (i : Nat) (cs : List Char)
    (acc : List (Char × Bool)) : Option (Nat × List Char × List (Char × Bool)) :=
  match cs with
  | [] => none
  | ']' :: tail =>
    if acc.isEmpty then bracket git (i+1) tail [(']',false)]
    else some (i+1, tail, acc.reverse)
  | '\\' :: c :: tail =>
    if git then bracket git (i+2) tail ((c,true) :: acc)
    else bracket git (i+1) (c :: tail) (('\\',false) :: acc)
  | c :: tail => bracket git (i+1) tail ((c,false) :: acc)

private def syntaxMsg (i : Nat) (msg : String) : String :=
  "Pattern syntax error near position " ++ toString i ++ ": " ++ msg

private def compilePat (git : Bool) (pat : String) : Except String (List Atom) :=
  go (pat.length + 1) 0 true pat.toList [] where
  go (fuel i : Nat) (start : Bool) (cs : List Char) (out : List Atom) :
      Except String (List Atom) :=
    match fuel with
    | 0 => .error "invalid pattern"
    | n+1 =>
      match cs with
      | [] => .ok out.reverse
      | '*' :: '*' :: tail =>
        let msg := "recursive wildcards must form a single path component"
        if git then go n (i+2) false tail (.star :: out)
        else if tail.head? == some '*' then
          .error (syntaxMsg (i+2) "wildcards are either regular `*` or recursive `**`")
        else if !start then .error (syntaxMsg (i-1) msg)
        else if !tail.isEmpty && tail.head? != some '/' then .error (syntaxMsg (i+2) msg)
        else go n (i+2) false tail (.star :: out)
      | '[' :: tail =>
        let neg := tail.head? == some '!' || (git && tail.head? == some '^')
        let body := if neg then tail.drop 1 else tail
        match bracket git (if neg then i+2 else i+1) body [] with
        | none => .error (syntaxMsg i "invalid range pattern")
        | some (j, rest, items) => go n j false rest (.group neg items :: out)
      | '\\' :: tail =>
        if git then
          match tail with
          | [] => .error "trailing escape"
          | c :: rest => go n (i+2) false rest (.lit c :: out)
        else go n (i+1) false tail (.lit '\\' :: out)
      | c :: tail =>
        let token : Atom := if c == '*' then .star else if c == '?' then .one else .lit c
        go n (i+1) (c == '/') tail (token :: out)

def globError (pat : String) : Option String :=
  match compilePat false pat with
  | .error msg => some msg
  | .ok _ => none

private def fits (atoms : List Atom) (name : String) : Bool :=
  wildcard (fun | .star => true | _ => false)
    (fun a c => match a with
      | .lit x => x == c
      | .one => true
      | .group neg chars => inGroup c chars != neg
      | .star => false) atoms name.toList

def «matches» (pat name : String) : Bool :=
  !name.contains '/' && match compilePat false pat with
    | .ok atoms => fits atoms name
    | .error _ => false

private def trimTail : List Char → List Char
  | ' ' :: cs =>
    if (cs.takeWhile (· == '\\')).length % 2 == 1 then ' ' :: cs
    else trimTail cs
  | cs => cs

private def parseLine (line : String) : Option IgnoreRule := do
  let rev := line.toList.reverse
  let cs := (trimTail (if rev.head? == some '\r' then rev.drop 1 else rev)).reverse
  guard (cs.head? != some '#')
  let negate := cs.head? == some '!'
  let raw := if negate then cs.drop 1 else cs
  let dirsOnly := raw.getLast? == some '/'
  let body := if dirsOnly then raw.dropLast else raw
  let rooted := body.contains '/'
  let pat := if body.head? == some '/' then body.drop 1 else body
  guard (!pat.isEmpty)
  return { pattern := String.ofList pat, dirsOnly, negate, rooted }

-- globset-style alternatives in ignore rules, e.g. *.{log,tmp}.
-- Use complete alternatives, so sequences may span separators as well.
private def alternatives (s : String) : List String :=
  let before := s.toList.takeWhile (· != '{')
  let rest := s.toList.drop (before.length+1)
  let inner := rest.takeWhile (· != '}')
  let choices := (String.ofList inner).splitOn ","
  if inner.length == rest.length || before.getLast? == some '\\' || choices.length < 2 then [s]
  else
    let after := String.ofList (rest.drop (inner.length+1))
    choices.filterMap fun choice => if choice.isEmpty then none else
      some (String.ofList before ++ choice ++ after)

def parseIgnore (s : String) : List IgnoreRule :=
  let input := if s.startsWith "\uFEFF" then (s.drop 1).toString else s
  ((input.splitOn "\n").filterMap parseLine).flatMap fun rule =>
    (alternatives rule.pattern).map fun pat => {rule with pattern := pat}

private def gitComponent (p name : String) : Bool :=
  if !p.any (fun c => c == '*' || c == '?' || c == '[' || c == '\\') then p == name
  else match compilePat true p with
    | .ok atoms => fits atoms name
    | .error _ => false

private def hit (r : IgnoreRule) (path : List String) (base : String) : Bool :=
  if !r.rooted then gitComponent r.pattern base
  else
    let parts := r.pattern.splitOn "/"
    -- A final /** needs a descendant, whereas /**/ may span zero directories.
    let ps := if parts.getLast? == some "**" then parts ++ ["*"] else parts
    wildcard (· == "**") gitComponent ps path

def ignored (rules : List IgnoreRule) (rel : String) (isDir : Bool) : Bool :=
  !rules.isEmpty && walk (rel.splitOn "/").reverse isDir where
  walk (rev : List String) (dir : Bool) : Bool :=
    match rev with
    | [] => false
    | base :: parent =>
      let path := rev.reverse
      let skip := rules.foldl (fun old r =>
        if old == r.negate && (dir || !r.dirsOnly) && hit r path base then !r.negate else old) false
      -- A negated entry cannot restore a file under an excluded directory.
      skip || walk parent true

end Xcp.Patterns

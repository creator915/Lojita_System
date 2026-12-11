import Std.Data.HashMap
namespace Md.CliGlob

def clean (s : String) : String :=
  let abs := s.startsWith "/"
  let segs := (s.splitOn "/").foldl (fun (r : List String) x =>
    if x.isEmpty || x == "." then r
    else if x == ".." then
      match r with
      | y :: ys => if y != ".." then ys else x :: r
      | [] => if abs then [] else [x]
    else x :: r) []
  let joined := String.intercalate "/" segs.reverse
  if abs then "/" ++ joined else if joined.isEmpty then "." else joined

def join (a b : String) : String :=
  if a == "." || a.isEmpty then (if b.isEmpty then "." else b)
  else if b.isEmpty then a else if a == "/" then a ++ b else a ++ "/" ++ b

def baseName (s : String) := (s.splitOn "/").getLastD ""
def parent (s : String) : String :=
  let s := clean s
  let p := String.intercalate "/" (s.splitOn "/").dropLast
  if p.isEmpty then (if s.startsWith "/" then "/" else ".") else p

def stem (s : String) : String :=
  let n := baseName s
  let parts := n.splitOn "."
  if parts.length > 1 then String.intercalate "." parts.dropLast else n

inductive Token where
  | lit (c : Char)
  | anyOne | star | slash | left | right | comma
  | klass (neg : Bool) (ranges : List (Char × Char))
  deriving DecidableEq, Inhabited

private def classRanges : List (Char × Bool) → List (Char × Char)
  | (a,_) :: ('-',false) :: (b,_) :: xs => (a, if b < a then a else b) :: classRanges xs
  | (a,_) :: xs => (a,a) :: classRanges xs
  | [] => []

private def classToken (v : List (Char × Bool)) : Option Token :=
  let neg := v.head? == some ('^',false) || v.head? == some ('!',false)
  let xs := if neg then v.drop 1 else v
  if xs.isEmpty then none else some (.klass neg (classRanges xs))

private def lex (out : List Token) (cs : Option (List (Char × Bool))) : List Char → Option (List Token)
  | [] => if cs.isSome then none else some out.reverse
  | ['\\'] => none
  | '\\' :: c :: more =>
    match cs with
    | some cl => lex out (some ((c,true)::cl)) more
    | none => lex (.lit c :: out) none more
  | c :: more =>
    match cs with
    | some cl => if c == ']' then do
        let tok ← classToken cl.reverse
        lex (tok :: out) none more
      else lex out (some ((c,false)::cl)) more
    | none =>
      if c == '[' then lex out (some []) more
      else
        let tok : Token := match c with
          | '*' => .star | '?' => .anyOne | '/' => .slash
          | '{' => .left | '}' => .right | ',' => .comma | x => .lit x
        lex (tok :: out) none more

inductive Edge where
  | eps (dst : Nat)
  | letter (c : Char) (dst : Nat)
  | one (crossSlash : Bool) (dst : Nat)
  | klass (neg : Bool) (ranges : List (Char × Char)) (dst : Nat)
  deriving Inhabited

structure NFA where
  edges : Array (List Edge) := #[[]]
  accept : Nat := 0
  deriving Inhabited

private def NFA.push (g : NFA) := {g with edges := g.edges.push [], accept := g.edges.size}
private def NFA.link (g : NFA) (src : Nat) (e : Edge) : NFA :=
  {g with edges := g.edges.modify src (fun es => e :: es)}

private def NFA.next (g : NFA) (mk : Nat → Edge) : NFA :=
  g.push.link g.accept (mk g.edges.size)

private def NFA.many (g : NFA) (cross : Bool) : NFA :=
  let h := g.next .eps
  h.link g.accept (.one cross g.accept)

/-- A full-component double star followed by a slash consumes zero or more
    complete directories. The suffix cannot be entered in the middle of a name. -/
private def NFA.directories (g : NFA) : NFA :=
  let loopId := g.edges.size
  let front := g.accept
  let h := g.next (.one false)
  let h := h.link loopId (.one false loopId)
  let h := h.link loopId (.letter '/' front)
  h.push.link front (.eps h.edges.size)

private structure Frame where
  head : Nat
  ends : List Nat
  startOnBoundary : Bool
  prevEndOnBoundary : Bool

private def build (g : NFA) (frames : List Frame) (componentStart : Bool) : List Token → Option NFA
  | [] => if frames.isEmpty then some g else none
  | .star :: .star :: .slash :: more =>
    let h := if componentStart then g.directories else (g.many false).next (.letter '/')
    build h frames true more
  | [.star,.star] =>
    if frames.isEmpty then some (g.many componentStart) else none
  | .left :: ts => build (g.next .eps) (⟨g.accept,[],componentStart,true⟩ :: frames) componentStart ts
  | .comma :: ts => match frames with
    | [] => build (g.next (.letter ',')) [] false ts
    | f :: rest =>
      let fresh := g.push
      let f' := {f with ends := g.accept :: f.ends, prevEndOnBoundary := f.prevEndOnBoundary && componentStart}
      build (fresh.link f.head (.eps fresh.accept)) (f' :: rest) f.startOnBoundary ts
  | .right :: ts => match frames with
    | [] => none
    | f :: rest =>
      let fresh := g.push
      let h := (g.accept :: f.ends).foldl (fun (m : NFA) p => m.link p (.eps fresh.accept)) fresh
      build h rest (f.prevEndOnBoundary && componentStart) ts
  | .star :: ts => build (g.many false) frames false ts
  | .anyOne :: ts => build (g.next (.one false)) frames false ts
  | .slash :: ts => build (g.next (.letter '/')) frames true ts
  | .lit c :: ts => build (g.next (.letter c)) frames false ts
  | .klass neg rs :: ts => build (g.next (.klass neg rs)) frames false ts

private def normalizeComponent (s : String) : String :=
  -- An entire-component choice that contains a globstar branch matches
  -- everything that its other (single-component) branches could match.
  if !s.startsWith "{" || !s.endsWith "}" then s else
    let mid := ((s.drop 1).dropEnd 1).toString
    if mid.toList.any (fun c => ['{','}','[','\\'].contains c) then s
    else if (mid.splitOn ",").contains "**" then "**" else s

def compile (s : String) : Option NFA := do
  let norm := String.intercalate "/" ((s.splitOn "/").map normalizeComponent)
  let ts ← lex [] none norm.toList
  build {} [] true ts

private def addId (ids : List Nat) (n : Nat) := if ids.contains n then ids else n :: ids

def NFA.closure (g : NFA) (ids : List Nat) : List Nat :=
  -- All epsilon edges point forwards, so one pass suffices.
  (List.range g.edges.size).foldl (fun live i =>
    if live.contains i then (g.edges[i]?.getD []).foldl (fun a e => match e with
      | .eps j => addId a j
      | _ => a) live
    else live) ids

def NFA.step (g : NFA) (ids : List Nat) (c : Char) : List Nat :=
  let next := ids.foldl (fun a i =>
    (g.edges[i]?.getD []).foldl (fun b e =>
      match e with
      | .eps _ => b
      | .letter x j => if c == x then addId b j else b
      | .one cross j => if cross || c != '/' then addId b j else b
      | .klass neg rs j =>
        let hit := rs.any (fun (lo,hi) => lo ≤ c && c ≤ hi)
        if c != '/' && (hit != neg) then addId b j else b) a) []
  if next.isEmpty then [] else g.closure next

def NFA.advance (g : NFA) (ids : List Nat) (s : String) : List Nat :=
  s.toList.foldl g.step ids

private def hasWild : List Char → Bool
  | '\\' :: _ :: xs => hasWild xs
  | c :: xs => "*?[{}".toList.contains c || hasWild xs
  | [] => false

private def unescapeChars : List Char → List Char
  | '\\' :: c :: xs =>
    if "*?[]{}\\,".toList.contains c then c :: unescapeChars xs else '\\' :: c :: unescapeChars xs
  | c :: xs => c :: unescapeChars xs
  | [] => []

inductive Plan where
  | literal (path : String)
  | scan (root : String) (pattern : NFA) (sortTail : Nat)

def plan (input : String) : Option Plan := do
  let normalized := clean input
  let parts := (normalized.splitOn "/").filter (!·.isEmpty)
  let dirs := parts.takeWhile (fun s => !hasWild s.toList)
  let wild := parts.drop dirs.length
  let dir := if normalized.startsWith "/" then "/" else "."
  let root := dirs.foldl (fun a x => join a (String.ofList (unescapeChars x.toList))) dir
  let pattern := String.intercalate "/" wild
  let _ ← lex [] none normalized.toList
  if wild.isEmpty then return .literal root
  let compiled ← compile pattern
  let comps := wild.map normalizeComponent
  let t := comps.reverse.takeWhile (· != "**")
  let sortTail := if comps.contains "**" then t.length else 0
  return .scan root compiled sortTail

private def listCmp : List String → List String → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x::xs, y::ys =>
    match compare x y with
    | .eq => listCmp xs ys
    | o => o

def orderHits (tailCount : Nat) (paths : List String) : List String :=
  let withKeys := paths.map fun s =>
    let parts := s.splitOn "/"
    (s, parts.take (parts.length - tailCount), parts)
  let ordered := withKeys.mergeSort (fun (_,a,x) (_,b,y) =>
    match listCmp a b with
    | .eq => listCmp x y != .gt
    | v => v != .gt)
  ordered.map Prod.fst

end Md.CliGlob

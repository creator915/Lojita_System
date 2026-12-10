import LojitaCtx.Posix.Types
namespace Rip.Ignore

/-- One shell glob atom within a POSIX filename (never consumes a slash). -/
inductive Atom where
  | lit (c : Char)
  | any
  | star
  | cls (neg : Bool) (ranges : List (Char × Char))
  deriving Inhabited, Repr

inductive Segment where
  | name (atoms : List Atom)
  | dirs
  | descendants
  deriving Inhabited, Repr

structure Rule where
  allow : Bool
  dirOnly : Bool
  basename : Bool
  segments : List Segment
  deriving Repr

/-- Splits off a bracket expression; a leading ']' or an escaped ']' is literal. -/
private def classBody (started : Bool) (rev : List (Char × Bool)) :
    List Char → Option (List (Char × Bool) × List Char)
  | [] => none
  | '\\' :: c :: cs => classBody true ((c, true) :: rev) cs
  | c :: cs =>
    if c == ']' && started then some (rev.reverse, cs)
    else classBody true ((c, false) :: rev) cs

private def ranges : List (Char × Bool) → List (Char × Char)
  | (a, _) :: ('-', false) :: (b, _) :: rs => (a, b) :: ranges rs
  | (a, _) :: rs => (a, a) :: ranges rs
  | [] => []

private def atomsAux : Nat → List Char → List Atom
  | 0, _ | _, [] => []
  | n+1, '\\' :: c :: cs => .lit c :: atomsAux n cs
  | n+1, '*' :: cs => .star :: atomsAux n (cs.dropWhile (· == '*'))
  | n+1, '?' :: cs => .any :: atomsAux n cs
  | n+1, '[' :: cs =>
    let neg := cs.head? == some '!' || cs.head? == some '^'
    let body := if neg then cs.drop 1 else cs
    match classBody false [] body with
    | some (xs, rest) => .cls neg (ranges xs) :: atomsAux n rest
    | none => .lit '[' :: atomsAux n cs
  | n+1, c :: cs => .lit c :: atomsAux n cs

def atoms (s : String) : List Atom :=
  atomsAux s.length s.toList

private def compileParts (compound : Bool) : List String → List Segment
  | [] => []
  | c :: cs =>
    let h := if c == "**" && compound then
               if cs.isEmpty then Segment.descendants else Segment.dirs
             else Segment.name (atoms c)
    h :: compileParts compound cs

private def trimRevSpaces : List Char → List Char
  | ' ' :: cs =>
    if (cs.takeWhile (· == '\\')).length % 2 == 1 then ' ' :: cs else trimRevSpaces cs
  | cs => cs

private def noCR (s : String) : String :=
  if s.endsWith "\r" then (s.dropEnd 1).toString else s

/-- Compile one gitignore-style line; comments and blank rules have no effect. -/
def rule? (line : String) : Option Rule := Id.run do
  let s := String.ofList (trimRevSpaces (noCR line).toList.reverse).reverse
  if s.isEmpty || s.startsWith "#" then return none
  let allow := s.startsWith "!"
  let pat := if allow then (s.drop 1).toString else s
  let dirOnly := pat.endsWith "/"
  let pat := if dirOnly then (pat.dropEnd 1).toString else pat
  let root := pat.startsWith "/"
  let pat := if root then (pat.drop 1).toString else pat
  if pat.isEmpty then return none
  let parts := pat.splitOn "/"
  let basename := !root && !pat.contains '/'
  return some ⟨allow, dirOnly, basename, compileParts (parts.length > 1) parts⟩

private def accepts (c : Char) : Atom → Bool
  | .lit d => c == d
  | .any | .star => true
  | .cls neg rs => (rs.any (fun (a, b) => a <= c && c <= b)) != neg

/-- Suffix disjunction of a row of the matching table (the zero-or-more transition). -/
private def starRow (row : List Bool) : List Bool :=
  row.reverse.foldl (fun acc x => (x || acc.headD false) :: acc) []

private def emptyRow {α : Type} (word : List α) := word.map (fun _ => false) ++ [true]

/-- Dynamic programming: cell j tests against the suffix starting at j. -/
def matchName (pat : List Atom) (name : String) : Bool := Id.run do
  let word := name.toList
  let row := pat.foldr (fun a row =>
    match a with
    | .star => starRow row
    | _ => List.zipWith (fun c next => next && accepts c a) word (row.drop 1) ++ [false])
    (emptyRow word)
  return row.headD false

def matchPath (pat : List Segment) (parts : List String) : Bool := Id.run do
  let row := pat.foldr (fun seg row =>
    match seg with
    | .dirs => starRow row
    | .descendants => (starRow row).drop 1 ++ [false]
    | .name as => List.zipWith (fun part next => next && matchName as part) parts (row.drop 1) ++ [false])
    (emptyRow parts)
  return row.headD false

def Rule.matches (r : Rule) (rel : List String) (isDir : Bool) : Bool :=
  (!r.dirOnly || isDir) && !rel.isEmpty &&
    match r.basename, r.segments with
    | true, [.name pat] => matchName pat (rel.getLastD "")
    | _, ps => matchPath ps rel

structure Parsed where
  /-- Last line first: a later negation overrides an earlier exclusion. -/
  rules : List Rule := []
  values : List String := []
  deriving Inhabited, Repr

def parse (content : String) (secretFile : Bool) : Parsed := Id.run do
  let mut inValues := false
  let mut p : Parsed := {}
  for line in content.splitOn "\n" do
    let trimmed := line.trimAscii.toString
    if secretFile && trimmed == "[secrets]" then inValues := true
    else if secretFile && trimmed == "[paths]" then inValues := false
    else if inValues then
      if !trimmed.isEmpty && !trimmed.startsWith "#" then
        p := { p with values := trimmed :: p.values }
    else if let some r := rule? line then
      p := { p with rules := r :: p.rules }
  return { p with values := p.values.reverse }

structure Layer where
  /-- Number of components in the directory containing the ignore file. -/
  depth : Nat
  rules : List Rule
  deriving Inhabited, Repr

inductive Source where
  | secrets | dotIgnore | gitIgnore | infoExclude
  deriving Inhabited, Repr

structure Scope where
  customs : List Layer := []
  dotIgnores : List Layer := []
  gitIgnores : List Layer := []
  excludes : List Layer := []
  values : List String := []
  inRepo : Bool := false
  deriving Inhabited, Repr

/-- A nested repository starts its own VCS ignore stack. -/
def Scope.newRepo (ctx : Scope) : Scope :=
  { ctx with gitIgnores := [], excludes := [], inRepo := true }

def Scope.add (ctx : Scope) (src : Source) (depth : Nat) (p : Parsed) : Scope :=
  let addRules := fun layers => if p.rules.isEmpty then layers else ⟨depth, p.rules⟩ :: layers
  match src with
  | .secrets => { ctx with customs := addRules ctx.customs, values := p.values ++ ctx.values }
  | .dotIgnore => { ctx with dotIgnores := addRules ctx.dotIgnores }
  | .gitIgnore => { ctx with gitIgnores := addRules ctx.gitIgnores }
  | .infoExclude => { ctx with excludes := addRules ctx.excludes }

private def decideLayers (parts : List String) (dir : Bool) : List Layer → Option Bool
  | [] => none
  | layer :: rest =>
    let rel := parts.drop layer.depth
    match layer.rules.find? (fun r => r.matches rel dir) with
    | some r => some r.allow
    | none => decideLayers parts dir rest

/-- Resolve sources by priority and, within each source, from the nearest file outward.
    'none' means no matching pattern (so a default hidden policy may still apply). -/
def Scope.permit? (ctx : Scope) (parts : List String) (dir : Bool) : Option Bool :=
  (decideLayers parts dir ctx.customs).orElse fun _ =>
  (decideLayers parts dir ctx.dotIgnores).orElse fun _ =>
  (decideLayers parts dir ctx.gitIgnores).orElse fun _ =>
  decideLayers parts dir ctx.excludes

end Rip.Ignore

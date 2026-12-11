import Std.Data.HashMap.Basic
namespace Tokei.Ignore

-- Atoms operate on encoded bytes, not Unicode scalar values: '?' consumes
-- exactly one non-separator byte.
inductive Atom where
  | byte (value : UInt8)
  | one
  | cls (negative : Bool) (ranges : List (UInt8 × UInt8))
  | star (crossSlash : Bool)
  | dirs                    -- empty, or an arbitrary prefix ending in '/'
  deriving Repr, Inhabited

inductive Term where
  | atom (a : Atom)
  | alternatives (choices : List (List Atom))
  deriving Repr, Inhabited

inductive Pattern where
  | literal (basename : Bool) (text : String)
  | nameSuffix (text : String)
  | glob (terms : List Term)
  deriving Repr, Inhabited

structure Rule where
  /-- Empty, or the normalized directory followed by a slash. -/
  basePrefix : String
  onlyDir : Bool
  negated : Bool
  pattern : Pattern
  original : String := ""
  actual : String := ""
  origin : String := ""
  deriving Repr, Inhabited

private inductive Tok where
  | atom (a : Atom)
  | beginAlt
  | comma
  | endAlt

private def bytesOf (c : Char) : List UInt8 := (String.singleton c).toUTF8.data.toList

-- Like literal text, the endpoints of a class range are encoded in UTF-8.
private def encodeRange (p : Char × Char) : List (UInt8 × UInt8) :=
  let lo := bytesOf p.1
  let hi := bytesOf p.2
  if p.1 == p.2 then lo.map fun b => (b,b)
  else (lo.dropLast.map fun b => (b,b)) ++ [(lo.getLastD 0, hi.headD 0)] ++
    (hi.drop 1).map fun b => (b,b)

private def classLoop : List Char → List (Char × Char) → Option (List (Char × Char) × List Char)
  | [], _ => none
  | ']' :: cs, [] => classLoop cs [(']',']')]
  | ']' :: cs, acc => some (acc, cs)
  | '-' :: ']' :: cs, acc => some (('-','-') :: acc, cs)
  | '-' :: hi :: cs, (lo, _) :: acc =>
    if hi < lo then none else classLoop cs ((lo,hi) :: acc)
  | c :: cs, acc => classLoop cs ((c,c) :: acc)

private def classTok (cs : List Char) : Option (Tok × List Char) := do
  let neg := cs.head? == some '!' || cs.head? == some '^'
  let (ranges, rest) ← classLoop (if neg then cs.drop 1 else cs) []
  return (.atom (.cls neg (ranges.flatMap encodeRange)), rest)

private def litPush (c : Char) (rev : List Tok) : List Tok :=
  (bytesOf c).foldl (fun a b => Tok.atom (.byte b) :: a) rev

-- One unit of fuel per remaining character is sufficient: every transition
-- consumes at least one, even when a bracket class is read in a single step.
private def lex : Nat → List Char → Bool → Bool → Bool → List Tok → Option (List Tok)
  | _, [], _, _, _, rev => some rev.reverse
  | 0, _ :: _, _, _, _, _ => none
  | n+1, '[' :: cs, _, _, alt, rev => do
    let (tok, rest) ← classTok cs
    lex n rest false false alt (tok :: rev)
  | n+1, '\\' :: c :: cs, _, _, alt, rev =>
    lex n cs (c == '/') (c == '/') alt (litPush c rev)
  | _+1, ['\\'], _, _, _, _ => none
  | n+1, '*' :: '*' :: '/' :: cs, true, _, alt, rev =>
    lex n cs true true alt (.atom .dirs :: rev)
  | n+1, '*' :: '*' :: cs, boundary, prevSlash, alt, rev =>
    let branchEnd := alt && (cs.head? == some ',' || cs.head? == some '}')
    let deep := boundary && (cs.isEmpty || (prevSlash && branchEnd))
    lex n cs false false alt (.atom (.star deep) :: rev)
  | n+1, '*' :: cs, _, _, alt, rev => lex n cs false false alt (.atom (.star false) :: rev)
  | n+1, '?' :: cs, _, _, alt, rev => lex n cs false false alt (.atom .one :: rev)
  | n+1, '{' :: cs, _, _, false, rev => lex n cs true false true (.beginAlt :: rev)
  | _+1, '{' :: _, _, _, true, _ => none
  | n+1, ',' :: cs, _, _, true, rev => lex n cs true false true (.comma :: rev)
  | n+1, '}' :: cs, _, _, _, rev => lex n cs false false false (.endAlt :: rev)
  | n+1, c :: cs, _, _, alt, rev => lex n cs (c == '/') (c == '/') alt (litPush c rev)

private def finishBranch (rev : List Atom) (branches : List (List Atom)) : List (List Atom) :=
  if rev.isEmpty then branches else rev.reverse :: branches

-- Brace groups are non-nesting. Keep them as branches instead of expanding
-- products of alternatives (which could be exponential in the input size).
private def group : List Tok → List Term → Bool → List (List Atom) → List Atom → Option (List Term)
  | [], acc, false, _, _ => some acc.reverse
  | [], _, true, _, _ => none
  | .atom a :: ts, acc, false, _, _ => group ts (.atom a :: acc) false [] []
  | .atom a :: ts, acc, true, choices, branch => group ts acc true choices (a :: branch)
  | .beginAlt :: ts, acc, _, _, _ => group ts acc true [] []
  | .comma :: ts, acc, _, choices, branch => group ts acc true (finishBranch branch choices) []
  | .endAlt :: ts, acc, true, choices, branch =>
    let words := finishBranch branch choices
    let acc := if words.isEmpty then acc else Term.alternatives words :: acc
    group ts acc false [] []
  | .endAlt :: ts, acc, false, _, _ => group ts acc false [] []

private def isPlain (s : String) : Bool :=
  s.toList.all fun c => !(c == '\\' || c == '?' || c == '*' || c == '[' || c == '{' || c == '}')

private def makePattern (s : String) (anchored : Bool) : Option Pattern := do
  let nameOnly := !anchored && !s.contains '/'
  if isPlain s then return .literal nameOnly s
  if nameOnly && s.startsWith "*" then
    let tail := (s.drop 1).toString
    if isPlain tail then return .nameSuffix tail
  let cs := s.toList
  let toks ← lex cs.length cs true false false []
  let terms ← group toks [] false [] []
  -- The implicit **/ is applied to the entire pattern. In particular, a
  -- negated character class may itself match a slash.
  return .glob (if nameOnly then .atom .dirs :: terms else terms)

private def ws (c : Char) : Bool :=
  let n := c.toNat
  (9 ≤ n && n ≤ 13) || n == 32 || n == 0x85 || n == 0xa0 || n == 0x1680 ||
  (0x2000 ≤ n && n ≤ 0x200a) || n == 0x2028 || n == 0x2029 || n == 0x202f ||
  n == 0x205f || n == 0x3000

private def normalize (s : String) : String :=
  (if s.startsWith "/" then "/" else "") ++ "/".intercalate ((s.splitOn "/").filter fun x => x != "" && x != ".")

private def compileOne (root : String) (cli : Bool) (raw : String) : Option Rule := do
  let s := if !cli && raw.endsWith "\r" then (raw.dropEnd 1).toString else raw
  let s := if s.endsWith "\\ " then s else (s.toSlice.dropEndWhile ws).toString
  if s.isEmpty || (!cli && s.startsWith "#") then none else
    let neg := !cli && s.startsWith "!"
    let pat := if neg then (s.drop 1).toString else s
    let anchored := pat.startsWith "/"
    let pat := if anchored then (pat.drop 1).toString else pat
    let dir := pat.endsWith "/"
    let pat := if dir then (pat.dropEnd 1).toString else pat
    let pat := if dir && pat.endsWith "\\" then (pat.dropEnd 1).toString else pat
    if pat.isEmpty then none else
      let compiled ← makePattern pat anchored
      let actual := if !anchored && !pat.contains '/' && pat != "**" then "**/" ++ pat else pat
      let actual := if actual.endsWith "/**" then actual ++ "/*" else actual
      return { basePrefix := root, onlyDir := dir, negated := neg, pattern := compiled,
               original := if cli then "!" ++ s else s, actual }

private def atBase (base : String) : String :=
  let s := normalize base
  if s.isEmpty || s == "/" then s else s ++ "/"

/-- Compile one ignore file. Rules retain their source order; a later match
can negate an earlier exclusion. Invalid lines do not affect other lines. -/
def compile (base : String) (lines : List String) : List Rule :=
  lines.filterMap (compileOne (atBase base) false)

/-- Command-line globs always exclude. A leading '!' or '#' here is literal. -/
def compileExcludes (base : String) (patterns : List String) : List Rule :=
  patterns.filterMap (compileOne (atBase base) true)

private def accepts (b : UInt8) : Atom → Bool
  | .byte c => c == b
  | .one => b != 47
  | .cls neg rs => (rs.any fun (lo,hi) => lo ≤ b && b ≤ hi) != neg
  | _ => false

-- A mask holds reachable end offsets in the candidate path. Each atom or
-- branch runs in a bounded forward pass; '*' needs no recursive backtracking.
private def advance (bs : Array UInt8) (mask : Array Bool) (a : Atom) : Array Bool := Id.run do
  match a with
  | .star cross =>
    let mut active := mask[0]?.getD false
    let mut out := (Array.mkEmpty (bs.size+1)).push active
    for i in [:bs.size] do
      active := (active && (cross || bs[i]! != 47)) || mask[i+1]!
      out := out.push active
    return out
  | .dirs =>
    let mut seen := false
    let mut out := (Array.mkEmpty (bs.size+1)).push mask[0]!
    for i in [:bs.size] do
      seen := seen || mask[i]!
      out := out.push (mask[i+1]! || (seen && bs[i]! == 47))
    return out
  | other =>
    let mut out := (Array.mkEmpty (bs.size+1)).push false
    for i in [:bs.size] do
      out := out.push (mask[i]! && accepts bs[i]! other)
    return out

private def runGlob (terms : List Term) (s : String) : Bool := Id.run do
  let bs := s.toUTF8.data
  let empty := Array.replicate (bs.size+1) false
  let mut mask := empty.set! 0 true
  for t in terms do
    match t with
    | .atom a => mask := advance bs mask a
    | .alternatives choices =>
      let mut next := empty
      for ch in choices do
        let m := ch.foldl (advance bs) mask
        next := next.zipWith (· || ·) m
      mask := next
  return mask[bs.size]!

private def hit (p : String) (baseName : String) (isDir : Bool) (r : Rule) : Bool := Id.run do
  if r.onlyDir && !isDir then return false
  if !p.startsWith r.basePrefix || p.isEmpty then return false
  match r.pattern with
  | .literal true s => return baseName == s
  | .nameSuffix s => return baseName.endsWith s
  | .literal false s => return p == r.basePrefix ++ s
  | .glob ts => return runGlob ts ((p.dropPrefix r.basePrefix).toString)

/-- Status of this entry: none = no matching rule, some false = whitelist.
Traversal handles descendants of a wholly skipped directory. -/
def decision? (rules : List Rule) (path : String) (isDir : Bool) : Option Bool :=
  let p := normalize path
  let name := (p.splitOn "/").getLastD ""
  (rules.findRev? (hit p name isDir)).map (!·.negated)

def ignored (rules : List Rule) (path : String) (isDir : Bool) : Bool :=
  (decision? rules path isDir).getD false

/-- Compiling in batches preserves the ordering of lines. -/
theorem compile_append (base : String) (lo hi : List String) :
    compile base (lo ++ hi) = compile base lo ++ compile base hi := by
  simp only [compile, List.filterMap_append]

private theorem lastMatchAppend {α : Type} (p : α → Bool) (lo hi : List α) :
    (lo ++ hi).findRev? p = (hi.findRev? p).orElse (fun _ => lo.findRev? p) := by
  induction lo with
  | nil =>
    rw [List.nil_append]
    cases hi.findRev? p <;> rfl
  | cons x xs ih =>
    simp only [List.cons_append, List.findRev?, ih]
    cases h : hi.findRev? p <;> simp [h]

/-- Higher-priority rule sets decide first; look in the lower-priority set
only when the higher one has no matching rule. -/
theorem priority (lo hi : List Rule) (path : String) (dir : Bool) :
    decision? (lo ++ hi) path dir =
      (decision? hi path dir).orElse (fun _ => decision? lo path dir) := by
  simp only [decision?, lastMatchAppend]
  cases hi.findRev? (hit (normalize path) (((normalize path).splitOn "/").getLastD "") dir) <;> rfl

def mark (file : String) (r : Rule) : Rule := {r with origin := file}

def explain? (rules : List Rule) (path display : String) (isDir cli : Bool) : Option String := do
  let p := normalize path
  let name := (p.splitOn "/").getLastD ""
  let r ← rules.findRev? (hit p name isDir)
  let verb := if r.negated then "whitelisting " else "ignoring "
  let dir := toString r.onlyDir
  let state := if r.negated then "Whitelist" else "Ignore"
  let fromStr := if cli then "None" else "Some(" ++ reprStr r.origin ++ ")"
  let desc := "Glob { from: " ++ fromStr ++ ", original: " ++ reprStr r.original ++
    ", actual: " ++ reprStr r.actual ++ ", is_whitelist: " ++ toString (cli || r.negated) ++ ", is_only_dir: " ++ dir ++ " }"
  let spec := if cli then "Override(Glob(Matched(" ++ desc ++ ")))"
              else if r.origin.isEmpty then "Hidden" else "Gitignore(" ++ desc ++ ")"
  return "DEBUG ignore::walk] " ++ verb ++ display ++ ": " ++ state ++ "(IgnoreMatch(" ++ spec ++ "))"

end Tokei.Ignore

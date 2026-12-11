import Zox.Types
namespace Zox.Glob

open Zox.Types

private inductive Atom where
  | literal (c : Char)
  | one
  | charSet (negated : Bool) (ranges : List (Char × Char))
  | star
  | dirs

-- A singleton is the closed interval (c,c). A '-' without both endpoints
-- is a singleton too. A backwards range contains no characters.
private def intervals : List Char → List (Char × Char)
  | lo :: '-' :: hi :: cs => (lo, hi) :: intervals cs
  | c :: cs => (c, c) :: intervals cs
  | [] => []

private structure Issue where
  pos : Nat
  detail : String

private inductive Phase where
  | plain (componentStart : Bool)
  | bracket (openPos : Nat) (negated : Bool) (bodyRev : List Char)

-- Positions count Unicode scalar values within *one* pattern, not UTF-8 bytes.
private def scan (cs : List Char) (pos : Nat) (phase : Phase) (acc : List Atom) :
    Except Issue (List Atom) :=
  match phase, cs with
  | .plain _, [] => .ok acc.reverse
  | .bracket p _ _, [] => .error ⟨p, "invalid range pattern"⟩
  | .bracket p neg body, ']' :: tail =>
    if body.isEmpty then
      scan tail (pos + 1) (.bracket p neg [']']) acc
    else
      scan tail (pos + 1) (.plain false) (.charSet neg (intervals body.reverse) :: acc)
  | .bracket p neg body, c :: tail =>
    scan tail (pos + 1) (.bracket p neg (c :: body)) acc
  | .plain _, '[' :: '!' :: tail => scan tail (pos + 2) (.bracket pos true []) acc
  | .plain _, '[' :: tail => scan tail (pos + 1) (.bracket pos false []) acc
  | .plain _, '*' :: '*' :: '*' :: _ =>
    .error ⟨pos + 2, "wildcards are either regular `*` or recursive `**`"⟩
  | .plain true, '*' :: '*' :: '/' :: tail =>
    -- The following slash belongs to **/. As the last token a recursive
    -- wildcard can accept the entire remainder, including a final component.
    let a := if tail.isEmpty then Atom.star else Atom.dirs
    scan tail (pos + 3) (.plain true) (a :: acc)
  | .plain true, ['*', '*'] => .ok (Atom.star :: acc).reverse
  | .plain atStart, '*' :: '*' :: _ =>
    .error ⟨if atStart then pos + 2 else pos - 1, "recursive wildcards must form a single path component"⟩
  | .plain _, '*' :: tail => scan tail (pos + 1) (.plain false) (.star :: acc)
  | .plain _, '?' :: tail => scan tail (pos + 1) (.plain false) (.one :: acc)
  | .plain _, c :: tail => scan tail (pos + 1) (.plain (c == '/')) (.literal c :: acc)
termination_by structural cs

-- row[j] is true iff the already processed atoms match exactly the first j
-- characters of the candidate. For '*', each true cell reaches all later cells.
private def starRow : List Bool → List Bool
  | [] => []
  | false :: rest => false :: starRow rest
  | true :: rest => true :: rest.map (fun _ => true)

-- For **/ we may stay put, or land just after '/' if there was a reachable
-- earlier cell. In particular this cannot land inside a basename.
private def dirCells (earlier : Bool) (chars : List Char) (cells : List Bool) : List Bool :=
  match chars, cells with
  | c :: cs, b :: bs =>
    (b || (earlier && c == '/')) :: dirCells (earlier || b) cs bs
  | _, _ => []

private def oneRow (f : Char → Bool) (cs : List Char) (row : List Bool) : List Bool :=
  false :: List.zipWith (fun c b => b && f c) cs row

private def advance (cs : List Char) (row : List Bool) : Atom → List Bool
  | .literal c => oneRow (· == c) cs row
  | .one => oneRow (fun _ => true) cs row
  | .charSet neg ranges => oneRow (fun c =>
      (ranges.any (fun (lo, hi) => decide (lo ≤ c ∧ c ≤ hi))) != neg) cs row
  | .star => starRow row
  | .dirs =>
    match row with
    | [] => []
    | b :: bs => b :: dirCells b cs bs

private theorem starWidth (row : List Bool) : (starRow row).length = row.length := by
  induction row with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [starRow, ih]

private theorem dirsWidth (cs : List Char) (bs : List Bool) (earlier : Bool)
    (h : bs.length = cs.length) : (dirCells earlier cs bs).length = cs.length := by
  induction cs generalizing bs earlier with
  | nil => rfl
  | cons c cs ih =>
    cases bs with
    | nil => simp at h
    | cons b bs =>
      have h' : bs.length = cs.length := Nat.succ.inj h
      exact congrArg Nat.succ (ih bs (earlier || b) h')

-- Every row, including the final one whose last cell we read, represents
-- all path prefixes from length 0 to length cs.length without truncation.
private theorem advanceWidth (cs : List Char) (row : List Bool) (a : Atom)
    (h : row.length = cs.length + 1) : (advance cs row a).length = cs.length + 1 := by
  cases a with
  | literal _ | one | charSet _ _ => simp [advance, oneRow, h]
  | star => exact (starWidth row).trans h
  | dirs =>
    cases row with
    | nil => simp at h
    | cons b bs => exact congrArg Nat.succ (dirsWidth cs bs b (Nat.succ.inj h))

private theorem foldWidth (cs : List Char) (atoms : List Atom) (row : List Bool)
    (h : row.length = cs.length + 1) :
    (atoms.foldl (advance cs) row).length = cs.length + 1 := by
  induction atoms generalizing row with
  | nil => exact h
  | cons a rest ih => exact ih _ (advanceWidth cs row a h)

private def fullMatch (cs : List Char) (initial : List Bool) (width : initial.length = cs.length + 1)
    (atoms : List Atom) : Bool :=
  let row := atoms.foldl (advance cs) initial
  have h : row.length = cs.length + 1 := foldWidth cs atoms initial width
  row.getLast (by
    intro empty
    rw [empty] at h
    exact Nat.noConfusion h)

private structure Rules where
  literals : List String := []
  patterns : List (List Atom) := []

private def insertRule (r : Rules) (p : String) : Except String Rules :=
  let cs := p.toList
  if cs.any (fun c => c == '*' || c == '?' || c == '[') then
    match scan cs 0 (.plain true) [] with
    | .ok atoms => .ok { r with patterns := atoms :: r.patterns }
    | .error e => .error ("invalid glob in _ZO_EXCLUDE_DIRS: " ++ p ++
        "\n\nCaused by:\n    Pattern syntax error near position " ++ toString e.pos ++ ": " ++ e.detail)
  else
    .ok { r with literals := p :: r.literals }

private def matchesRules (r : Rules) (path : String) : Bool :=
  if r.literals.contains path then true else
    match r.patterns with
    | [] => false
    | ps =>
      let chars := path.toList
      let initial := true :: chars.map (fun _ => false)
      ps.any (fullMatch chars initial (by simp [initial]))

/-- Compile the POSIX colon-separated list once. The resulting predicate tests
    the entire supplied spelling; it does not expand the shell, walk the file
    system, take a basename, or resolve a relative pattern against the cwd.
    An ordinary wildcard can consume '/' and leading dots. When the setting
    is absent, only HOME itself is excluded (not its descendants). -/
def compile (ctx : Context) : Except String (String → Bool) :=
  match lookup ctx.env "_ZO_EXCLUDE_DIRS" with
  | some setting => do
    let rules ← (setting.splitOn ":").foldlM insertRule {}
    return matchesRules rules
  | none =>
    match ctx.home? with
    | some home => .ok (· == home)
    | none => .ok (fun _ => false)

end Zox.Glob

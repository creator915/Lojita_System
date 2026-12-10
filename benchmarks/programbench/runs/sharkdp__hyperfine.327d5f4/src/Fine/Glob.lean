import Fine.Script
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
namespace Fine.Glob
open LojitaCtx.Posix

-- Keep the source spelling as well as characters with their quoting status.
-- Deferred shell expressions belong to the downstream script parser, not the FS.
private inductive Mark where
  | bare (c : Char)
  | lit (c : Char)
  | deferred (c : Char)

private def Mark.val : Mark → Char
  | .bare c | .lit c | .deferred c => c

private def spelling (ms : List Mark) := String.ofList (ms.map Mark.val)

private inductive Piece where
  | word (raw : String) (chars : List Mark)
  | copy (raw : String)

private inductive Mode where
  | plain | single | double | comment
  deriving BEq

private structure Buffer where
  raw : List Char := []
  chars : List Mark := []

private def Buffer.flush (w : Buffer) (acc : List Piece) : List Piece :=
  if w.raw.isEmpty then acc
  else .word (String.ofList w.raw.reverse) w.chars.reverse :: acc

private def separator (c : Char) : Bool :=
  c.isWhitespace || [';', '|', '&', '<', '>', '(', ')'].contains c

private def dollarOrTick (c : Char) : Bool := c == '$' || c.toNat == 96

private def scan (src : List Char) (q : Mode) (w : Buffer) (acc : List Piece) :
    Option (List Piece) :=
  match src with
  | [] =>
    match q with
    | .plain => some (w.flush acc).reverse
    | .comment => some ((.copy (String.ofList w.raw.reverse) :: acc).reverse)
    | _ => none
  | c :: cs =>
    let raw := c :: w.raw
    if q == .comment then
      if c == '\n' then scan cs .plain {} (.copy (String.ofList raw.reverse) :: acc)
      else scan cs .comment {raw} acc
    else if q == .single then
      if c == '\'' then scan cs .plain {w with raw} acc
      else scan cs q ⟨raw, .lit c :: w.chars⟩ acc
    else if c == '\\' then
      match cs with
      | [] => none
      | d :: ds =>
        let chars := if d == '\n' then w.chars
          else if q == .plain || d == '"' || d == '\\' || dollarOrTick d then .lit d :: w.chars
          else .lit d :: .lit '\\' :: w.chars
        scan ds q ⟨d :: raw, chars⟩ acc
    else if c == '"' then
      scan cs (if q == .plain then .double else .plain) {w with raw} acc
    else if q == .plain && c == '\'' then scan cs .single {w with raw} acc
    else if q == .plain && separator c then
      scan cs q {} (.copy (String.singleton c) :: w.flush acc)
    else if q == .plain && c == '#' && w.raw.isEmpty then scan cs .comment {raw} acc
    else
      let m := if dollarOrTick c then Mark.deferred c else if q == .plain then .bare c else .lit c
      scan cs q ⟨raw, m :: w.chars⟩ acc

-- Bracket expressions: literals (including an initial ']'), ranges, negation
-- and the C-locale POSIX character classes. Only a bare '-' makes a range.
private inductive Member where
  | ch (c : Char) (dash : Bool)
  | pred (accept : Char → Bool)

private def inClass (c : Char) : List Member → Bool
  | .ch lo _ :: .ch '-' true :: .ch hi _ :: rest =>
    (lo ≤ c && c ≤ hi) || inClass c rest
  | .ch x _ :: rest => c == x || inClass c rest
  | .pred p :: rest => p c || inClass c rest
  | [] => false

private def namedClass : String → Option (Char → Bool)
  | "alnum" => some fun c => c.isAlpha || c.isDigit
  | "alpha" => some Char.isAlpha
  | "blank" => some fun c => c == ' ' || c == '\t'
  | "cntrl" => some fun c => c.toNat < 32 || c.toNat == 127
  | "digit" => some Char.isDigit
  | "graph" => some fun c => '!' ≤ c && c ≤ '~'
  | "lower" => some fun c => 'a' ≤ c && c ≤ 'z'
  | "print" => some fun c => ' ' ≤ c && c ≤ '~'
  | "punct" => some fun c => '!' ≤ c && c ≤ '~' && !(c.isAlpha || c.isDigit)
  | "space" => some fun c => c == ' ' || (9 ≤ c.toNat && c.toNat ≤ 13)
  | "upper" => some fun c => 'A' ≤ c && c ≤ 'Z'
  | "xdigit" => some fun c => c.isDigit || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')
  | _ => none

private def namedAt (ms : List Mark) : Option ((Char → Bool) × List Mark) := do
  let .bare ':' :: xs := ms | none
  let name := xs.takeWhile fun | .bare c => c.isAlpha | _ => false
  let .bare ':' :: .bare ']' :: rest := xs.drop name.length | none
  return (← namedClass (spelling name), rest)

private def classBody : Nat → List Mark → List Member → Option (List Member × List Mark)
  | n+1, m :: ms, acc =>
    match m with
    | .bare ']' => if acc.isEmpty then classBody n ms [.ch ']' false] else some (acc.reverse, ms)
    | .bare '[' =>
      match namedAt ms with
      | some (p, rest) => classBody n rest (.pred p :: acc)
      | none => classBody n ms (.ch '[' false :: acc)
    | .bare '-' => classBody n ms (.ch '-' true :: acc)
    | _ => classBody n ms (.ch m.val false :: acc)
  | _, _, _ => none

private inductive Atom where
  | lit (c : Char)
  | one (accept : Char → Bool)
  | star

private def compile : Nat → List Mark → List Atom
  | n+1, .bare '*' :: ms => .star :: compile n ms
  | n+1, .bare '?' :: ms => .one (fun _ => true) :: compile n ms
  | n+1, .bare '[' :: ms =>
    let (neg, body) := match ms with
      | .bare '!' :: xs | .bare '^' :: xs => (true, xs)
      | xs => (false, xs)
    match classBody body.length body [] with
    | some (members, rest) => .one (fun c => inClass c members != neg) :: compile n rest
    | none => .lit '[' :: compile n ms
  | n+1, m :: ms => .lit m.val :: compile n ms
  | _, _ => []

private inductive Segment where
  | text (s : String)
  | glob (allowsDot : Bool) (atoms : List Atom)

private def segment (ms : List Mark) : Segment :=
  let atoms := compile ms.length ms
  if atoms.any (fun | .lit _ => false | _ => true) then
    .glob (match atoms with | .lit '.' :: _ => true | _ => false) atoms
  else .text (spelling ms)

-- Never normalize path separators. Empty components represent leading,
-- repeated, or trailing slashes; quoted/escaped slashes are still separators.
private def splitPath : List Mark → List Mark → List Segment → List Segment
  | [], part, acc => (segment part.reverse :: acc).reverse
  | m :: ms, part, acc =>
    if m.val == '/' then splitPath ms [] (segment part.reverse :: acc)
    else splitPath ms (m :: part) acc

private def prefixOr (seen : Bool) : List Bool → List Bool
  | [] => []
  | b :: bs => let v := seen || b; v :: prefixOr v bs

-- After each atom, row[j] says exactly whether it matched the first j
-- characters. A star takes the prefix-OR; no exponential star backtracking.
private def matchName (atoms : List Atom) (name : String) : Bool :=
  let cs := name.toList
  let row := atoms.foldl (fun prev atom => match atom with
    | .star => prefixOr false prev
    | .lit x => false :: cs.zipWith (fun c b => b && c == x) prev
    | .one f => false :: cs.zipWith (fun c b => b && f c) prev)
    (true :: cs.map fun _ => false)
  row.getLast? == some true

private def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
private def hFd : .fdIoCap ∈ CoreCaps := .head _
private def bytes (s : String) : Bytes := s.toUTF8.data.toList

private def collectMatch (allowsDot : Bool) (atoms : List Atom) (acc : List String)
    (e : DirEntry) : List String := Id.run do
  let some s := String.fromUTF8? e.name.toByteArray | return acc
  if s.isEmpty || s == "." || s == ".." || (s.startsWith "." && !allowsDot) then return acc
  if s.contains '/' || s.contains (Char.ofNat 0) then return acc
  return if matchName atoms s then s :: acc else acc

-- Drain even short batches until EOF. FreeSys must be finite: on a read
-- error or budget exhaustion discard the incomplete listing, never publish it.
private def readMatches (fd : Fd) (dot : Bool) (atoms : List Atom) :
    Nat → List String → FreeSys CoreCaps (List String)
  | 0, _ => pure []
  | n+1, acc => do
    match ← FreeSys.call (PolyOp.observe (.dirEntries fd 4096)).toSys hFs with
    | .ok [] => return acc
    | .ok es => readMatches fd dot atoms n (es.foldl (collectMatch dot atoms) acc)
    | .err .EINTR => readMatches fd dot atoms n acc
    | _ => return []

private def listMatching (dir : String) (dot : Bool) (atoms : List Atom) :
    FreeSys CoreCaps (List String) := do
  let path := bytes (if dir.isEmpty then "." else dir)
  let .ok fd ← FreeSys.call
      (PolyOp.acquire (.openFile none path {directory := true, cloexec := true} 0)).toSys hFs
    | return []
  let names ← readMatches fd dot atoms 1024 []
  let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hFd
  return names

-- Literal suffixes after a wildcard must really exist. lstat admits a
-- dangling symlink as the final name; a final slash requires a directory.
private def literalLeaf (path : String) (dirOnly : Bool) : FreeSys CoreCaps (List String) := do
  let .ok st ← FreeSys.call (PolyOp.getAttr (.stat (.atPath none (bytes path) dirOnly))).toSys hFs
    | return []
  if dirOnly then
    match st.kind with
    | .directory => return [path]
    | _ => return []
  else return [path]

private def walk : List Segment → String → FreeSys CoreCaps (List String)
  | [], _ => pure []
  | .text t :: rest, dir =>
    let path := dir ++ t
    if rest.isEmpty then literalLeaf path t.isEmpty else walk rest (path ++ "/")
  | .glob dot atoms :: rest, dir => do
    let paths := (← listMatching dir dot atoms).map (dir ++ ·)
    if rest.isEmpty then return paths
    let nested ← paths.mapM (fun path => walk rest (path ++ "/"))
    return nested.flatten

private def shellQuote (s : String) : String := "'" ++ s.replace "'" "'\\''" ++ "'"

private def expandWord (env : Fine.Script.Env) (raw : String) (ms : List Mark) :
    FreeSys CoreCaps String := do
  let home := if raw == "~" || raw.startsWith "~/" then env.lookup "HOME" else none
  if ms.any (fun | .deferred _ => true | _ => false) then
    -- Don't make an unexpanded parameter or command substitution into a
    -- quoted literal just because there's glob syntax elsewhere in the word.
    return match home with
      | some h => shellQuote h ++ String.ofList (raw.toList.drop 1)
      | none => raw
  let chars := match home with
    | none => ms
    | some h => h.toList.map Mark.lit ++ ms.drop 1
  let fallback := fun () => if home.isSome then shellQuote (spelling chars) else raw
  if !ms.any (fun | .bare '*' | .bare '?' | .bare '[' => true | _ => false) then
    return fallback ()
  let parts := splitPath chars [] []
  if !parts.any (fun | .glob .. => true | _ => false) then return fallback ()
  let hits ← walk parts ""
  if hits.isEmpty then return fallback ()
  return String.intercalate " " ((hits.mergeSort (fun a b => decide (a ≤ b))).map shellQuote)

/-- Preprocess shell pathname and HOME tilde expansions. Only the contents
of expanded words are replaced. No shell process or global chdir is used. -/
def expand (env : Fine.Script.Env) (source : String) : FreeSys CoreCaps String := do
  let cs := source.toList
  if !cs.any (fun c => c == '*' || c == '?' || c == '[' || c == '~') then return source
  let some ps := scan cs .plain {} [] | return source
  return String.join (← ps.mapM fun
    | .copy s => pure s
    | .word raw ms => expandWord env raw ms)

end Fine.Glob

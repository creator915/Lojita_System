import Rg.Types
import LojitaCtx.Posix.Types
namespace Rg.InputRules
open Rg.Types

-- Each glob is matched by scanning a Boolean row of path suffixes per token.
-- Wildcards and brace alternatives do not generate recursive trial matches.
inductive Atom where
  | lit (c : Char)
  | any
  | charset (neg : Bool) (ranges : List (Char × Char))
  | star (slashOK : Bool)
  | levels   -- zero or more whole components, including their trailing slashes
  | altOpen | altNext | altClose

private def ranges : List (Char × Bool) → List (Char × Char)
  | (a, _) :: ('-', false) :: (b, _) :: es => (a,b) :: ranges es
  | (a, _) :: es => (a,a) :: ranges es
  | [] => []

private def readClass (acc : List (Char × Bool)) : List Char →
    Option (List (Char × Char) × List Char)
  | [] => none
  | ']' :: tail => if acc.isEmpty then readClass [(']',false)] tail
                    else some (ranges acc.reverse, tail)
  | '\\' :: c :: tail => readClass ((c,true) :: acc) tail
  | c :: tail => readClass ((c,false) :: acc) tail

private def lex : Nat → List Char → Bool → Nat → List Atom → Except String (List Atom)
  | 0, _, _, _, _ => .error "invalid glob"
  | _+1, [], _, d, ts =>
    if d != 0 then .error "unclosed alternate group; missing '}' (maybe escape '{' with '[{]'?)" else .ok ts
  | n+1, '*'::'*'::'/'::cs, true, d, ts => lex n cs true d (.levels :: ts)
  | n+1, ['*','*'], true, d, ts => lex n [] false d (.star true :: ts)
  | n+1, '*'::cs, _, d, ts => lex n cs false d (.star false :: ts)
  | n+1, '?'::cs, _, d, ts => lex n cs false d (.any :: ts)
  | n+1, '/'::cs, _, d, ts => lex n cs true d (.lit '/' :: ts)
  | n+1, '{'::cs, _, d, ts => lex n cs true (d+1) (.altOpen :: ts)
  | n+1, ','::cs, _, d+1, ts => lex n cs true (d+1) (.altNext :: ts)
  | n+1, '}'::cs, _, d+1, ts => lex n cs false d (.altClose :: ts)
  | _+1, '}'::_, _, 0, _ => .error "unopened alternate group; missing '{' (maybe escape '}' with '[}]'?)"
  | n+1, '\\'::c::cs, _, d, ts => lex n cs false d (.lit c :: ts)
  | _+1, ['\\'], _, _, _ => .error "dangling '\\\\'"
  | n+1, '['::cs, _, d, ts =>
    let neg := cs.head? == some '!' || cs.head? == some '^'
    match readClass [] (if neg then cs.drop 1 else cs) with
    | none => .error "unclosed character class; missing ']'"
    | some (rs,rest) => lex n rest false d (.charset neg rs :: ts)
  | n+1, c::cs, _, d, ts => lex n cs false d (.lit c :: ts)

private def one (chars : List Char) (row : List Bool) (accept : Char → Bool) : List Bool :=
  false :: chars.zipWith (fun c ok => ok && accept c) row

-- row is ordered from the empty suffix back to the full path. Each scan
-- computes a suffix closure without revisiting any matched segment.
private def starScan (slashOK levels : Bool) (prev found : Bool) (rev : List Bool) :
    List Char → List Bool → List Bool
  | c :: cs, ok :: rs =>
    let ext := if levels then found || (c == '/' && prev) else found && (slashOK || c != '/')
    let here := ok || ext
    starScan slashOK levels ok (if levels then ext else here) (here :: rev) cs rs
  | _, _ => rev.reverse

private def repeatRow (chars : List Char) (row : List Bool) (slashOK levels : Bool) : List Bool :=
  match row with
  | [] => []
  | ok :: rs => starScan slashOK levels ok (!levels && ok) [ok] chars rs

private abbrev Row := List Bool
private abbrev Alts := List (Row × Row)

private def step (chars : List Char) (s : Row × Alts) (t : Atom) : Row × Alts :=
  let (r, stack) := s
  match t with
  | .lit c => (one chars r (· == c),stack)
  | .any => (one chars r (· != '/'),stack)
  | .charset neg rs => (one chars r (fun c => c != '/' && ((rs.any (fun p => p.1 ≤ c && c ≤ p.2)) != neg)),stack)
  | .star slashOK => (repeatRow chars r slashOK false,stack)
  | .levels => (repeatRow chars r true true,stack)
  | .altClose => (r,(r,[]) :: stack)
  | .altNext => match stack with
    | (resume,alts) :: rest => (resume,(resume,if alts.isEmpty then r else r.zipWith (· || ·) alts) :: rest)
    | [] => s
  | .altOpen => match stack with
    | (_,alts) :: rest => (if alts.isEmpty then r else r.zipWith (· || ·) alts,rest)
    | [] => s

structure Glob where
  positive : Bool
  basenameOnly : Bool
  tokens : List Atom

def compileGlob (s : String) : Except String Glob := do
  let neg := s.startsWith "!"
  let pat := if neg then (s.drop 1).toString else s
  let cs := pat.toList
  let anchored := cs.contains '/'
  let cs := if cs.head? == some '/' then cs.drop 1 else cs
  let ts ← (lex (cs.length+1) cs true 0 []).mapError fun e => "rg: error parsing glob '" ++ s ++ "': " ++ e ++ "\n"
  return ⟨!neg,!anchored,ts⟩

private def trimPath : List Char → List Char
  | '.' :: '/' :: cs => trimPath cs
  | '/' :: cs => trimPath cs
  | cs => cs

def Glob.matches (g : Glob) (path : String) : Bool :=
  let rev := (trimPath path.toList).reverse
  let chars := if g.basenameOnly then rev.takeWhile (· != '/') else rev
  let init : Row × Alts := (true :: List.replicate chars.length false, [])
  let (row,_) := g.tokens.foldl (step chars) init
  row.getLast?.getD false

def validate (o : Opts) : Except String Unit := do
  for p in o.all "pre-glob" do
    let _ ← compileGlob p
  return ()

def preMatch (o : Opts) (path : String) : Bool :=
  let pats := o.all "pre-glob"
  if pats.isEmpty then true else
  let ignoreCase := o.on "glob-case-insensitive"
  let name := if ignoreCase then path.toLower else path
  let gs := pats.filterMap (fun s => (compileGlob (if ignoreCase then s.toLower else s)).toOption)
  gs.foldl (fun use g => if g.matches name then g.positive else use) (!(gs.any Glob.positive))

structure Filter where
  program : String
  args : List String
  pre : Bool
  deriving Repr

-- Decompressors read stdin, so filenames cannot be interpreted as options.
private def compressed? (path : String) : Option Filter :=
  let ext := (path.splitOn ".").getLast?.getD ""
  let tool : Option String := match ext with
    | "gz" | "tgz" | "Z" => some "gzip"
    | "bz2" | "tbz2" => some "bzip2"
    | "xz" | "txz" | "lzma" => some "xz"
    | "lz4" => some "lz4"
    | "br" => some "brotli"
    | "zst" | "zstd" | "tzst" => some "zstd"
    | _ => none
  if !path.contains '.' then none else tool.map fun t => ⟨t,["-d","-c","--",path],false⟩

-- A later positive --pre or --search-zip replaces the other mode. In
-- particular no filter (even a named preprocessor) consumes borrowed stdin.
private inductive Mode where
  | plain | pre (program : String) | zip

private def mode (o : Opts) : Mode :=
  o.opts.foldr (fun (k,v) m => match k with
    | "pre" => if v.isEmpty then (match m with | .pre _ => .plain | _ => m) else .pre v
    | "search-zip" => .zip
    | "no-search-zip" => (match m with | .zip => .plain | _ => m)
    | "no-pre" => (match m with | .pre _ => .plain | _ => m)
    | _ => m) .plain

def select (o : Opts) (path : String) : Option Filter :=
  if path == "-" then none else
  match mode o with
  | .plain => none
  | .zip => compressed? path
  | .pre cmd =>
    if preMatch o path then some ⟨cmd, [if path.startsWith "-" then "./" ++ path else path], true⟩
    else none

end Rg.InputRules

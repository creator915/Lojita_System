import FdFind.Pattern
import FdFind.Types
namespace FdFind.IgnoreRules
open FdFind.Types

-- The matching coordinate system is independent of how fd will display a path.
def cleanAbs (p : String) : String :=
  let pieces := (p.splitOn "/").foldl (fun (acc : List String) part =>
    if part.isEmpty || part == "." then acc
    else if part == ".." then acc.drop 1
    else part :: acc) []
  "/" ++ String.intercalate "/" pieces.reverse

def absolute (cwd p : String) : String :=
  cleanAbs (if p.startsWith "/" then p else joinPath cwd p)

-- Outermost first. The search root itself is entered by the walker.
def ancestors (p : String) : List String :=
  let comps := ((cleanAbs p).splitOn "/").filter (!·.isEmpty)
  let (_, rev) := comps.foldl (fun (pair : String × List String) comp =>
    (joinPath pair.1 comp, pair.1 :: pair.2)) ("/", [])
  rev.reverse

def relative? (base path : String) : Option String :=
  if base == path then some ""
  else
    let pre := if base.endsWith "/" then base else base ++ "/"
    if path.startsWith pre then some (path.drop pre.length).toString else none

structure Rule where
  glob : String
  literal : Option String
  matcher : Option (String → Bool) := none
  byPath : Bool
  dirOnly : Bool
  skip : Bool
  deriving Inhabited

structure Source where
  base : String
  -- Highest priority first (last applicable line in this file wins).
  rules : List Rule
  deriving Inhabited

inductive Level where
  | fd | dot | vcs | info | globalGit | custom | globalFd
  deriving Inhabited, Repr

structure Context where
  cwd : String := "/"
  root : String := "/"
  overrideRoot : String := "/"
  repo : Option String := none
  excludes : List Rule := []
  fd : List Source := []
  dot : List Source := []
  vcs : List Source := []
  info : List Source := []
  globalGit : List Rule := []
  custom : List Rule := []
  globalFd : List Rule := []
  deriving Inhabited

def Context.add (ctx : Context) (level : Level) (base : String) (rs : List Rule) : Context :=
  if rs.isEmpty then ctx else
  let file := Source.mk base rs
  match level with
  | .fd => {ctx with fd := file :: ctx.fd}
  | .dot => {ctx with dot := file :: ctx.dot}
  | .vcs => {ctx with vcs := file :: ctx.vcs}
  | .info => {ctx with info := file :: ctx.info}
  | .globalGit => {ctx with globalGit := rs ++ ctx.globalGit}
  | .custom => {ctx with custom := rs ++ ctx.custom}
  | .globalFd => {ctx with globalFd := rs ++ ctx.globalFd}

private inductive Scan where
  | body
  | bracket (prev : Option Char) (dash : Bool)

private def unclosed := "unclosed character class; missing ']'"

private def badRange (lo hi : Char) : String :=
  "invalid range; '" ++ String.singleton lo ++ "' > '" ++ String.singleton hi ++ "'"

-- Validate without running the glob against a guessed input. Escaped operators
-- and brackets/braces in a class are data, not group delimiters.
private def globError : List Char → Nat → Scan → Option String
  | [], _, .bracket .. => some unclosed
  | [], _+1, .body => some "unclosed alternate group; missing '}' (maybe escape '{' with '[{]'?)"
  | [], 0, .body => none
  | '\\' :: [], _, .body => some "dangling '\\'"
  | '\\' :: _ :: tail, group, .body => globError tail group .body
  | '[' :: '!' :: tail, group, .body
  | '[' :: '^' :: tail, group, .body =>
    globError tail group (.bracket none false)
  | '[' :: tail, group, .body => globError tail group (.bracket none false)
  | '{' :: tail, n, .body => globError tail (n+1) .body
  | '}' :: _, 0, .body => some "unopened alternate group; missing '{' (maybe escape '}' with '[}]'?)"
  | '}' :: tail, n+1, .body => globError tail n .body
  | _ :: tail, group, .body => globError tail group .body
  | ']' :: tail, group, .bracket (some _) _ => globError tail group .body
  | '-' :: tail, group, .bracket (some prev) false =>
    globError tail group (.bracket (some prev) true)
  | '\\' :: c :: tail, group, .bracket prev dash =>
    if dash && prev.any (· > c) then some (badRange (prev.getD c) c)
    else globError tail group (.bracket (some c) false)
  | c :: tail, group, .bracket prev dash =>
    if dash && prev.any (· > c) then some (badRange (prev.getD c) c)
    else globError tail group (.bracket (some c) false)

private def trimReversed : List Char → List Char
  | [] => []
  | c :: tail =>
    if (c == ' ' || c == '\t' || c == '\r') &&
        (tail.takeWhile (· == '\\')).length % 2 == 0 then trimReversed tail
    else c :: tail

private def literalChars : List Char → List Char → Option String
  | [], rev => some (.ofList rev.reverse)
  | '\\' :: c :: tail, rev => literalChars tail (c :: rev)
  | c :: tail, rev =>
    if c == '*' || c == '?' || c == '[' || c == '{' then none
    else literalChars tail (c :: rev)

-- Ignore files, unlike explicit -E overrides, accept an unmatched opening
-- bracket as a literal. Preserve escapes when deciding whether a close exists.
private def hasEnd : List Char → Bool
  | [] => false
  | '\\' :: _ :: cs => hasEnd cs
  | ']' :: _ => true
  | _ :: cs => hasEnd cs

private def relaxed : List Char → List Char
  | [] => []
  | '\\' :: c :: cs => '\\' :: c :: relaxed cs
  | '[' :: cs =>
    let more := match cs with | '^' :: t | '!' :: t => t | t => t
    let tail := match more with | ']' :: t => t | t => t
    if hasEnd tail then '[' :: relaxed cs else '\\' :: '[' :: relaxed cs
  | c :: cs => c :: relaxed cs

def parseLine (raw : String) (permissive : Bool := false) : Except String (Option Rule) :=
  let line := String.ofList (trimReversed raw.toList.reverse).reverse
  if line.isEmpty || line.startsWith "#" then .ok none else
  let neg := line.startsWith "!"
  let body := if neg then (line.drop 1).toString else line
  let dirOnly := body.endsWith "/"
  let anchored := body.startsWith "/"
  let body := if dirOnly then (body.dropEnd 1).toString else body
  let body := if anchored then (body.drop 1).toString else body
  let body := if body.startsWith "\\!" || body.startsWith "\\#" then (body.drop 1).toString else body
  if body.isEmpty then .ok none else
  let body := if permissive then String.ofList (relaxed body.toList) else body
  let cs := body.toList
  match globError cs 0 .body with
  | some err => .error ("error parsing glob '" ++ raw ++ "': " ++ err)
  | none =>
    let lit := literalChars cs []
    let compiled := if lit.isSome then none else (FdFind.Pattern.compileGlob body true).toOption
    .ok (some { glob := body, literal := lit, matcher := compiled,
                byPath := anchored || body.contains '/', dirOnly, skip := !neg })

structure Doc where
  rules : List Rule := []
  -- Errors in source order (line number, diagnostic).
  errors : List (Nat × String) := []
  deriving Inhabited

def parseFile (contents : String) : Doc :=
  let txt := if contents.startsWith "\uFEFF" then (contents.drop 1).toString else contents
  let (_, doc) := (txt.splitOn "\n").foldl (fun (acc : Nat × Doc) line =>
    let (n, d) := acc
    let line := if line.endsWith "\r" then (line.dropEnd 1).toString else line
    let d := match parseLine line true with
      | .error msg => {d with errors := (n,msg) :: d.errors}
      | .ok (some r) => {d with rules := r :: d.rules}
      | .ok none => d
    (n+1, d)) (1, {})
  {doc with errors := doc.errors.reverse}

-- Each -E argument is one *negative override*, not an include/exclude
-- language of its own. E.g. -E '!a' excludes the basename '!a'.
def excludes (args : List String) : Except String (List Rule) := do
  args.foldlM (fun rs arg => do
    match ← parseLine ("!" ++ arg) with
    | some r => return {r with skip := true} :: rs
    | none => return rs) []

def validate (cfg : Config) : Option String :=
  match excludes cfg.excludes with
  | .ok _ => none
  | .error why => some ("[fd error]: Malformed exclude pattern: " ++ why ++ "\n")

abbrev GlobTest := String → String → Bool → Bool

private def matchRules (test : GlobTest) (rules : List Rule) (rel name : String)
    (isDir : Bool) : Option Bool :=
  rules.findSome? fun r =>
    if r.dirOnly && !isDir then none else
    let subject := if r.byPath then rel else name
    let hit := match r.literal with
      | some s => s == subject
      | none => match r.matcher with | some f => f subject | none => test r.glob subject true
    if hit then some r.skip else none

private def matchFiles (test : GlobTest) (files : List Source) (absPath name : String)
    (isDir : Bool) : Option Bool :=
  files.findSome? fun f => (relative? f.base absPath).bind fun rel =>
    matchRules test f.rules rel name isDir

def verdict (test : GlobTest) (cfg : Config) (ctx : Context) (absPath name : String)
    (isDir : Bool) : Option Bool := Id.run do
  let path := cleanAbs absPath
  let fromCwd := (relative? ctx.cwd path).getD path
  let fromOverride := (relative? ctx.overrideRoot path).getD fromCwd
  if let some v := matchRules test ctx.excludes fromOverride name isDir then return some v
  if !cfg.noIgnore then
    if let some v := matchFiles test ctx.fd path name isDir then return some v
    if let some v := matchFiles test ctx.dot path name isDir then return some v
    if !cfg.noIgnoreVcs && (cfg.noRequireGit || ctx.repo.isSome) then
      if let some v := matchFiles test ctx.vcs path name isDir then return some v
      if let some v := matchFiles test ctx.info path name isDir then return some v
      let rel := (relative? (ctx.repo.getD ctx.root) path).getD path
      if let some v := matchRules test ctx.globalGit rel name isDir then return some v
  if let some v := matchRules test ctx.custom fromCwd name isDir then return some v
  if cfg.noIgnore then return none
  return matchRules test ctx.globalFd fromCwd name isDir

def skipped (test : GlobTest) (cfg : Config) (ctx : Context) (absPath name : String)
    (isDir : Bool) : Bool :=
  (verdict test cfg ctx absPath name isDir).getD (!cfg.hidden && name.startsWith ".")

end FdFind.IgnoreRules

import Rg.Types
import Rg.Log
import Rg.WalkCatalog
import Rg.WalkGlob
namespace Rg.WalkFilters
open Rg.Types Rg.WalkCatalog Rg.WalkGlob

-- Relative to the matcher, not the spelling used in output. Both arguments
-- name absolute paths without redundant separators or "." components.
def relative (base path : String) : String :=
  let stem := if base.endsWith "/" then base else base ++ "/"
  if path == base then ""
  else if path.startsWith stem then (path.drop stem.length).toString
  else if path.startsWith "/" then (path.drop 1).toString else path

structure Pattern where
  original : String
  actual : String
  matcher : Glob
  byPath : Bool
  dirsOnly : Bool
  allow : Bool
  deriving Inhabited

def Pattern.accepts (p : Pattern) (rel name : String) (dir : Bool) : Bool :=
  (!p.dirsOnly || dir) && p.matcher.test (if p.byPath then rel else name)

private def trimSpaces : List Char → List Char
  | ' ' :: cs =>
    match cs with
    | '\\' :: _ => ' ' :: cs
    | _ => trimSpaces cs
  | cs => cs

def globError (p msg : String) : String := "error parsing glob '" ++ p ++ "': " ++ msg

-- An ordinary ignore rule excludes; a command line glob has the opposite
-- polarity. Slashes are significant even if removed at the anchor.
def parsePattern (line : String) (over foldCase : Bool) : Except String (Option Pattern) := do
  let line := String.ofList ((trimSpaces line.toList.reverse).reverse)
  if line.isEmpty || line.startsWith "#" then return none
  let bang := line.startsWith "!"
  let body := if bang then (line.drop 1).toString else line
  let dirs := body.endsWith "/"
  let pat := if dirs then (body.dropEnd 1).toString else body
  let byPath := pat.contains '/'
  let pat := if pat.startsWith "/" then (pat.drop 1).toString else pat
  if pat.isEmpty then return none
  match compile pat foldCase with
  | .ok g =>
    let act := if !byPath then "**/" ++ pat else if pat.endsWith "/**" then pat ++ "/*" else pat
    return some ⟨line,act,g,byPath,dirs,over != bang⟩
  | .error e => throw (globError line e)

structure Sheet where
  filename : String
  base : String
  patterns : List Pattern  -- last line first
  deriving Inhabited

def parseSheet (base filename data : String) (foldCase : Bool) : Sheet × List String := Id.run do
  let mut lineNo := 0
  let mut pats := []
  let mut errors := []
  for line in data.splitOn "\n" do
    lineNo := lineNo+1
    let line := if line.endsWith "\r" then (line.dropEnd 1).toString else line
    match parsePattern line false foldCase with
    | .ok (some p) => pats := p :: pats
    | .ok none => pure ()
    | .error e => errors := ("rg: " ++ filename ++ ": line " ++ toString lineNo ++ ": " ++ e ++ "\n") :: errors
  return (⟨filename, base, pats⟩, errors.reverse)

def decidePatterns (ps : List Pattern) (rel name : String) (dir : Bool) : Option Bool :=
  (ps.find? (fun p => p.accepts rel name dir)).map Pattern.allow

inductive Source where
  | rgDot | plainDot | git | exclude | globalGit | explicitFile
  deriving Inhabited

structure Book where
  rgDot : List Sheet := []
  plainDot : List Sheet := []
  git : List Sheet := []
  exclude : List Sheet := []
  globalGit : List Sheet := []
  explicitFile : List Sheet := []
  inRepo : Bool := false
  deriving Inhabited

def Book.put (bk : Book) (kind : Source) (s : Sheet) : Book :=
  if s.patterns.isEmpty then bk else
  match kind with
  | .rgDot => { bk with rgDot := s :: bk.rgDot }
  | .plainDot => { bk with plainDot := s :: bk.plainDot }
  | .git => { bk with git := s :: bk.git }
  | .exclude => { bk with exclude := s :: bk.exclude }
  | .globalGit => { bk with globalGit := s :: bk.globalGit }
  | .explicitFile => { bk with explicitFile := s :: bk.explicitFile }

def Book.enterRepo (bk : Book) : Book :=
  { bk with inRepo := true, git := [], exclude := [] }

private def checkSheets (sheets : List Sheet) (abs name : String) (dir : Bool) : Option Bool :=
  sheets.findSome? (fun s => decidePatterns s.patterns (relative s.base abs) name dir)

def Book.decision (bk : Book) (abs name : String) (dir useGit : Bool) : Option Bool :=
  let choices := [bk.rgDot, bk.plainDot] ++ (if useGit then [bk.git, bk.exclude, bk.globalGit] else []) ++ [bk.explicitFile]
  choices.findSome? (fun sheets => checkSheets sheets abs name dir)

structure TypeTest where
  name : String
  originals : List String
  globs : List Glob
  allow : Bool
  deriving Inhabited

structure Plan where
  over : List Pattern := []
  needOver : Bool := false
  types : List TypeTest := []
  needType : Bool := false
  deriving Inhabited

private def typeTest (tbl : Table) (name : String) (allow : Bool) : Except String TypeTest := do
  let raw ← if name == "all" then pure ((tbl.flatMap Prod.snd).eraseDups) else
    (findGlobs? tbl name).elim (throw (unknownType name)) pure
  let gs ← raw.mapM (fun p =>
    match compile p with
    | .ok g => pure g
    | .error e => throw ("rg: " ++ globError p e ++ "\n"))
  return ⟨name, raw, gs, allow⟩

def build (o : Opts) (tbl : Table) : Except String Plan := do
  let mut plan : Plan := {}
  for (key,v) in o.opts.reverse do
    if key == "glob" || key == "iglob" then
      match parsePattern v true (key == "iglob" || o.on "glob-case-insensitive") with
      | .ok (some p) => plan := { plan with over := p :: plan.over, needOver := p.allow || plan.needOver }
      | .ok none => pure ()
      | .error e => throw ("rg: " ++ e ++ "\n")
    else if key == "type" || key == "type-not" then
      let tt ← typeTest tbl v (key == "type")
      plan := { plan with types := tt :: plan.types, needType := plan.needType || tt.allow }
  return plan

def prepare (o : Opts) : Except String Plan := do
  let tbl ← table o
  build o tbl

inductive Reason where
  | over (p : Pattern)
  | typed (t : TypeTest)
  | rule (sheet : Sheet) (p : Pattern)
  | missingGlob | missingType | hidden

def Reason.allowed : Reason → Bool
  | .over p | .rule _ p => p.allow
  | .typed t => t.allow
  | _ => false

def Reason.log (path : String) (r : Reason) : String :=
  let why := match r with
    | .over p => "Override(Glob(Matched(" ++ Rg.Log.ruleBody none p.original p.actual (!p.allow) p.dirsOnly ++ ")))"
    | .typed t => Rg.Log.typeBody t.name t.originals
    | .rule s p => "Gitignore(" ++ Rg.Log.ruleBody (some s.filename) p.original p.actual p.allow p.dirsOnly ++ ")"
    | .missingGlob => "Override(Glob(UnmatchedIgnore))"
    | .missingType => "Types(Glob(UnmatchedIgnore))"
    | .hidden => "Hidden"
  Rg.Log.ruleEvent path why r.allowed

def reason (p : Plan) (bk : Book) (cwd abs name : String) (dir hidden requireGit : Bool) : Option Reason := Id.run do
  let rel := relative cwd abs
  if let some g := p.over.find? (fun x => x.accepts rel name dir) then return some (.over g)
  if !dir && p.needOver then return some .missingGlob
  let sets := [bk.rgDot, bk.plainDot] ++ (if bk.inRepo || !requireGit then [bk.git,bk.exclude,bk.globalGit] else []) ++ [bk.explicitFile]
  let rule := sets.findSome? (fun sheets => sheets.findSome? (fun s =>
    (s.patterns.find? fun x => x.accepts (relative s.base abs) name dir).map (Reason.rule s)))
  if rule.any (fun r => !r.allowed) then return rule
  if !dir then
    if let some t := p.types.find? (fun t => t.globs.any (fun g => g.test name)) then return some (.typed t)
    if p.needType then return some .missingType
  if rule.isSome then return rule
  return if !hidden && name.startsWith "." then some .hidden else none

def keep (p : Plan) (bk : Book) (cwd abs name : String) (dir hidden requireGit : Bool) : Bool :=
  ((reason p bk cwd abs name dir hidden requireGit).map Reason.allowed).getD true

def ignoreOn (o : Opts) (key : String) : Bool :=
  let disabling := "no-" ++ key
  match o.pick [key,disabling,"ignore","no-ignore"] with
  | some (k,_) => k == key || k == "ignore"
  | none => true

def sizeValue? (s : String) : Option Nat := do
  let cs := s.toList
  let last ← cs.getLast?
  let pow := if last == 'K' then 1 else if last == 'M' then 2 else if last == 'G' then 3 else 0
  let digits := if pow == 0 then s else (s.dropEnd 1).toString
  let n ← digits.toNat?
  return n * 1024^pow

end Rg.WalkFilters

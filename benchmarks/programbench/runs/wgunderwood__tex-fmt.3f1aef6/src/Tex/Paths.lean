import Tex.Types
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.BufferState
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
namespace Tex.Paths

open Tex.Types LojitaCtx.Posix LojitaCtx.Io

-- Display paths are not comparison keys: keep the first spelling in a run
-- of equivalent paths. Initial "./" is significant in Rust's Components.
private def key (path : String) : List String :=
  let rest := (path.splitOn "/").filter fun s => s != "" && s != "."
  if path.startsWith "/" then "/" :: rest
  else if path == "." || path.startsWith "./" then "." :: rest
  else rest

-- Peel just the ignored suffix components. Rejoining the untouched prefix
-- retains separators and interior dots even when adding an extension.
private def nameAndParents (path : String) : Option (String × List String) :=
  match (path.splitOn "/").reverse.dropWhile (fun s => s == "." || s.isEmpty) with
  | [] | ".." :: _ => none
  | name :: ps => some (name, ps)

private def extension (name : String) : Option String :=
  match (name.splitOn ".").reverse with
  | ext :: stem :: more => if stem.isEmpty && more.isEmpty then none else some ext
  | _ => none

def valid (file : String) : Bool :=
  match (nameAndParents file).bind (fun p => extension p.1) with
  | some ext => ["tex", "bib", "cls", "sty"].contains ext
  | none => false

private def addExtension (path : String) : String :=
  match nameAndParents path with
  | some (name, ps) =>
    if (extension name).isNone then String.intercalate "/" ((name :: ps).reverse) ++ ".tex"
    else path
  | none => path

private def joinPath (dir name : String) :=
  if dir.isEmpty || dir.endsWith "/" then dir ++ name else dir ++ "/" ++ name

-- Globs are compiled once per ignore line. In the component matcher, a
-- many-token is "**"; in the character matcher, it is "*". A DP row records
-- which input prefixes the pattern consumed, without recursive backtracking.
private inductive Glob (α : Type) where
  | many
  | one (accept : α → Bool)

private def prefixOr (on : Bool) : List Bool → List Bool
  | [] => []
  | v :: vs =>
    let next := on || v
    next :: prefixOr next vs

private def matchGlob {α : Type} (pat : List (Glob α)) (xs : List α) : Bool :=
  let init := true :: xs.map (fun _ => false)
  let row := pat.foldl (fun row token => match token with
    | .many => prefixOr false row
    | .one pred => false :: List.zipWith (fun ok x => ok && pred x) row xs) init
  row.getLast?.getD false

private structure Letter where
  val : Char
  escaped : Bool := false
  deriving BEq

private def lit (c : Char) : Letter := ⟨c, false⟩

private def unescape : List Char → List Letter
  | '\\' :: c :: cs => ⟨c, true⟩ :: unescape cs
  | c :: cs => lit c :: unescape cs
  | [] => []

private def ranges : List Letter → List (Char × Char)
  | a :: ⟨'-', false⟩ :: b :: cs => (a.val, b.val) :: ranges cs
  | a :: cs => (a.val, a.val) :: ranges cs
  | [] => []

-- Read one bracket expression after '['. A leading ']' is a member;
-- backslash-quoted ']', '!' and '-' are ordinary characters.
private def bracket (cs : List Letter) : Option ((Char → Bool) × List Letter) := do
  let neg := cs.head? == some (lit '!') || cs.head? == some (lit '^')
  let body := if neg then cs.drop 1 else cs
  let firstClose := body.head? == some (lit ']')
  let tail := if firstClose then body.drop 1 else body
  let members := tail.takeWhile (· != lit ']')
  let _close :: after := tail.dropWhile (· != lit ']') | none
  let rs := ranges (if firstClose then lit ']' :: members else members)
  return (fun c => (rs.any fun r => r.1 ≤ c && c ≤ r.2) != neg, after)

-- Each recursive call consumes at least one letter; a bracket may consume
-- several. The bound is the actual token count, not a pattern length limit.
private def charTokens : Nat → List Letter → List (Glob Char)
  | 0, _ | _, [] => []
  | n+1, c :: cs =>
    if c == lit '*' then .many :: charTokens n cs
    else if c == lit '?' then .one (fun _ => true) :: charTokens n cs
    else if c == lit '[' then
      match bracket cs with
      | some (p, rest) => .one p :: charTokens n rest
      | none => .one (· == '[') :: charTokens n cs
    else .one (· == c.val) :: charTokens n cs

private def componentTokens (parts : List (List Letter)) : List (Glob String) :=
  parts.flatMap fun cs =>
    if cs == [lit '*', lit '*'] then [.many]
    else
      let pat := charTokens cs.length cs
      [.one (fun name => matchGlob pat name.toList)]

private structure Rule where
  baseDepth : Nat
  deny : Bool
  dirOnly : Bool
  pattern : List (Glob String)

private def parseRule (baseDepth : Nat) (s : String) : Option Rule := do
  let cs := s.toList.reverse
  let cs := if cs.head? == some '\r' then cs.drop 1 else cs
  let letters := ((unescape cs.reverse).reverse.dropWhile (· == lit ' ')).reverse
  if letters.isEmpty || letters.head? == some (lit '#') then none else
    let negate := letters.head? == some (lit '!')
    let body := if negate then letters.drop 1 else letters
    let slash := lit '/'
    let dirOnly := body.getLast? == some slash
    let body := if dirOnly then body.dropLast else body
    let rooted := body.head? == some slash
    let body := if rooted then body.drop 1 else body
    if body.isEmpty then none else
      let parts := body.splitOn slash
      let basename := !rooted && parts.length == 1
      let ts := componentTokens parts
      -- A trailing "/**" matches descendants, not the directory itself.
      let ts := if parts.length > 1 && parts.getLast? == some [lit '*', lit '*']
        then ts.dropLast ++ [.one (fun _ => true), .many] else ts
      return {baseDepth, deny := !negate, dirOnly, pattern := if basename then .many :: ts else ts}

private def addRules (previous : List Rule) (baseDepth : Nat) (s : String) : List Rule :=
  (s.splitOn "\n").foldl (fun acc line =>
    match parseRule baseDepth line with
    | none => acc
    | some r => r :: acc) previous

private def decision (rules : List Rule) (parts : List String) (isDir : Bool) : Option Bool :=
  rules.findSome? fun rule =>
    if (!rule.dirOnly || isDir) && matchGlob rule.pattern (parts.drop rule.baseDepth)
    then some rule.deny else none

-- Higher-precedence files and later lines are searched first. Multiple
-- nested rule files can thus override a rule without un-pruning its parent.
private structure Rules where
  dotIgnore : List Rule := []
  gitIgnore : List Rule := []
  inRepo : Bool := false

private def excluded (r : Rules) (parts : List String) (isDir : Bool) : Bool :=
  ((decision r.dotIgnore parts isDir).orElse (fun _ => decision r.gitIgnore parts isDir)).getD false


private def ioCap : .fdIoCap ∈ CoreCaps := .head _
private def fsCap : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
private def bytes (s : String) : Bytes := s.toUTF8.data.toList

private def fileStat (path : String) (follow : Bool) : FreeSys CoreCaps (Option StatObs) := do
  match ← FreeSys.call (PolyOp.getAttr (.stat (.atPath none (bytes path) follow))).toSys fsCap with
  | .ok st => return some st
  | _ => return none

private def currentDir : FreeSys CoreCaps (Option String) := do
  match ← FreeSys.call (PolyOp.getAttr .cwd).toSys fsCap with
  | .ok bs => return String.fromUTF8? bs.toByteArray
  | _ => return none

-- Never block on a FIFO or follow an ignore-file symlink. Test the kind of
-- the opened descriptor, not just a filename looked up before opening.
private def readRegular (fd : Fd) : PosixMachine CoreCaps (Option ReadProgress) (Ret Bytes) :=
  let reader := (readAll ioCap {fd}).map Prod.fst
  ⟨none, fun
    | none => do
      match ← FreeSys.call (PolyOp.getAttr (.stat (.fd fd))).toSys ioCap with
      | .ok st =>
        if st.kind = .regular then return .inl (some reader.init)
        else return .inr (.ok [])
      | .err e => return .inr (.err e)
      | .wouldBlock w => return .inr (.wouldBlock w)
    | some s => do
      match ← reader.step s with
      | .inl next => return .inl (some next)
      | .inr r => return .inr r⟩

private def ruleFile (path : String) :=
  FsLib.withFd ioCap (FreeSys.call
    (PolyOp.acquire (.openFile none (bytes path)
      {nofollow := true, nonblock := true, cloexec := true} 0)).toSys fsCap) readRegular

-- Use separate display and matching representations. Rule depths refer to
-- absolute component vectors, so "/x" is relative to its own ignore file.
private structure Place where
  path : String
  parts : List String

private def Place.child (p : Place) (name : String) : Place :=
  ⟨joinPath p.path name, p.parts ++ [name]⟩

private def absoluteParts (absolute : String) : List String :=
  ((absolute.splitOn "/").foldl (fun ps p =>
    if p.isEmpty || p == "." then ps
    else if p == ".." then ps.drop 1
    else p :: ps) []).reverse

-- A root walk first loads ignore files of its parents, from outermost to
-- innermost. Those directories supply rules only; their entries aren't walked.
private def locations (cwd : Option String) (path : String) : List Place :=
  let full := if path.startsWith "/" then some path else cwd.map (joinPath · path)
  match full with
  | none => [⟨path, []⟩]
  | some absPath =>
    let (last, rev) := (absoluteParts absPath).foldl (fun (p, acc) name =>
      (p.child name, p :: acc)) ((⟨"/", []⟩ : Place), ([] : List Place))
    rev.reverse ++ [{last with path}]

private abbrev FileId := Nat × Nat

private structure Folder where
  here : Place
  more : List Place := []
  rules : Rules := {}
  ancestors : List FileId := []

private inductive Source where
  | gitExclude
  | gitIgnore
  | dotIgnore

private def Source.fileName : Source → String
  | .gitExclude => ".git/info/exclude"
  | .gitIgnore => ".gitignore"
  | .dotIgnore => ".ignore"

private def loadRules (dir : Folder) (src : Source) (bs : Bytes) : Folder :=
  match String.fromUTF8? bs.toByteArray with
  | none => dir
  | some s =>
    let add := fun rules => addRules rules dir.here.parts.length s
    let rs := dir.rules
    {dir with rules := match src with
      | .dotIgnore => {rs with dotIgnore := add rs.dotIgnore}
      | _ => {rs with gitIgnore := add rs.gitIgnore}}

private inductive Job where
  | input (name : String)
  | prepare (dir : Folder)
  | entry (dir : Folder) (name : String)

private structure Cursor where
  jobs : List Job := []
  dirJobsRev : List Job := []
  outputRev : List String := []
  lastKey : Option (List String) := none
  directoryFlag : Bool := false

private def Cursor.push (c : Cursor) (job : Job) : Cursor :=
  {c with jobs := job :: c.jobs}

private def Cursor.emit (c : Cursor) (name : String) : Cursor :=
  let k := key name
  if c.lastKey == some k then c
  else {c with outputRev := name :: c.outputRev, lastKey := some k}

-- Descriptor owners are disjoint phases: the active rule file or the active
-- directory stream is closed by withFd before control goes back to jobs.
private inductive State where
  | run (cursor : Cursor)
  | rules (dir : Folder) (sources : List Source) (reader : Option (Fd × Option ReadProgress)) (cursor : Cursor)
  | listing (dir : Folder) (reader : Option (Fd × List DirEntry)) (cursor : Cursor)

private def startWalk (path : String) (st : StatObs) (cursor : Cursor) : FreeSys CoreCaps State := do
  let cwd ← if path.startsWith "/" then pure none else currentDir
  match locations cwd path with
  | [] => return .run cursor
  | p :: ps =>
    let job := Job.prepare {here := p, more := ps, ancestors := [(st.dev, st.ino)]}
    return .run {cursor with dirJobsRev := job :: cursor.dirJobsRev}

private def inputStep (o : Opts) (path : String) (cursor : Cursor) : FreeSys CoreCaps State := do
  let obs ← fileStat path true
  if let some st := obs then
    if st.kind = .directory then
      if !o.recursive then return .run {(cursor.emit path) with directoryFlag := true}
      -- Directory tracing fails during argument resolution, before formatting.
      -- Do not scan the tree once that outcome is known.
      if o.verbosity == "trace" then return .run {cursor with directoryFlag := true, jobs := [], dirJobsRev := []}
      return ← startWalk path st cursor
  let name := addExtension path
  if !o.recursive then return .run (cursor.emit name)
  let obs ← if name == path then pure obs else fileStat name true
  match obs with
  | some st => if st.kind = .regular then return .run (cursor.emit name) else return .run cursor
  | none => return .run cursor

private def prepareStep (dir : Folder) (cursor : Cursor) : FreeSys CoreCaps State := do
  let marker ← fileStat (joinPath dir.here.path ".git") true
  let repo := marker.any fun st => st.kind = .directory || st.kind = .regular
  let inside := repo || dir.rules.inRepo
  let rs := {dir.rules with inRepo := inside, gitIgnore := if repo then [] else dir.rules.gitIgnore}
  let sources := (if repo then [Source.gitExclude] else []) ++
    (if inside then [.gitIgnore] else []) ++ [.dotIgnore]
  return .rules {dir with rules := rs} sources none cursor

private def entryStep (parent : Folder) (name : String) (cursor : Cursor) : FreeSys CoreCaps State := do
  let p := parent.here.child name
  -- lstat here avoids using cached d_type as a license to traverse a link.
  let some st ← fileStat p.path false | return .run cursor
  let isDir := st.kind = .directory
  if excluded parent.rules p.parts isDir then return .run cursor
  if isDir then
    let id := (st.dev, st.ino)
    if parent.ancestors.contains id then return .run cursor
    return .run (cursor.push (.prepare {here := p, rules := parent.rules, ancestors := id :: parent.ancestors}))
  if !valid p.path then return .run cursor
  if st.kind = .regular then return .run (cursor.emit p.path)
  if st.kind = .symlink then
    let target ← fileStat p.path true
    if target.any (fun t => t.kind = .regular) then return .run (cursor.emit p.path)
  return .run cursor

private def walkStep (o : Opts) (s : State) : FreeSys CoreCaps (State ⊕ (List String × Bool)) := do
  match s with
  | .run c =>
    match c.jobs with
    | [] =>
      if c.dirJobsRev.isEmpty then return .inr (c.outputRev.reverse, c.directoryFlag)
      else return .inl (.run {c with jobs := c.dirJobsRev.reverse, dirJobsRev := []})
    | job :: rest =>
      let tail := {c with jobs := rest}
      match job with
      | .input path => return .inl (← inputStep o path tail)
      | .prepare dir => return .inl (← prepareStep dir tail)
      | .entry dir name => return .inl (← entryStep dir name tail)
  | .rules dir [] _ cursor =>
    match dir.more with
    | [] => return .inl (.listing dir none cursor)
    | p :: ps => return .inl (.run (cursor.push (.prepare {dir with here := p, more := ps})))
  | .rules dir (src :: srcs) saved cursor =>
    let m := ruleFile (joinPath dir.here.path src.fileName)
    match ← m.step saved with
    | .inl next => return .inl (.rules dir (src :: srcs) next cursor)
    | .inr (.ok bs) => return .inl (.rules (loadRules dir src bs) srcs none cursor)
    | .inr _ => return .inl (.rules dir srcs none cursor)
  | .listing dir saved cursor =>
    match ← (FsLib.readDir ioCap fsCap (bytes dir.here.path)).step saved with
    | .inl next => return .inl (.listing dir next cursor)
    | .inr (.ok es) =>
      let jobs := es.filterMap fun e => do
        let name ← String.fromUTF8? e.name.toByteArray
        if name.startsWith "." then none else some (Job.entry dir name)
      -- getdents order, with a subtree exhausted before the following entry.
      return .inl (.run {cursor with jobs := jobs ++ cursor.jobs})
    | .inr _ => return .inl (.run cursor)

/-- Resolve positional inputs. The flag reports an explicit directory without
    recursion, or the reference CLI's recursive trace-directory error. -/
def resolve (o : Opts) :=
  let inputs := if o.recursive && o.files.isEmpty then ["."] else o.files
  let cursor : Cursor := {jobs := inputs.map Job.input}
  (⟨.run cursor, walkStep o⟩ : PosixMachine CoreCaps State (List String × Bool))

end Tex.Paths

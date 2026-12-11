import Srgn.Types
import Srgn.FilePattern
import Srgn.FileIgnore
import Srgn.FileLanguage
import Srgn.FileReads
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Program
namespace Srgn.Files
open Srgn.Types LojitaCtx.Posix

def checkGlob (cfg : Config) : Except String Unit :=
  (FilePattern.fromConfig cfg).map (fun _ => ())

private structure Options where
  glob : Option FilePattern.Pattern
  dotGlob : Bool
  langs : List String
  scripts : Bool
  sorted : Bool
  hidden : Bool
  ignoreFiles : Bool
  gitFiles : Bool
  follow : Bool

private def options (cfg : Config) (glob : Option FilePattern.Pattern) : Options :=
  let langs := FileLanguage.families cfg
  let ignore := !(["no-ignore", "ignored", "include-ignored"].any cfg.has)
  { glob, langs, scripts := FileLanguage.mayUseShebang langs
    dotGlob := cfg.glob.any (·.startsWith "./")
    sorted := cfg.has "sorted"
    hidden := cfg.has "hidden" || cfg.has "include-hidden"
    ignoreFiles := ignore
    gitFiles := ignore && !(["gitignored", "include-gitignored", "no-gitignore", "no-ignore-vcs"].any cfg.has)
    follow := ["follow", "follow-links", "follow-symlinks"].any cfg.has }

private def joinPath (dir name : String) : String :=
  if dir.isEmpty then name else dir ++ "/" ++ name

structure DirContext where
  path : String := ""
  parents : List FileReads.DirId := []
  rules : FileIgnore.Rules := {}
  inRepo : Bool := false

abbrev RuleFile := FileIgnore.Source × String

-- Files composing the current directory's scope; do not consult external git
-- config, invoke git, or load a symlink as an ignore file.
private def ruleFiles (o : Options) (dir : String) (es : List DirEntry) (repo : Bool) : FreeSys CoreCaps (List RuleFile) := do
  let present := fun (kind : FileKind) (name : String) =>
    let bs := FileReads.bytes name
    es.any (fun e => e.kind == kind && e.name == bs)
  let mut rs : List RuleFile := []
  if o.ignoreFiles && present .regular ".ignore" then
    rs := (.ignoreFile, joinPath dir ".ignore") :: rs
  if repo && o.gitFiles && present .regular ".gitignore" then
    rs := (.gitFile, joinPath dir ".gitignore") :: rs
  if o.gitFiles && present .directory ".git" then
    let .ok st ← FileReads.statAt (joinPath dir ".git/info") false | return rs
    if st.kind == .directory then
      rs := (.repoExclude, joinPath dir ".git/info/exclude") :: rs
  return rs

inductive Work where
  | listDir (dir : DirContext) (reading : FileReads.DirState)
  | loadRules (dir : DirContext) (entries : List DirEntry) (files : List RuleFile)
      (reading : FileReads.FileState)
  | visit (dir : DirContext) (entries : List DirEntry)
  | script (path : String) (reading : FileReads.FileState)

structure WalkState where
  jobs : List Work
  foundRev : List String

abbrev Result := Except String (List String)
private abbrev Round := FreeSys CoreCaps (WalkState ⊕ Result)

private def next (jobs : List Work) (rev : List String) : Round := pure (.inl ⟨jobs, rev⟩)

private def consider (o : Options) (dir : DirContext) (name path : String) (kind : FileKind)
    (rest : List Work) (rev : List String) : Round :=
  if !dir.rules.visible path name (kind == .directory) o.hidden then next rest rev else
    match kind with
    | .directory => next (.listDir {dir with path} none :: rest) rev
    | .regular =>
      match o.glob with
      | some p =>
        let candidate := path
        next rest (if p.matches candidate then path :: rev else rev)
      | none =>
        if o.langs.isEmpty || FileLanguage.named o.langs name then next rest (path :: rev)
        else if o.scripts && !(name.drop 1).contains '.' then next (.script path none :: rest) rev
        else next rest rev
    | _ => next rest rev

private def step (o : Options) : WalkState → Round
  | ⟨[], rev⟩ =>
    let paths := rev.reverse
    pure (.inr (.ok (if o.sorted then paths.mergeSort (fun a b => (a.splitOn "/") ≤ (b.splitOn "/")) else paths)))
  | ⟨.listDir dir reading :: rest, rev⟩ => do
    let dirPath := if dir.path.isEmpty then "." else dir.path
    match ← (FileReads.readDir dirPath o.follow dir.parents).step reading with
    | .inl s => next (.listDir dir s :: rest) rev
    | .inr (.ok (some (id, es))) =>
      let repo := dir.inRepo || es.any (fun e => e.name == FileReads.bytes ".git")
      let files ← ruleFiles o dir.path es repo
      let dir := {dir with parents := id :: dir.parents, inRepo := repo}
      next (.loadRules dir es files none :: rest) rev
    | .inr (.err e) =>
      if dir.path.isEmpty then return .inr (.error ("error: cannot read current directory: " ++ reprStr e ++ "\n"))
      next rest rev
    | .inr (.wouldBlock _) =>
      if dir.path.isEmpty then return .inr (.error "error: cannot read current directory: would block\n")
      next rest rev
    | .inr (.ok none) => next rest rev
  | ⟨.loadRules dir es [] _ :: rest, rev⟩ => next (.visit dir es :: rest) rev
  | ⟨.loadRules dir es ((kind,path) :: files) reading :: rest, rev⟩ => do
    match ← (FileReads.readBytes .ignoreRules path false).step reading with
    | .inl s => next (.loadRules dir es ((kind,path) :: files) s :: rest) rev
    | .inr r =>
      let ruleSet := match r with
        | .ok bs =>
          match FileReads.toText bs with
          | some s => dir.rules.extend dir.path kind s
          | none => dir.rules
        | _ => dir.rules
      next (.loadRules {dir with rules := ruleSet} es files none :: rest) rev
  | ⟨.visit _ [] :: rest, rev⟩ => next rest rev
  | ⟨.visit dir (e :: es) :: rest, rev⟩ => do
    let todo := if es.isEmpty then rest else .visit dir es :: rest
    let some name := FileReads.toText e.name | next todo rev
    if name.isEmpty || name == "." || name == ".." || name.contains '/' || e.name.contains 0 then
      next todo rev
    else
      let path := joinPath dir.path name
      if e.kind == .symlink then
        match ← FileReads.statAt path true with
        | .ok st => if st.kind == .regular || o.follow then consider o dir name path st.kind todo rev else next todo rev
        | _ => next todo rev
      else consider o dir name path e.kind todo rev
  | ⟨.script path reading :: rest, rev⟩ => do
    match ← (FileReads.readBytes .firstLine path true).step reading with
    | .inl s => next (.script path s :: rest) rev
    | .inr (.ok line) =>
      let keep := (FileReads.toText line).any (FileLanguage.shebang o.langs)
      next rest (if keep then path :: rev else rev)
    | .inr _ => next rest rev

/-- Read-only discovery from cwd. An explicit glob replaces language-based
    selection; visibility and ignored directory pruning apply to both modes.
    No matches is a successful empty result. -/
def discover (cfg : Config) : PosixMachine CoreCaps WalkState Result :=
  match FilePattern.fromConfig cfg with
  | .error e => ⟨⟨[], []⟩, fun _ => pure (.inr (.error e))⟩
  | .ok pat => ⟨⟨[.listDir {} none], []⟩, step (options cfg pat)⟩

end Srgn.Files

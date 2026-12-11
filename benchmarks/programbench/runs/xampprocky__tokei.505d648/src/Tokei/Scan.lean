import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import Tokei.Diagnostics
import Tokei.Issues
import Tokei.Types
import Tokei.Platform
namespace Tokei.Scan
open LojitaCtx.Posix LojitaCtx.Io Tokei.Types Tokei.Platform

structure Methods (R : Type) where
  compile : String → List String → List R
  excludes : String → List String → List R
  ignored : List R → String → Bool → Bool
  detect : String → String → Option String
  count : String → String → Bool → Stats
  mark : String → R → R
  explain? : List R → String → String → Bool → Bool → Option String
  describeSet : List String → Bool → List String
  trace : Bool → String → String → List String := fun _ _ _ => []

def cleanAbs (cwd p : String) : String :=
  let s := if p.startsWith "/" then p else joinPath cwd p
  let rev := (s.splitOn "/").foldl (fun (rev : List String) c =>
    if c.isEmpty || c == "." then rev
    else if c == ".." then rev.drop 1
    else c :: rev) []
  "/" ++ String.intercalate "/" rev.reverse

def ancestors (p : String) : List String :=
  let parts := ((p.splitOn "/").filter (!·.isEmpty)).dropLast
  let dirs := parts.foldl (fun (acc : List String) part =>
    joinPath (acc.headD "/") part :: acc) ["/"]
  if p == "/" then [] else dirs.reverse

structure Policy (R : Type) where
  repo : Bool := false
  globalVcs : List R := []
  localVcs : List R := []
  dots : List R := []
  tokei : List R := []
  deriving Inhabited

def debug (o : Options) := o.verbose == 2 || o.verbose == 3

def sourceRules (m : Methods R) (o : Options) (dir origin data : String) : Call (List R) := do
  let lines := data.splitOn "\n"
  let rules := (m.compile dir lines).map (m.mark origin)
  if debug o then
    for msg in m.describeSet lines false do Tokei.Diagnostics.emit msg o.logColor
  return rules

def readRules (m : Methods R) (o : Options) (base display name : String) : Call (List R) := do
  match ← metadata (joinPath base name) with
  | some txt => sourceRules m o base (joinPath display name) txt
  | none => return []

def extend (m : Methods R) (o : Options) (prior : Policy R) (dir display : String)
    (parentsOnly : Bool := false) : Call (Policy R) := do
  if o.noIgnore then return prior
  let canRead := !(parentsOnly && o.noIgnoreParent)
  let dot ← if !o.noIgnoreDot && canRead then readRules m o dir display ".ignore" else pure []
  let tok ← if !o.noIgnoreDot && canRead then readRules m o dir display ".tokeignore" else pure []
  let mut vcs := prior.localVcs
  let mut repo := prior.repo
  if !o.noIgnoreVcs then
    if ← pathExists (joinPath dir ".git") then
      repo := true
      vcs ← if canRead then readRules m o dir display ".git/info/exclude" else pure []
    if repo && canRead then
      vcs := vcs ++ (← readRules m o dir display ".gitignore")
  return { prior with repo := repo, localVcs := vcs, dots := prior.dots ++ dot, tokei := prior.tokei ++ tok }

structure Item (R : Type) where
  path : String
  abs : String
  isDir : Bool
  root : Bool
  policy : Policy R

structure Work (R : Type) where
  tasks : List (Item R)
  reports : List Report := []

inductive State (R : Type) where
  | sendHeader (work : Work R) (buf : WriteProgress)
  | beginWalk (work : Work R)
  | idle (work : Work R)
  | sending (work : Work R) (buf : WriteProgress)
  | directory (frame : Item R) (work : Work R) (rd : Option (Fd × List DirEntry))
  | file (frame : Item R) (work : Work R) (rd : Option (Fd × ByteArray))

private def globalExcludePath (cfg : String) : Option String := Id.run do
  let mut core := false
  let mut result := none
  for row in cfg.splitOn "\n" do
    let line := row.trimAscii.toString
    if line.startsWith "[" then core := line.toLower == "[core]"
    else if core then
      match line.splitOn "=" with
      | key :: val :: more =>
        if key.trimAscii.toString.toLower == "excludesfile" then
          let s := (String.intercalate "=" (val :: more)).trimAscii.toString
          let s := if s.startsWith "\"" && s.endsWith "\"" then ((s.drop 1).dropEnd 1).toString else s
          result := some s
      | _ => pure ()
  return result

def globalRules (m : Methods R) (ctx : Startup) (o : Options) : Call (List R) := do
  if o.noIgnore || o.noIgnoreVcs then return []
  let home := (envGet ctx.env "HOME").getD ""
  let xdg := (envGet ctx.env "XDG_CONFIG_HOME").getD (joinPath home ".config")
  let sys := (← metadata (joinPath xdg "git/config")).bind globalExcludePath
  let user := (← metadata (joinPath home ".gitconfig")).bind globalExcludePath
  let s := (user.orElse fun _ => sys).getD (joinPath xdg "git/ignore")
  let path := if s.startsWith "~/" then joinPath home (s.drop 2).toString else s
  let some rules ← metadata path | return []
  sourceRules m o ctx.cwd path rules

def prepare (m : Methods R) (o : Options) (cwd : String) (globals : List R) :
    List String → Call (Except Reply (List (Item R)))
  | [] => return .ok []
  | path :: rest => do
    let .ok st ← stat path | return .error { err := "Error: '" ++ path ++ "' not found.\n", status := 1 }
    let result ← prepare m o cwd globals rest
    if let .error err := result then return .error err
    let items := result.toOption.getD []
    if st.kind != .directory && st.kind != .regular then return .ok items
    let abs := cleanAbs cwd path
    let isDir := st.kind == .directory
    let mut policy : Policy R := { globalVcs := globals }
    if isDir && !o.noIgnore then
      for dir in ancestors abs do
        policy ← extend m o policy dir dir true
    return .ok (⟨path, abs, isDir, true, policy⟩ :: items)

def children (i : Item R) (ds : List DirEntry) : List (Item R) :=
  ds.filterMap fun e =>
    if e.kind != .regular && e.kind != .directory then none else
    let name := decodeUtf8 e.name.toByteArray
    some ⟨joinPath i.path name, joinPath i.abs name, e.kind == .directory, false, i.policy⟩

def fileExt (p : String) : Option String :=
  let base := ((p.splitOn "/").getLast?).getD p
  let parts := base.splitOn "."
  match parts with
  | [] | [_] | ["", _] => none
  | _ => parts.getLast?.map String.toLower

def recvFile (m : Methods R) (o : Options) (i : Item R) (w : Work R) (result : Ret ByteArray)
    (emit : Option (Report → String)) :
    Call (State R) := do
  let src := match result with | .ok ba => decode ba | _ => ""
  let lang? := (m.detect i.path "").orElse fun _ =>
    match result with | .ok ba => m.detect i.path (decodeUtf8 ba) | _ => none
  let some lang := lang? | do
    if o.verbose > 0 && o.verbose ≤ 3 then
      if let some ext := fileExt i.path then
        Tokei.Diagnostics.emit ("WARN  tokei::language::language_type] Unknown extension: " ++ ext) o.logColor
        return .idle w
      if (fileExt i.path).isNone then
        let line := (src.splitOn "\n").headD ""
        let parts := (line.toList.map (fun c => if c.isWhitespace then ' ' else c) |> String.ofList).splitOn " "
        match parts.filter (!·.isEmpty) with
        | "#!/usr/bin/env" :: env :: _ =>
          Tokei.Diagnostics.emit ("WARN  tokei::language::language_type] Unknown environment: " ++ reprStr env) o.logColor
          return .idle w
        | _ => pure ()
    return .idle w
  if o.typeFilter && !o.types.contains lang then return .idle w
  match result with
  | .ok _ =>
    let r := { lang := lang, name := i.path, stats := m.count lang src o.docStrings : Report }
    if o.verbose == 3 then
      for line in m.trace o.docStrings lang src do
        Tokei.Diagnostics.emit line o.logColor
    match emit with
    | none => return .idle { w with reports := r :: w.reports }
    | some line => return .sending w (.ready {fd := 1, remaining := bytes (line r)})
  | other =>
    let reason := match other with | .err e => e | _ => Errno.EAGAIN
    Tokei.Diagnostics.emit ("ERROR tokei::utils::fs] Error reading " ++ i.path ++ ":\n    " ++ Tokei.Issues.osError reason) o.logColor
    return .idle { w with reports := ⟨lang,"",{},true⟩ :: w.reports }

abbrev Collected := List Report

def walk (m : Methods R) (o : Options) (items : List (Item R))
    (emit : Option (Report → String) := none) (header : String := "") : PosixMachine CoreCaps (State R) Collected :=
  let baseline := if o.hidden then [] else m.compile "/" [".*"]
  let cli := m.excludes "." o.excludes
  let w0 : Work R := { tasks := items }
  let init := if header.isEmpty then State.beginWalk w0
    else .sendHeader w0 (.ready {fd := 1, remaining := bytes header})
  ⟨init, fun
    | .sendHeader w buf => do
      match ← (writeText 1 "").step buf with
      | .inl buf' => return .inl (.sendHeader w buf')
      | .inr _ => return .inl (.beginWalk w)
    | .beginWalk w => do
      if debug o || o.excludes.any (fun pat => (m.excludes "." [pat]).isEmpty) then
        for msg in m.describeSet o.excludes true do
          if debug o || msg.startsWith "ERROR" then Tokei.Diagnostics.emit msg o.logColor
      return .inl (.idle w)
    | .sending w buf => do
      match ← (writeText 1 "").step buf with
      | .inl buf' => return .inl (.sending w buf')
      | .inr _ => return .inl (.idle w)
    | .idle w => do
      match w.tasks with
      | [] => return .inr w.reports.reverse
      | f :: tail =>
        let w' := { w with tasks := tail }
        let rules := baseline ++ (if f.policy.repo then f.policy.globalVcs else []) ++ f.policy.localVcs ++ f.policy.dots ++ f.policy.tokei
        if !f.root && debug o then
          let msg? := (m.explain? cli f.path f.path f.isDir true).orElse fun _ =>
            m.explain? rules f.abs f.path f.isDir false
          if let some msg := msg? then Tokei.Diagnostics.emit msg o.logColor
        if !f.root && (m.ignored cli f.path f.isDir || m.ignored rules f.abs f.isDir) then
          return .inl (.idle w')
        if f.isDir then
          let pol ← extend m o f.policy f.abs f.path
          return .inl (.directory { f with policy := pol } w' none)
        match m.detect f.path "" with
        | some l =>
          if o.typeFilter && !o.types.contains l then return .inl (.idle w')
        | none =>
          if let some ext := fileExt f.path then
            if o.verbose > 0 && o.verbose ≤ 3 then
              Tokei.Diagnostics.emit ("WARN  tokei::language::language_type] Unknown extension: " ++ ext) o.logColor
            return .inl (.idle w')
        return .inl (.file f w' none)
    | .directory f w rd => do
      match ← (FsLib.readDir hIo hFs (bytes f.path)).step rd with
      | .inl next => return .inl (.directory f w next)
      | .inr (.ok ds) => return .inl (.idle { w with tasks := children f ds ++ w.tasks })
      | .inr (.err e) =>
        Tokei.Diagnostics.emit ("ERROR tokei::utils::fs] " ++ Tokei.Issues.osError e ++ " reading " ++ f.path) o.logColor
        return .inl (.idle w)
      | .inr _ => return .inl (.idle w)
    | .file f w rd => do
      match ← (readFile f.path).step rd with
      | .inl next => return .inl (.file f w next)
      | .inr result => return .inl (← recvFile m o f w result emit)⟩

end Tokei.Scan

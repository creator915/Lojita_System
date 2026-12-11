import Caps.Types
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
namespace Caps.Valid

open Caps.Types LojitaCtx.Posix

-- Keep the INI section and the literal property name distinct. In particular,
-- [theme] menu.border and [theme.menu] border are two different addresses.
structure Field where
  sec : String
  key : String
  val : String
  deriving BEq, Inhabited, Repr

abbrev Fields := List Field
abbrev Issue := Option String

private def ws (c : Char) : Bool :=
  c == ' ' || (9 ≤ c.toNat && c.toNat ≤ 13)

private def trim (s : String) : String :=
  String.ofList (((s.toList.dropWhile ws).reverse.dropWhile ws).reverse)

private def scanLine (st : String × Fields) (line : String) : String × Fields :=
  let ln := trim line
  if ln.startsWith "[" then
    let sec := String.ofList ((ln.toList.drop 1).takeWhile (· != ']'))
    (trim sec, st.2)
  else if ln.isEmpty || ln.startsWith "#" || ln.startsWith ";" then st
  else
    let cs := ln.toList
    match cs.dropWhile (· != '=') with
    | [] => st
    | _ :: rest =>
      let k := trim (String.ofList (cs.takeWhile (· != '=')))
      (st.1, ⟨st.1, k, trim (String.ofList rest)⟩ :: st.2)

/-- Recover source order and literal section names from an already syntax-checked INI. -/
def fieldsFromText (raw : String) : Fields :=
  ((raw.splitOn "\n").foldl scanLine ("", [])).2.reverse

/-- The conventional flat view assumes the final dot separates section and key.
    Pass raw text when the distinction is observable. -/
def fieldsFromPairs (pairs : Pairs) : Fields := pairs.map fun (k,v) =>
  match (k.splitOn ".").reverse with
  | x :: xs => ⟨String.intercalate "." xs.reverse, x, trim v⟩
  | [] => ⟨"", k, trim v⟩

private def field (fs : Fields) (s k : String) : Option String :=
  (fs.find? (fun f => f.sec == s && f.key == k)).map Field.val

private def fields (o : Options) (raw : Option String) : Fields :=
  match raw with
  | some src => fieldsFromText src
  | none => fieldsFromPairs o.ini

private def firstIssue {α : Type} (f : α → Issue) : List α → Issue
  | [] => none
  | x :: xs => match f x with
    | some msg => some msg
    | none => firstIssue f xs

private def digit (c : Char) : Bool := '0' ≤ c && c ≤ '9'

private def signDigits (cs : List Char) : Bool × List Char :=
  match cs with
  | '-' :: rest => (true, rest)
  | '+' :: rest => (false, rest)
  | _ => (false, cs)

private def magnitude (ds : List Char) : Nat :=
  ds.foldl (fun n c => min 2147483649 (n * 10 + (c.toNat - 48))) 0

private def withSign (neg : Bool) (n : Nat) : Int :=
  if neg then -(Int.ofNat n) else Int.ofNat n

-- scanf decimal field of width two, including any sign but excluding skipped whitespace.
private def dateNumber (xs : List Char) : Option (Int × List Char) := do
  let cs := xs.dropWhile ws
  let (neg,rest) := signDigits cs
  let signed := cs.head? == some '-' || cs.head? == some '+'
  let ds := (rest.take (if signed then 1 else 2)).takeWhile digit
  if ds.isEmpty then none else some (withSign neg (magnitude ds), rest.drop ds.length)

/-- The reference scans two integers, not a civil-date grammar. No day/month
    range check is applied and text after the second integer is not consumed. -/
def eventDate? (s : String) : Option (Int × Int) := do
  let (d, '.' :: rest) ← dateNumber s.toList | none
  let (m,_) ← dateNumber rest
  return (d,m)

private def eventNode (f : Field) : String := if f.sec == "" then f.key else f.sec

private def eventNodeIssue (fs : Fields) (node : String) : Issue :=
  let parts := node.splitOn "."
  -- Line-delimited splitting with '.' does not produce the last empty field.
  if (parts.length - (if node.endsWith "." then 1 else 0)) != 3 then
    some ("Invalid calendar event key: " ++ node)
  else if (field fs node "name").isNone then some "No such node (name)"
  else match field fs node "date" with
    | none => some "No such node (date)"
    | some d => if (eventDate? d).isSome then none else some ("Invalid date format: " ++ d)

/-- First event error, in *input* order. Empty INI sections are not nodes. -/
def eventsError (fs : Fields) : Issue :=
  let nodes := ((fs.map eventNode).filter (·.startsWith "calendar-events.")).eraseDups
  firstIssue (eventNodeIssue fs) nodes

private def hexDigit (c : Char) : Bool := digit c || ('a' ≤ c && c ≤ 'f')

-- std::stoi parses a signed decimal prefix; overflow is an error, trailing text is not.
private def channelInt? (tok : String) : Option Int :=
  let (neg,rest) := signDigits tok.toList
  let ds := rest.takeWhile digit
  let n := magnitude ds
  if ds.isEmpty || n > (if neg then 2147483648 else 2147483647) then none
  else some (withSign neg n)

private def numbers (v : String) : Except String (List Int) :=
  let sp := v.toList.map fun c => if ws c || c == ',' then ' ' else c
  ((String.ofList sp).splitOn " " |>.filter (!·.isEmpty)).mapM fun tok =>
    match channelInt? tok with
    | some i => pure i
    | none => .error ("Invalid numeric value in color: " ++ tok)

private def octet (i : Int) : Bool := 0 ≤ i && i ≤ 255

private def rgbIssue (fnName original args : String) : Issue :=
  match numbers args with
  | .error msg => some msg
  | .ok ns =>
    if fnName == "ansi256" then
      if ns.length != 1 then some ("ansi256 expects 1 value: " ++ original)
      else if ns.all octet then none else some ("ansi256 value out of range: " ++ original)
    else
      let alpha := fnName == "rgba"
      let t := if alpha then "RGBA" else "RGB"
      if ns.length != (if alpha then 4 else 3) then
        some (t ++ (if alpha then " color expects 4 values: " else " color expects 3 values: ") ++ original)
      else if !(ns.take 3).all octet then some (t ++ " values out of range: " ++ original)
      else if alpha && !(ns.drop 3).all octet then some ("RGBA alpha out of range: " ++ original)
      else none

private def ansi16Issue (args : String) : Issue :=
  let t := trim args
  if t.isEmpty then some "ansi16 color value is empty"
  else if t.toList.all digit then
    let n := magnitude t.toList
    if n > 2147483647 then some ("Invalid ansi16 numeric value: " ++ t)
    else if n > 15 then some ("ansi16 value out of range: " ++ t)
    else none
  else
    let names := ["black","red","green","yellow","blue","magenta","cyan","white"]
    if names.any (fun n => t == n || t == "bright" ++ n) then none
    else some ("Unknown ansi16 color name: " ++ t)

/-- Error body for one color, before attaching the fully qualified field name. -/
def colorIssue (value : String) : Issue :=
  let s := trim value
  let lo := s.toLower
  if s.isEmpty || lo == "default" then none
  else if lo.startsWith "#" then
    if s.utf8ByteSize != 7 then some ("Invalid hex color format: " ++ s)
    else if !(lo.toList.drop 1).all hexDigit then some ("Invalid hex color value: " ++ s)
    else none
  else
    let cs := lo.toList
    let fnName := String.ofList (cs.takeWhile (· != '('))
    let argCs := (cs.dropWhile (· != '(')).drop 1
    if !lo.endsWith ")" || argCs.length < 2 then some ("Invalid color format: " ++ s)
    else
      let args := String.ofList (argCs.take (argCs.length - 1))
      if fnName == "ansi16" then ansi16Issue args
      else if ["rgb","rgba","ansi256"].contains fnName then rgbIssue fnName s args
      else some ("Unknown color format: " ++ s)

private def checkColor (fs : Fields) (sec key : String) : Issue := do
  let v ← field fs sec key
  let e ← colorIssue v
  return "Invalid " ++ sec ++ "." ++ key ++ " (" ++ v ++ "): " ++ e

private def border (fs : Fields) (sec key : String) : Issue := do
  let v ← field fs sec key
  let n := v.toLower
  if ["","light","dashed","heavy","double","rounded","empty"].contains n then none
  else return "Invalid border style for " ++ sec ++ "/" ++ key ++ ": " ++ n

private def componentBorder (fs : Fields) (sec name : String) : Issue :=
  let key := name ++ ".border"
  -- Presence, even with an empty value, shadows the dedicated subsection.
  if (field fs sec key).isSome then border fs sec key else border fs (sec ++ "." ++ name) "border"

private def mdTheme (fs : Fields) (sec : String) : Issue :=
  firstIssue (checkColor fs (sec ++ ".markdown-theme"))
    ["header1","header2","header3","header4","header5","header6","list","quote","code-fg"]

/-- Theme checks have fixed semantic order, independent of the order of sections.
    Unrecognized style flag values do not raise a validation error. -/
def themeError (fs : Fields) : Issue :=
  let a := "view.annual-view.theme"
  let s := "view.scratchpad-view.theme"
  let dates := ["empty-date","log-date","highlighted-date","weekend-date","event-date","todays-date"]
  firstIssue (fun d => firstIssue (checkColor fs (a ++ "." ++ d)) ["fgcolor","bgcolor"]) dates
    <|> firstIssue (border fs a) ["calendar-border","calendar-month-border"]
    <|> firstIssue (componentBorder fs a) ["tags-menu","sections-menu","events-list","log-entry-preview"]
    <|> mdTheme fs (a ++ ".log-entry-preview")
    <|> firstIssue (componentBorder fs s) ["menu","preview"]
    <|> mdTheme fs (s ++ ".preview")

/-- For property-tree flags only the lowercase word true or an integral value
    exactly equal to one is true (e.g. +01). Other spellings don't enable git. -/
def flagOn (s : String) : Bool :=
  let t := trim s
  let (neg,cs) := signDigits t.toList
  t == "true" || (!neg && cs.all digit && magnitude cs == 1)

structure GitOptions where
  keyPath : String
  pubPath : String
  root : String
  branch : String
  remote : String
  deriving BEq, Repr, Inhabited

private def substrError := "basic_string::substr: __pos (which is 2) > this->size() (which is 1)"

private def userPath (home s : String) : Except String String :=
  if s == "~" then .error substrError
  else if !s.startsWith "~" then .ok s
  else
    let suffix := str ((bs s).drop 2)
    .ok (if suffix.startsWith "/" then suffix else joinPath home suffix)

private def gitOptionsFor (home : String) (fs : Fields) : Except String (Option GitOptions) := do
  let g := field fs "git"
  if !(flagOn ((g "enable-git-log-repo").getD "")) then return none
  let priv ← userPath home ((g "ssh-key-path").getD "")
  let pub ← userPath home ((g "ssh-pub-key-path").getD "")
  return some ⟨priv, pub, (g "repo-root").getD "", (g "main-branch-name").getD "master",
    (g "remote-name").getD "origin"⟩

/-- Normalized git settings, or none for a disabled integration. The repository
    root is used as written; only the SSH key paths expand '~'. -/
def gitOptions (o : Options) (raw : Option String := none) : Except String (Option GitOptions) :=
  gitOptionsFor o.home (fields o raw)

private def configFieldsError (home : String) (fs : Fields) : Issue :=
  eventsError fs <|>
    (if field fs "" "log-dir-path" == some "~" then some substrError
     else match gitOptionsFor home fs with
     | .error e => some e
     | .ok _ => themeError fs)

/-- Run just after syntactic INI parsing, *before* checking for required CLI
    values/password. Raw text is optional, but is lossless for dotted INI keys. -/
def configError (o : Options) (raw : Option String := none) : Issue :=
  configFieldsError o.home (fields o raw)

theorem event_error_first (home : String) (fs : Fields) (s : String)
    (h : eventsError fs = some s) : configFieldsError home fs = some s := by
  simp [configFieldsError, h]

private def segments (s : String) := (s.splitOn "/").filter (!·.isEmpty)

private def normalSegments (s : String) : List String :=
  let abs := s.startsWith "/"
  let rev := (segments s).foldl (fun (stk : List String) x =>
    if x == "." then stk
    else if x == ".." then
      match stk with
      | h :: t => if h == ".." then x :: stk else t
      | [] => if abs then [] else [x]
    else x :: stk) []
  rev.reverse

private def pathEq (x y : String) : Bool :=
  x.startsWith "/" == y.startsWith "/" && segments x == segments y &&
    x.endsWith "/" == y.endsWith "/"

/-- Equality of the filesystem paths as spelled counts as containment. Otherwise
    this is a *strict* lexical ancestor test, not realpath or a string prefix. -/
def repoContains (root dir : String) : Bool :=
  if pathEq root dir then true
  else
    let a := normalSegments root
    let b := normalSegments dir
    if root.startsWith "/" && a.isEmpty then
      !(root.utf8ByteSize > 1 && (segments root).isEmpty) || (dir.startsWith "/" && !b.isEmpty)
    else root.startsWith "/" == dir.startsWith "/" && !a.isEmpty &&
         a.length < b.length && b.take a.length == a

/-- Checks not requiring filesystem observations. The root test uses the
    effective log directory (after CLI overrides). Paths in errors are unquoted. -/
def gitOptionError (dir : String) (g : GitOptions) : Issue :=
  if g.keyPath.isEmpty then some "SSH key path can not be empty!"
  else if g.pubPath.isEmpty then some "SSH public key path can not be empty!"
  else if g.branch.isEmpty then some "Main branch name can not be empty!"
  else if g.remote.isEmpty then some "Remote name can not be empty!"
  else if g.root.isEmpty then some "Git repository root can not be empty!"
  else if !repoContains g.root dir then
    some ("Error! Git repo root (" ++ g.root ++ ") is not parent of log dir (" ++ dir ++ ")!")
  else none

private def statPath (path : String) : FreeSys CoreCaps (Ret StatObs) :=
  FreeSys.call (PolyOp.getAttr (.stat (.atPath none (bs path) true))).toSys hFs

private def hasKind (path : String) (kind : FileKind) : FreeSys CoreCaps Bool := do
  match ← statPath path with
  | .ok s => return s.kind == kind
  | _ => return false

private def errnoMsg : Errno → String
  | .ENOENT => "No such file or directory"
  | .ENOTDIR => "Not a directory"
  | .EISDIR => "Is a directory"
  | .ENAMETOOLONG => "File name too long"
  | .EACCES => "Permission denied"
  | .EPERM => "Operation not permitted"
  | .ELOOP => "Too many levels of symbolic links"
  | .EIO => "Input/output error"
  | .EINTR => "Interrupted system call"
  | .EAGAIN => "Resource temporarily unavailable"
  | .EBADF => "Bad file descriptor"
  | .EMFILE => "Too many open files"
  | .EINVAL => "Invalid argument"
  | e => "Unknown error " ++ toString e.code

private def needPath (label path : String) : FreeSys CoreCaps Issue := do
  match ← statPath path with
  | .ok _ => return none
  | .err .ENOENT | .err .ENOTDIR => return some (label ++ " does not exist: " ++ path)
  | .err e => return some ("filesystem error: status: " ++ errnoMsg e ++ " [" ++ path ++ "]")
  | .wouldBlock _ => return some ("filesystem error: status: Resource temporarily unavailable [" ++ path ++ "]")

private def checkGitFS (dir : String) (g : GitOptions) : FreeSys CoreCaps Issue := do
  if let some e := gitOptionError dir g then return some e
  if let some e ← needPath "SSH key" g.keyPath then return some e
  if let some e ← needPath "SSH public key" g.pubPath then return some e
  needPath "Git repository root" g.root

-- A finite read of a regular metadata file. Short reads retain progress. Each
-- byte can cost a separate read; allow extra rounds for interrupts. Never read
-- keys, FIFOs, devices, or a live log stream as repository metadata.
private def readChunks (fd : Fd) : Nat → Nat → List Bytes → FreeSys CoreCaps (Ret Bytes)
  | _, 0, acc => pure (.ok acc.reverse.flatten)
  | 0, _+1, _ => pure (.err .EINTR)
  | fuel+1, n+1, acc => do
    match ← FreeSys.call (.read fd (min (n+1) 65536)) hIo with
    | .err .EINTR => readChunks fd fuel (n+1) acc
    | .err e => return .err e
    | .wouldBlock w => return .wouldBlock w
    | .ok buf =>
      if buf.size == 0 then return .ok acc.reverse.flatten
      else readChunks fd fuel (n+1 - buf.size) (buf.data.toList :: acc)

private def readRegular (path : String) : FreeSys CoreCaps (Ret String) := do
  match ← statPath path with
  | .err e => return .err e
  | .wouldBlock w => return .wouldBlock w
  | .ok s =>
    if s.kind != .regular then return .err .EINVAL
    match ← FreeSys.call (PolyOp.acquire (.openFile none (bs path)
        {cloexec := true, nonblock := true} 0)).toSys hFs with
    | .err e => return .err e
    | .wouldBlock w => return .wouldBlock w
    | .ok fd =>
      let st ← FreeSys.call (PolyOp.getAttr (.stat (.fd fd))).toSys hIo
      let value ← match st with
        | .ok f => if f.kind == .regular then readChunks fd (f.size + 8) f.size []
                   else pure (.err .EINVAL)
        | .err e => pure (.err e)
        | .wouldBlock w => pure (.wouldBlock w)
      let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
      return value.map str

private def flatName (f : Field) := if f.sec.isEmpty then f.key else f.sec ++ "." ++ f.key

-- A cached, already syntax-checked file is the preferred input. If all we have
-- is the lossy view and a path, use a matching regular file to restore grouping.
-- Never replace the user's Options.ini with data from an unrelated config.
private def resolveFields (o : Options) (raw : Option String) : FreeSys CoreCaps Fields := do
  if let some text := raw then return fieldsFromText text
  let fallback := fieldsFromPairs o.ini
  if o.config.isEmpty || !o.ini.any (fun p => p.1.startsWith "view." ||
      p.1.startsWith "calendar-events." || p.1.startsWith "git.") then return fallback
  let .ok src ← readRegular o.config | return fallback
  let fs := fieldsFromText src
  let pairs := fs.map (fun f => (flatName f, f.val))
  if pairs == o.ini || pairs == o.ini.reverse then return fs
  -- Some callers store the pairs in sorted rather than declaration order.
  let cmp := fun (a b : String × String) =>
    if a.1 == b.1 then decide (a.2 ≤ b.2) else decide (a.1 < b.1)
  if pairs.length == o.ini.length && pairs.mergeSort cmp == o.ini.mergeSort cmp then return fs
  return fallback

/-- The config-only phase as a finite observation when raw text is not at the
    call site. It can restore the section/key split from a matching o.config. -/
def configStage (o : Options) (raw : Option String := none) : FreeSys CoreCaps Issue := do
  let fs ← resolveFields o raw
  return configFieldsError o.home fs

private def gitSetupFor (o : Options) (fs : Fields) : FreeSys CoreCaps Issue :=
  match gitOptionsFor o.home fs with
  | .error e => pure (some e)
  | .ok none => pure none
  | .ok (some g) => checkGitFS o.dir g

/-- Run after required CLI parameters/passwords are checked, even in --encrypt
    and --decrypt modes. This stage never tries to open the git repository. -/
def gitSetup (o : Options) (raw : Option String := none) : FreeSys CoreCaps Issue := do
  if raw.isNone && !o.ini.any (fun p => p.1.startsWith "git.") then return none
  gitSetupFor o (← resolveFields o raw)

/-- Convenience for callers who have already validated the CLI options. For
    exact interleaving use configError, finish checking CLI values, then gitSetup. -/
def beforeCrypto (o : Options) (raw : Option String := none) : FreeSys CoreCaps Issue := do
  let fs ← resolveFields o raw
  match configFieldsError o.home fs with
  | some e => return some e
  | none => gitSetupFor o fs

private def appendPath (base rel : String) : String :=
  if rel.startsWith "/" then rel else joinPath base rel

private def absoluteLex (cwd path : String) : String :=
  "/" ++ String.intercalate "/" (normalSegments (appendPath cwd path))

private def absParts (rev : List String) := "/" ++ String.intercalate "/" rev.reverse

-- realpath of an existing git root or a gitfile target (but not the lexical
-- containment check above). Restart on a link, bounding restarts by Linux's
-- link traversal limit. Only readlink is needed, no chdir or global mutation.
private def followPass (rev : List String) : List String →
    FreeSys CoreCaps ((List String × List String) ⊕ String)
  | [] => pure (.inr (absParts rev))
  | seg :: rest =>
    if seg == "." then followPass rev rest
    else if seg == ".." then followPass (rev.drop 1) rest
    else do
      let path := absParts (seg :: rev)
      match ← FreeSys.call (PolyOp.getAttr (.readlink none (bs path))).toSys hFs with
      | .ok b =>
        let tgt := str b
        return .inl ((if tgt.startsWith "/" then [] else rev), segments tgt ++ rest)
      | _ => followPass (seg :: rev) rest

private def followLinks : Nat → List String → List String → FreeSys CoreCaps String
  | 0, rev, todo => pure (absoluteLex (absParts rev) (String.intercalate "/" todo))
  | n+1, rev, todo => do
    match ← followPass rev todo with
    | .inr path => return path
    | .inl (r,t) => followLinks n r t

private def gitRealPath (cwd path : String) : FreeSys CoreCaps String :=
  followLinks 41 [] (segments (appendPath cwd path))

private def gitAtOpen (e : String) : String :=
  "Git error @/workspace/source/utils/git_repo.cpp:95\n\t" ++ e

private def notRepo (root : String) :=
  gitAtOpen ("could not find repository from '" ++ root ++ "'")

structure RepoLayout where
  gitDir : String
  common : String

private def commonAt (d : String) : FreeSys CoreCaps (Option String) := do
  let path := joinPath d "commondir"
  if !(← hasKind path .regular) then return some d
  let .ok text ← readRegular path | return none
  let v := trim text
  if v.isEmpty || absoluteLex d v == absoluteLex "/" d then return none
  return some (appendPath d v)

-- Ordinary checkouts, bare repositories, and linked checkout administrative
-- dirs share this layout. HEAD belongs to the checkout, refs and objects to
-- the common dir. An unborn branch and a missing remote are not open errors.
private def layoutAt (d : String) : FreeSys CoreCaps (Option RepoLayout) := do
  if !(← hasKind (joinPath d "HEAD") .regular) then return none
  let some c ← commonAt d | return none
  if !(← hasKind (joinPath c "objects") .directory) then return none
  if !(← hasKind (joinPath c "refs") .directory) then return none
  return some ⟨d,c⟩

private def resolvedTarget (p : String) : FreeSys CoreCaps Issue := do
  match ← statPath p with
  | .ok _ => return none
  | .err e => return some (gitAtOpen ("failed to resolve path '" ++ p ++ "': " ++ errnoMsg e))
  | _ => return some (gitAtOpen ("failed to resolve path '" ++ p ++ "': Resource temporarily unavailable"))

private def gitFile (cwd parent path root : String) :
    FreeSys CoreCaps (Except String RepoLayout) := do
  let malformed := gitAtOpen ("the `.git` file at '" ++ path ++ "' is malformed")
  match ← readRegular path with
  | .err .EACCES => return .error (gitAtOpen ("failed open - '" ++ path ++ "' is locked: Permission denied"))
  | .ok body =>
    if !body.startsWith "gitdir:" then return .error malformed
    let name := trim (String.ofList (body.toList.drop 7))
    if name.isEmpty then return .error malformed
    let p := appendPath parent name
    if let some e ← resolvedTarget p then return .error e
    if let some layout ← layoutAt (← gitRealPath cwd p) then return .ok layout
    return .error (notRepo root)
  | _ => return .error (notRepo root)

private def findLayout (cwd root : String) : FreeSys CoreCaps (Except String RepoLayout) := do
  let d ← gitRealPath cwd root
  let dotGit := joinPath d ".git"
  if ← hasKind dotGit .regular then return ← gitFile cwd d dotGit root
  if let some l ← layoutAt dotGit then return .ok l
  if let some l ← layoutAt d then return .ok l
  if (segments d).getLast? == some ".git" && (← hasKind d .regular) then
    let parent := "/" ++ String.intercalate "/" ((segments d).dropLast)
    return ← gitFile cwd parent d root
  return .error (notRepo root)

-- The local repository format is a separate grammar from the application INI.
-- Only open-time settings (format, extensions, bare and worktree) need interpretation.
private abbrev GitPairs := List (String × Option String)

private def cfgKeyChar (c : Char) := digit c || ('A' ≤ c && c ≤ 'Z') ||
  ('a' ≤ c && c ≤ 'z') || c == '-'

private def logicalLines (raw : String) : List (Nat × String) := Id.run do
  let mut start := 1
  let mut n := 1
  let mut carry := ""
  let mut rev := []
  for line in raw.splitOn "\n" do
    let ln := (if line.endsWith "\r" then String.ofList line.toList.dropLast else line)
    let full := carry ++ ln
    if (full.toList.reverse.takeWhile (· == '\\')).length % 2 == 1 then
      carry := String.ofList full.toList.dropLast
    else
      rev := (start, full) :: rev
      start := n+1
      carry := ""
    n := n+1
  if !carry.isEmpty then rev := (start,carry) :: rev
  return rev.reverse

private def stripComment (quoted : Bool) : List Char → List Char
  | [] => []
  | '\\' :: c :: cs => '\\' :: c :: stripComment quoted cs
  | '"' :: cs => '"' :: stripComment (!quoted) cs
  | c :: cs => if !quoted && (c == '#' || c == ';') then [] else c :: stripComment quoted cs

private def unescape : List Char → List Char → Except String String
  | [], acc => .ok (String.ofList acc.reverse)
  | '"' :: cs, acc => unescape cs acc
  | '\\' :: c :: cs, acc =>
    let escape := match c with
      | 'b' => some (Char.ofNat 8) | 'n' => some '\n' | 't' => some '\t'
      | '\\' => some '\\' | '"' => some '"' | _ => none
    match escape with
    | some v => unescape cs (v :: acc)
    | none => .error ("invalid escape at " ++ String.ofList (c :: cs))
  | c :: cs, acc => unescape cs (c :: acc)

private def sectionName (cs : List Char) (loc : String) : Except String String := do
  let name := String.ofList (cs.takeWhile (fun c => cfgKeyChar c || c == '.'))
  let rest := cs.drop name.length
  let err := fun (why : String) (column : Bool) =>
    "failed to parse config file: " ++ why ++ " (in " ++ loc ++
      (if column then ", column " ++ toString (2 + name.length) else "") ++ ")"
  if name.isEmpty then return ← .error (err "unexpected character in header" true)
  match rest with
  | ']' :: _ => return name.toLower
  | [] => return ← .error (err "missing ']' in section header" false)
  | c :: _ =>
    if !ws c then return ← .error (err "unexpected character in header" true)
    let '"' :: quoted := rest.dropWhile ws | return ← .error (err "missing quotation marks in section header" false)
    let parts := String.ofList quoted |>.splitOn "\"]"
    if parts.length < 2 then
      if quoted.contains '"' then return ← .error (err "unexpected text after closing quotes" true)
      else return ← .error (err "missing closing quotation mark in section header" false)
    return name.toLower ++ "." ++ (parts.headD "")

private def readGitPairs (path raw : String) : Except String GitPairs := do
  let mut sec := ""
  let mut kv : GitPairs := []
  let content := match raw.toList with
    | c :: rest => if c.toNat == 65279 then String.ofList rest else raw
    | [] => raw
  for (n,line) in logicalLines content do
    let clean := trim line
    if clean.startsWith "[" then
      sec ← sectionName (clean.toList.drop 1) (path ++ ":" ++ toString n)
    else
      let t := trim (String.ofList (stripComment false clean.toList))
      if !t.isEmpty then
        let k := trim (String.ofList (t.toList.takeWhile (· != '=')))
        if k.isEmpty || !k.toList.all cfgKeyChar then
          return ← .error ("failed to parse config file: invalid configuration key (in " ++
            path ++ ":" ++ toString n ++ ")")
        let rest := t.toList.dropWhile (· != '=')
        let val ← match rest with
          | [] => pure none
          | _ :: cs => (unescape (trim (String.ofList cs)).toList []).map some
        kv := ((if sec.isEmpty then "" else sec ++ ".") ++ k.toLower,val) :: kv
  -- Reverse declaration order makes singleton lookups last-wins.
  return kv

private def radixDigit (c : Char) : Nat :=
  if digit c then c.toNat - 48 else if 'a' ≤ c && c ≤ 'f' then c.toNat - 87 else 16

private def gitInt? (s : String) : Option Int := do
  let (neg,cs) := signDigits s.toLower.toList
  let factor := match cs.getLast? with
    | some 'k' => 1024 | some 'm' => 1048576 | some 'g' => 1073741824 | _ => 1
  let num := if factor == 1 then cs else cs.dropLast
  let (base, digits) := match num with
    | '0' :: 'x' :: rest => (16,rest)
    | '0' :: _ => (8,num)
    | _ => (10,num)
  if digits.isEmpty || !digits.all (fun c => radixDigit c < base) then none
  else
    let n := factor * digits.foldl (fun a c => min 2147483649 (a*base + radixDigit c)) 0
    if n > (if neg then 2147483648 else 2147483647) then none else some (withSign neg n)

private def bare? : Option String → Option Bool
  | none => some true
  | some v =>
    if ["true","yes","on"].contains v.toLower then some true
    else if ["","false","no","off"].contains v.toLower then some false
    else (gitInt? v).map (· != 0)

private def workTreeSetting (ps : GitPairs) : Except String (Option String) := do
  let get := fun (k : String) => (ps.find? (fun p => p.1 == k)).map Prod.snd
  if let some raw := get "core.repositoryformatversion" then
    let v := raw.getD "(null)"
    let some n := gitInt? v | return ← .error ("failed to parse '" ++ v ++ "' as a 32-bit integer")
    if n > 1 then
      return ← .error ("unsupported repository version " ++ toString n ++ "; only versions up to 1 are supported")
    if n == 1 then
      if let some (k,_) := ps.reverse.find? (fun p =>
          p.1.startsWith "extensions." && p.1 != "extensions.noop") then
        return ← .error ("unsupported extension name " ++ k)
  if let some raw := get "core.bare" then
    let some isBare := bare? raw |
      return ← .error ("failed to parse '" ++ raw.getD "" ++ "' as a boolean value")
    if isBare then return none
  return (get "core.worktree").join

private def checkRepoConfig (l : RepoLayout) : FreeSys CoreCaps Issue := do
  let path := joinPath l.common "config"
  let .ok text ← readRegular path | return none
  match (readGitPairs path text).bind workTreeSetting with
  | .error e => return some (gitAtOpen e)
  | .ok none => return none
  | .ok (some name) =>
    if name.isEmpty then return none
    resolvedTarget (appendPath l.gitDir name)

private def openRepository (root : String) : FreeSys CoreCaps Issue := do
  let cwdR ← FreeSys.call (PolyOp.getAttr .cwd).toSys hFs
  let cwd := match cwdR with | .ok bytes => str bytes | _ => "/"
  match ← findLayout cwd root with
  | .error e => return some e
  | .ok l => checkRepoConfig l

/-- After gitSetup but only on the journal/UI path, before checking the
    repository password. No discovery in parents, network access or git writes. -/
def normalOnly (o : Options) (raw : Option String := none) : FreeSys CoreCaps Issue := do
  if o.encrypt || o.decrypt then return none
  if raw.isNone && !o.ini.any (fun p => p.1.startsWith "git.") then return none
  match gitOptionsFor o.home (← resolveFields o raw) with
  | .ok none => return none
  | .error e => return some e
  | .ok (some g) => openRepository g.root

/-- Crypto modes cannot accidentally enter the repository opener, even when
    the caller unconditionally composes both validation stages. -/
theorem normalOnly_crypto (o : Options) (raw : Option String)
    (h : (o.encrypt || o.decrypt) = true) : normalOnly o raw = pure none := by
  simp [normalOnly, h]

/-- An early INI error masks every subsequent git filesystem check. With the
    parser's original text this is an immediate return, not even a stat. -/
theorem beforeCrypto_early (o : Options) (raw msg : String)
    (h : configError o (some raw) = some msg) :
    beforeCrypto o (some raw) = pure (some msg) := by
  change configFieldsError o.home (fieldsFromText raw) = some msg at h
  change (match configFieldsError o.home (fieldsFromText raw) with
    | some e => pure (some e)
    | none => gitSetupFor o (fieldsFromText raw)) = _
  rw [h]

private theorem givenFields (o : Options) (raw : String) :
    resolveFields o (some raw) = pure (fieldsFromText raw) := rfl

theorem gitSetup_disabled (o : Options) (raw : String)
    (h : gitOptions o (some raw) = .ok none) :
    gitSetup o (some raw) = pure none := by
  have h' : gitOptionsFor o.home (fieldsFromText raw) = .ok none := h
  simp [gitSetup, givenFields, gitSetupFor, h']

end Caps.Valid

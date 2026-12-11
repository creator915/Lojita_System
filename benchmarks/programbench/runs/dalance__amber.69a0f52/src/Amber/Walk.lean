import Amber.Types
import Std.Data.HashSet.Basic
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import LojitaCtx.Io.BufferState
namespace Amber.Walk
open Amber.Types LojitaCtx.Posix LojitaCtx.Io
 
-- A rule is compiled once when entering its directory. Each Boolean row
-- records which prefixes of the name (or component path) can match so far.
private inductive Atom where
  | lit (c : Char)
  | any
  | star
  | chars (neg : Bool) (ranges : List (Char × Char))

private abbrev Ranges := List (Char × Char)

private inductive ClassItem where
  | ch (c : Char) (escaped : Bool)
  | group (rs : Ranges)

private def namedRanges : String → Option Ranges
  | "digit" => some [('0','9')]
  | "lower" => some [('a','z')]
  | "upper" => some [('A','Z')]
  | "alpha" => some [('a','z'),('A','Z')]
  | "alnum" => some [('a','z'),('A','Z'),('0','9')]
  | "xdigit" => some [('a','f'),('A','F'),('0','9')]
  | "blank" => some [('\t','\t'),(' ',' ')]
  | "space" => some [('\t','\r'),(' ',' ')]
  | "cntrl" => some [(Char.ofNat 0,Char.ofNat 31),(Char.ofNat 127,Char.ofNat 127)]
  | "graph" => some [('!','~')]
  | "print" => some [(' ','~')]
  | "punct" => some [('!','/'),(':','@'),('[','\x60'),('{','~')]
  | _ => none

private def bracket : Nat → List Char → List ClassItem →
    Option (List ClassItem × List Char)
  | 0, _, _ | _, [], _ => none
  | n+1, '\\' :: c :: cs, acc => bracket n cs (.ch c true :: acc)
  | n+1, '[' :: ':' :: cs, acc =>
    let name := cs.takeWhile Char.isAlpha
    match namedRanges (String.ofList name), cs.dropWhile Char.isAlpha with
    | some rs, ':' :: ']' :: rest => bracket n rest (.group rs :: acc)
    | _, _ => bracket n (':' :: cs) (.ch '[' false :: acc)
  | n+1, c :: cs, acc =>
    if c == ']' && !acc.isEmpty then some (acc.reverse, cs)
    else bracket n cs (.ch c false :: acc)

private def ranges : List ClassItem → Ranges
  | .ch a _ :: .ch '-' false :: .ch b _ :: rest => (a,b) :: ranges rest
  | .ch a _ :: rest => (a,a) :: ranges rest
  | .group rs :: rest => rs ++ ranges rest
  | [] => []

private def atoms : Nat → List Char → List Atom
  | 0, _ | _, [] => []
  | n+1, '\\' :: c :: cs => .lit c :: atoms n cs
  | n+1, '*' :: cs => .star :: atoms n cs
  | n+1, '?' :: cs => .any :: atoms n cs
  | n+1, '[' :: cs =>
    let (neg, body) := match cs with
      | '!' :: t | '^' :: t => (true, t)
      | _ => (false, cs)
    match bracket n body [] with
    | some (xs, rest) => .chars neg (ranges xs) :: atoms n rest
    | none => .lit '[' :: atoms n cs
  | n+1, c :: cs => .lit c :: atoms n cs

private def spread (active : Bool) : List Bool → List Bool
  | [] => []
  | b :: bs => let yes := active || b; yes :: spread yes bs

private def advance {α : Type} (input : List α) (matchOne : α → Bool) (row : List Bool) :=
  false :: List.zipWith (fun a live => live && matchOne a) input row

private def nameMatch (pat : List Atom) (input : List Char) : Bool :=
  let initial := true :: List.replicate input.length false
  let row := pat.foldl (fun row atom => match atom with
    | .star => spread false row
    | .any => advance input (fun _ => true) row
    | .lit c => advance input (· == c) row
    | .chars neg rs => advance input (fun c =>
        (rs.any (fun (lo, hi) => lo ≤ c && c ≤ hi)) != neg) row) initial
  row.getLast?.getD false

private inductive Piece where
  | deep
  | segment (p : List Atom)

private def pieces : List (List Char) → List Piece
  | [] => []
  | part :: ps =>
    if part == ['*','*'] then
      -- A trailing slash-double-star denotes contents, not the directory itself.
      if ps.isEmpty then [.segment [.star], .deep] else .deep :: pieces ps
    else .segment (atoms part.length part) :: pieces ps

private def pathMatch (pat : List Piece) (parts : List (List Char)) : Bool :=
  let initial := true :: List.replicate parts.length false
  let row := pat.foldl (fun row p => match p with
    | .deep => spread false row
    | .segment a => advance parts (nameMatch a) row) initial
  row.getLast?.getD false

private inductive Pattern where
  | name (p : List Atom)
  | path (p : List Piece)

private structure Rule where
  pat : Pattern
  ignore : Bool
  dirOnly : Bool

private def cleanLine (cs : List Char) : List Char :=
  let rev := match cs.reverse with | '\r' :: r => r | r => r
  let tailPart := rev.dropWhile (· == ' ')
  let quotedSpace := rev.head? == some ' ' && (tailPart.takeWhile (· == '\\')).length % 2 == 1
  (if quotedSpace then ' ' :: tailPart else tailPart).reverse

private def parseLine (line : String) : Option Rule := Id.run do
  let cs := cleanLine line.toList
  if cs.isEmpty || cs.head? == some '#' then return none
  let (ignore, cs) := match cs with | '!' :: t => (false,t) | _ => (true,cs)
  let (dirOnly, body) := match cs.reverse with
    | '/' :: rest => (true, rest.reverse)
    | _ => (false, cs)
  if body.isEmpty then return none
  let p := if body.contains '/' then
      let rel := match body with | '/' :: rest => rest | _ => body
      Pattern.path (pieces (rel.splitOn '/'))
    else Pattern.name (atoms body.length body)
  return some ⟨p, ignore, dirOnly⟩

private def loadRules (raw : Bytes) : List Rule :=
  let bytes := match raw with | 239 :: 187 :: 191 :: tl => tl | _ => raw
  -- Last matching line wins; an unreadable UTF-8 line does not corrupt its siblings.
  ((bytes.splitOn (10 : UInt8)).filterMap fun line =>
    (String.fromUTF8? line.toByteArray).bind parseLine).reverse

private structure Scope where
  rules : List Rule := []
  belowRev : List String := []

private def Scope.child (sc : Scope) (name : String) : Scope :=
  if sc.rules.isEmpty then sc else {sc with belowRev := name :: sc.belowRev}

private def Scope.ignored (sc : Scope) (dir : Bool) : Bool :=
  if sc.rules.isEmpty then false else
  let basename := (sc.belowRev.head?.getD "").toList
  let parts := sc.belowRev.reverse.map String.toList
  match sc.rules.find? (fun r => (!r.dirOnly || dir) && (match r.pat with
      | .name p => nameMatch p basename
      | .path p => pathMatch p parts)) with
  | some r => r.ignore
  | none => false

private abbrev Fs (A : Type) := FreeSys CoreCaps A
private abbrev Phys := List Bytes  -- physical components, basename first
private abbrev DirId := Nat × Nat

private def identityOf (st : StatObs) : DirId := (st.dev, st.ino)

private def stat (path : String) (follow : Bool) : Fs (Ret StatObs) :=
  FreeSys.call (PolyOp.getAttr (.stat (.atPath none (b path) follow))).toSys hFs

private def dirSpelling (p : String) : String :=
  let r := p.toList.reverse.dropWhile (· == '/')
  if r.isEmpty && !p.isEmpty then "/" else String.ofList r.reverse

private def join (dir name : String) : String :=
  if dir.endsWith "/" then dir ++ name else dir ++ "/" ++ name

private def parent? (p : String) : Option String :=
  let rev := (p.toList.reverse.dropWhile (· != '/'))
  if rev.isEmpty then none else
    let dir := rev.dropWhile (· == '/')
    some (if dir.isEmpty then "/" else String.ofList dir.reverse)

private def lexical (rev : Phys) (seg : Bytes) : Phys :=
  if seg.isEmpty || seg == [46] then rev
  else if seg == [46,46] then rev.drop 1
  else seg :: rev

private def absolute (rev : Phys) : Bytes := 47 :: List.intercalate [47] rev.reverse

-- Keep the user-facing path independent of the dedup key. In particular, two
-- hard links are different canonical paths, while a symlink and its target
-- share a key. Only links and explicit arguments need component resolution.
private def resolveParts (onLink : Phys → List Bytes → Fs Phys) (rev : Phys) :
    List Bytes → Fs Phys
  | [] => pure rev
  | seg :: rest => do
    if seg.isEmpty || seg == [46] || seg == [46,46] then
      return ← resolveParts onLink (lexical rev seg) rest
    let next := seg :: rev
    match ← FreeSys.call (PolyOp.getAttr (.readlink none (absolute next))).toSys hFs with
    | .ok dest => onLink (if dest.head? == some 47 then [] else rev)
                       (dest.splitOn (47 : UInt8) ++ rest)
    | _ => resolveParts onLink next rest

private def resolve : Nat → Phys → List Bytes → Fs Phys
  | 0 => fun rev parts => pure (parts.foldl lexical rev)
  | n+1 => resolveParts (resolve n)

private def physical (base : Phys) (path : Bytes) : Fs Phys :=
  -- A following stat has already succeeded: the OS's link limit applies.
  resolve 40 (if path.head? == some 47 then [] else base) (path.splitOn (47 : UInt8))

private def cwdParts : Fs Phys := do
  match ← FreeSys.call (PolyOp.getAttr .cwd).toSys hFs with
  | .ok bs => return (bs.splitOn (47 : UInt8)).foldl lexical []
  | _ => return []

private def vcsDir (name : String) : Bool :=
  name == ".git" || name == ".hg" || name == ".svn" || name == ".bzr"

private def quotePath (p : String) : String :=
  let hex := "0123456789abcdef".toList
  let escaped := p.foldl (fun acc c => match c with
    | '"' => acc ++ "\\\""
    | '\\' => acc ++ "\\\\"
    | '\n' => acc ++ "\\n"
    | '\r' => acc ++ "\\r"
    | '\t' => acc ++ "\\t"
    | _ =>
      let n := c.toNat
      if n == 0 then acc ++ "\\0" else
      if n < 32 || (127 ≤ n && n ≤ 159) then
        let ds := if n < 16 then [hex[n]?.getD '0']
                  else [hex[n / 16]?.getD '0', hex[n % 16]?.getD '0']
        acc ++ "\\u{" ++ String.ofList ds ++ "}"
      else acc.push c) "\""
  escaped ++ "\""

private def osMessage : Errno → String
  | .ENOENT => "No such file or directory"
  | .EINTR => "Interrupted system call"
  | .EIO => "Input/output error"
  | .EBADF => "Bad file descriptor"
  | .EAGAIN => "Resource temporarily unavailable"
  | .EACCES => "Permission denied"
  | .EEXIST => "File exists"
  | .EXDEV => "Invalid cross-device link"
  | .ENOTDIR => "Not a directory"
  | .EISDIR => "Is a directory"
  | .EINVAL => "Invalid argument"
  | .EMFILE => "Too many open files"
  | .ENOSPC => "No space left on device"
  | .ESPIPE => "Illegal seek"
  | .EROFS => "Read-only file system"
  | .EPIPE => "Broken pipe"
  | .ENAMETOOLONG => "File name too long"
  | .ENOTEMPTY => "Directory not empty"
  | .ELOOP => "Too many levels of symbolic links"
  | .ECONNREFUSED => "Connection refused"
  | .ETIMEDOUT => "Connection timed out"
  | .EPERM => "Operation not permitted"
  | .ENOTTY => "Inappropriate ioctl for device"
  | .ENXIO => "No such device or address"
  | .ERANGE => "Numerical result out of range"
  | .EOPNOTSUPP => "Operation not supported"
  | .ENOTCONN => "Transport endpoint is not connected"
  | .EISCONN => "Transport endpoint is already connected"
  | .ENOTSOCK => "Socket operation on non-socket"
  | .ESRCH => "No such process"
  | .ECHILD => "No child processes"
  | .ENOSYS => "Function not implemented"
  | .EADDRINUSE => "Address already in use"
  | .other n => "Unknown error " ++ toString n

private abbrev ProbeState := Option (Fd × (Nat × Bool))
private abbrev DirState := Option (Fd × List DirEntry)
private abbrev RuleState := Option (Fd × ReadProgress)

-- A streaming prefix check, not a read of the whole file. The Bool in the
-- state distinguishes a short last read from EOF without any file content.
private def probeFd (fd : Fd) (limit : Nat) :
    PosixMachine CoreCaps (Nat × Bool) (Ret (Option Bool)) :=
  ⟨(limit,false), fun (left, got) => do
    let eof := Ret.ok (if got then some false else none)
    if left == 0 then return .inr eof
    let count := min left 32768
    match ← FreeSys.call (PolyOp.observe (.stream fd count none)).toSys hIo with
    | .ok bs =>
      if bs.size == 0 then return .inr eof
      if bs.size > count then return .inr (.err .EIO)
      if bs.data.any (· ≤ 8) then return .inr (.ok (some true))
      return .inl (left - bs.size, true)
    | .err .EINTR => return .inl (left, got)
    | .err e => return .inr (.err e)
    | .wouldBlock w => return .inr (.wouldBlock w)⟩

private def openRead (p : String) : Fs (Ret Fd) := do
  match ← FreeSys.call (PolyOp.acquire (.openFile none (b p) {nonblock := true, cloexec := true} 0)).toSys hFs with
  | .err e => return .err e
  | .wouldBlock why => return .wouldBlock why
  | .ok fd =>
    -- Recheck the opened object, not another lookup of its name.
    let info ← FreeSys.call (PolyOp.getAttr (.stat (.fd fd))).toSys hIo
    match info with
    | .ok st => if st.kind == .regular then return .ok fd
    | _ => pure ()
    let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
    return match info with
      | .err e => .err e
      | .wouldBlock why => .wouldBlock why
      | .ok st => .err (if st.kind == .directory then .EISDIR else .EINVAL)

private def probe (p : String) (limit : Nat) : PosixMachine CoreCaps ProbeState (Ret (Option Bool)) :=
  FsLib.withFd hIo (openRead p) (fun fd => probeFd fd limit)

private def ruleFile (p : String) : PosixMachine CoreCaps RuleState (Ret Bytes) :=
  FsLib.withFd hIo (openRead p) (fun fd => (readAll hIo { fd }).map Prod.fst)

private structure Node where
  path : String
  key : Phys
  branch : List DirId := []
  scope : Scope := {}

private inductive Job where
  | start
  | root (path : String)
  | child (parent : Node) (dent : DirEntry)
  | seek (n : Node) (st : StatObs) (dir : String) (up : Nat) (visited : List DirId)
  | visit (n : Node) (st : StatObs)
  | rules (n : Node) (p : String) (below : List String) (thenVisit : Option StatObs) (s : RuleState)
  | listing (n : Node) (s : DirState)
  | probing (n : Node) (limit : Nat) (s : ProbeState)

private structure WalkState where
  work : List Job
  cwd : Phys := []
  seen : Std.HashSet Phys := {}
  pathsRev : List String := []
  notesRev : List (Bool × String) := []
  rootErrorsRev : List (Bool × String) := []

private def WalkState.push (w : WalkState) (j : Job) : WalkState :=
  { w with work := j :: w.work }

private def WalkState.note (w : WalkState) (line : String) : WalkState :=
  { w with notesRev := (false,line) :: w.notesRev }

private def WalkState.skip (w : WalkState) (o : Opts) (label path : String) : WalkState :=
  if o.skipped || o.verbose then w.note (label ++ quotePath path ++ "\n") else w

private def WalkState.failure (w : WalkState) (e : Errno) (p : String) (root := false) : WalkState :=
  let msg := (true, "Error: " ++ osMessage e ++ " (os error " ++ toString e.code ++ ") @ " ++ p ++ "\n")
  -- Failed explicit roots give two reports, also when no skip reporting was requested.
  if root then {w with rootErrorsRev := msg :: msg :: w.rootErrorsRev}
  else {w with notesRev := msg :: w.notesRev}

private def WalkState.accept (w : WalkState) (n : Node) : WalkState :=
  {w with seen := w.seen.insert n.key, pathsRev := n.path :: w.pathsRev}

private def startRoot (cwd : Phys) (o : Opts) (w : WalkState) (p : String) : Fs WalkState := do
  match ← stat p true with
  | .err .EINTR => return w.push (.root p)
  | .err e => return w.failure e p true
  | .wouldBlock _ => return w.failure .EAGAIN p true
  | .ok st =>
    let dir := st.kind == .directory
    if !dir && st.kind != .regular then return w
    let key ← physical cwd (b p)
    let n : Node := { path := if dir then dirSpelling p else p, key }
    if o.skipGitignore && o.parentIgnore then
      if dir then return w.push (.seek n st (join n.path "..") 1 [identityOf st])
      if let some parent := parent? p then return w.push (.seek n st parent 0 [])
    return w.push (.visit n st)

private def checkChild (o : Opts) (w : WalkState) (d : Node) (name : String) (raw : Bytes)
    (path : String) (link : Bool) (st : StatObs) : Fs WalkState := do
  let dir := st.kind == .directory
  if o.skipVcs && dir && vcsDir name then
    return w.skip o "Skip (vcs file)  : " path
  let sc := d.scope.child name
  if sc.ignored dir then return w.skip o "Skip (.gitignore): " path
  if dir && (!o.recursive || d.branch.contains (identityOf st)) then return w
  if !dir && st.kind != .regular then return w
  let key ← if link then physical d.key raw else pure (raw :: d.key)
  return w.push (.visit ⟨path, key, d.branch, sc⟩ st)

private def startChild (o : Opts) (w : WalkState) (d : Node) (ent : DirEntry) : Fs WalkState := do
  let raw := ent.name
  if raw.isEmpty || raw == [46] || raw == [46,46] || raw.contains 0 || raw.contains 47 then return w
  -- WalkResult has String paths. Never substitute a different, lossy name in a file operation.
  let some name := String.fromUTF8? raw.toByteArray | return w
  let p := join d.path name
  let retry := w.push (.child d ent)
  match ← stat p false with
  | .err .EINTR => return retry
  | .err e => return w.failure e p
  | .wouldBlock _ => return w.failure .EAGAIN p
  | .ok lst =>
    if lst.kind != .symlink then return ← checkChild o w d name raw p false lst
    if !o.symlink || !o.recursive then return w
    match ← stat p true with
    | .ok st => checkChild o w d name raw p true st
    | .err .ENOENT | .err .ENOTDIR | .err .ELOOP => return w
    | .err .EINTR => return retry
    | .err e => return w.failure e p
    | .wouldBlock _ => return w.failure .EAGAIN p

private def seekParent (o : Opts) (w : WalkState) (n : Node) (st : StatObs)
    (dir : String) (up : Nat) (visited : List DirId) : Fs WalkState := do
  let finish := w.push (.visit n st)
  let retry := w.push (.seek n st dir up visited)
  match ← stat dir true with
  | .err .EINTR => return retry
  | .ok parent =>
    let id := identityOf parent
    if parent.kind != .directory || visited.contains id then return finish
    let file := join dir ".gitignore"
    match ← stat file o.symlink with
    | .err .EINTR => return retry
    | .ok ig =>
      if ig.kind == .regular then
        let found := w.note ("Found .gitignore at the parent directory: " ++ quotePath dir ++ "\n\n")
        if st.kind == .directory then
          let below := (n.key.take up).map fun name => (String.fromUTF8? name.toByteArray).getD "�"
          return found.push (.rules n file below (some st) none)
        return found.push (.visit n st)
    | _ => pure ()
    return w.push (.seek n st (join dir "..") (up+1) (id :: visited))
  | _ => return finish

private def visit (o : Opts) (w : WalkState) (n : Node) (st : StatObs) : Fs WalkState := do
  if st.kind == .directory then
    let d := {n with branch := identityOf st :: n.branch}
    if o.skipGitignore then
      let file := join d.path ".gitignore"
      match ← stat file o.symlink with
      | .ok attr =>
        if attr.kind == .regular then return w.push (.rules d file [] none none)
      | .err .EINTR => return w.push (.visit n st)
      | _ => pure ()
    return w.push (.listing d none)
  if st.kind != .regular || st.size == 0 || w.seen.contains n.key then return w
  if o.binary || o.binCheckBytes == 0 then return w.accept n
  return w.push (.probing n (min st.size o.binCheckBytes) none)

private def drive {S A : Type} (m : PosixMachine CoreCaps S A) (s : S)
    (more : S → WalkState) (done_ : A → WalkState) : Fs WalkState := do
  return match ← m.step s with | .inl t => more t | .inr a => done_ a

private def stepJob (o : Opts) (w : WalkState) : Job → Fs WalkState
  | .start => do
    let roots := if o.paths.isEmpty then ["."] else o.paths
    return {w with cwd := ← cwdParts, work := roots.map Job.root}
  | .root path => startRoot w.cwd o w path
  | .child d ent => startChild o w d ent
  | .seek n st p up seen => seekParent o w n st p up seen
  | .visit n st => visit o w n st
  | .rules n p below thenVisit s =>
    let resume := fun s' => w.push (.rules n p below thenVisit s')
    let next := fun (w' : WalkState) (n' : Node) => w'.push (match thenVisit with
      | some st => .visit n' st
      | none => .listing n' none)
    drive (ruleFile p) s resume fun
      | .ok bytes => next w {n with scope := ⟨loadRules bytes, below⟩}
      | .err .EINTR => resume none
      | .err e => next (w.failure e p) n
      | .wouldBlock _ => next (w.failure .EAGAIN p) n
  | .listing d s =>
    let resume := fun s' => w.push (.listing d s')
    drive (FsLib.readDir hIo hFs (b d.path)) s resume fun
      | .ok es => {w with work := es.map (Job.child d) ++ w.work}
      | .err .EINTR => resume none
      | .err e => w.failure e d.path
      | .wouldBlock _ => w.failure .EAGAIN d.path
  | .probing n limit s =>
    let resume := fun s' => w.push (.probing n limit s')
    drive (probe n.path limit) s resume fun
      | .ok none => w
      | .ok (some false) => w.accept n
      | .ok (some true) =>
        let w := {w with seen := w.seen.insert n.key}
        w.skip o "Skip (binary)    : " n.path
      | .err .EINTR => resume none
      | .err e => w.failure e n.path
      | .wouldBlock _ => w.failure .EAGAIN n.path

private def traverse (o : Opts) : PosixMachine CoreCaps WalkState WalkResult :=
  ⟨{ work := [.start] }, fun w => match w.work with
    | [] => pure (.inr ⟨w.pathsRev.reverse, w.notesRev.reverse ++ w.rootErrorsRev.reverse⟩)
    | j :: rest => do return .inl (← stepJob o {w with work := rest} j)⟩

/-- Read-only, depth-first discovery. Display paths retain the first spelling
    encountered; paths from subsequent aliases do not replace them. -/
def find (o : Amber.Types.Opts) := traverse o

end Amber.Walk

import Fine.Script
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
namespace Fine.Subst
open Fine.Script LojitaCtx.Posix

private inductive Piece where
  | text (s : String)
  | capture (inner : String)
  deriving Repr

private inductive Quote where
  | plain | single | double | comment
  deriving BEq

private inductive Delim where
  | root | paren | arith | tick
  deriving BEq

private structure Lex where
  delim : Delim := .root
  quote : Quote := .plain
  atWordStart : Bool := true
  arithmetic : Bool := false
  inBody : Bool := false

private structure Scanner where
  here : Lex := {}
  stack : List Lex := []
  buf : String := ""
  rev : List Piece := []

private def Scanner.flush (s : Scanner) : List Piece :=
  if s.buf.isEmpty then s.rev else .text s.buf :: s.rev

private def Scanner.put (s : Scanner) (c : Char) : Scanner := { s with buf := s.buf.push c }

private def Scanner.quoted (s : Scanner) (q : Quote) (c : Char) : Scanner :=
  { s.put c with here := { s.here with quote := q, atWordStart := false } }

-- A worker receives a whole command, not captures precomputed in its parent's
-- context. Thus nested openings still balance, but only the outer command splits
-- the surrounding text into pieces. Arithmetic is a delimiter, not a capture.
private def Scanner.enter (s : Scanner) (d : Delim) (spelling : String)
    (isCommand wordAfter arithmetic : Bool) : Scanner :=
  let hole := isCommand && !s.here.inBody
  { here := { delim := d, inBody := isCommand || s.here.inBody, arithmetic }
    stack := { s.here with atWordStart := wordAfter } :: s.stack
    rev := if hole then s.flush else s.rev
    buf := if hole then "" else s.buf ++ spelling }

private def Scanner.leave (s : Scanner) (spelling : String) : Except String Scanner :=
  match s.stack with
  | [] => .error "command substitution: unexpected closing delimiter"
  | outer :: stack =>
    if s.here.inBody && !outer.inBody then
      .ok { here := outer, stack, rev := .capture s.buf :: s.rev, buf := "" }
    else
      .ok { s with here := outer, stack, buf := s.buf ++ spelling }

-- Remove exactly one level of legacy backquote escapes for the *current*
-- worker. Nested backquoted text inside a dollar-paren body travels verbatim.
private def Scanner.tickEscape (s : Scanner) (c : Char) : Scanner :=
  match s.stack with
  | outer :: _ =>
    if outer.inBody then (s.put '\\').put c
    else if c == '\n' then s
    else if c == '$' || c == '`' || c == '\\' || (outer.quote == .double && c == '"') then s.put c
    else (s.put '\\').put c
  | [] => (s.put '\\').put c

private def wordBreak (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == ';' || c == '|' || c == '&' ||
  c == '<' || c == '>' || c == '(' || c == ')'

private def Scanner.finish (s : Scanner) : Except String (List Piece) :=
  match s.here.delim, s.here.quote with
  | .tick, _ => .error "command substitution: unclosed backquote"
  | .paren, _ => .error "command substitution: expected ')'"
  | .arith, _ => .error "arithmetic expansion: expected '))'"
  | .root, .single => .error "unterminated single quote"
  | .root, .double => .error "unterminated double quote"
  | .root, _ => .ok s.flush.reverse

-- Consume input structurally. Quote and comment state is local to each frame:
-- e.g. a ')' in double quotes is data, but $(...) inside those same quotes
-- starts a fresh command-lexing frame and restores the quotes on return.
private def scan (s : Scanner) (xs : List Char) : Except String (List Piece) :=
  match xs, s.here.delim, s.here.quote with
  | [], _, _ => s.finish
  | '\\' :: c :: cs, .tick, _ => scan (s.tickEscape c) cs
  | '`' :: cs, .tick, _ => do scan (← s.leave "`") cs
  | c :: cs, .tick, _ => scan (s.put c) cs
  | '\n' :: cs, _, .comment =>
    scan { s.put '\n' with here := { s.here with quote := .plain, atWordStart := true } } cs
  | c :: cs, _, .comment => scan (s.put c) cs
  | '\'' :: cs, _, .single => scan (s.quoted .plain '\'') cs
  | c :: cs, _, .single => scan (s.put c) cs
  | '\\' :: c :: cs, _, _ =>
    scan { buf := (s.buf.push '\\').push c, rev := s.rev, stack := s.stack
           here := { s.here with atWordStart := s.here.atWordStart && c == '\n' } } cs
  | ['\\'], _, _ => .error "unfinished backslash escape"
  | '"' :: cs, _, q => scan (s.quoted (if q == .double then .plain else .double) '"') cs
  | '\'' :: cs, _, .plain => scan (s.quoted .single '\'') cs
  | '$' :: '(' :: '(' :: cs, _, _ => scan (s.enter .arith "$((" false false true) cs
  | '$' :: '(' :: cs, _, _ => scan (s.enter .paren "$(" true false false) cs
  | '`' :: cs, _, _ => scan (s.enter .tick "`" true false false) cs
  | ')' :: ')' :: cs, .arith, .plain => do scan (← s.leave "))") cs
  | ')' :: cs, .paren, .plain => do scan (← s.leave ")") cs
  | '(' :: cs, d, .plain =>
    if d == .root then scan { s.put '(' with here := { s.here with atWordStart := true } } cs
    else scan (s.enter .paren "(" false true s.here.arithmetic) cs
  | '#' :: cs, _, .plain =>
    let q := if s.here.atWordStart && !s.here.arithmetic then Quote.comment else Quote.plain
    scan (s.quoted q '#') cs
  | c :: cs, _, q =>
    scan { s.put c with here := { s.here with atWordStart := q == .plain && wordBreak c } } cs
termination_by structural xs

private abbrev M := ExceptT String (FreeSys CoreCaps)
private abbrev ExecEnv := List (Bytes × Bytes)

private def hIo : .fdIoCap ∈ CoreCaps := .head _
private def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
private def hClock : .clockCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
private def hProc : .procCap ∈ CoreCaps :=
  .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

private def bytes (s : String) : Bytes := s.toUTF8.data.toList

-- execve environment names need not be shell identifiers: in particular "?"
-- and positional parameters may be keys. First binding wins. Do not forward a
-- caller-provided worker marker, duplicate entries, or unrepresentable names.
private def encodeVars (env : Env) (seen : List String) (rev : ExecEnv) : Except String ExecEnv :=
  match env with
  | [] => .ok rev.reverse
  | (k, v) :: rest =>
    if k.isEmpty || k.contains '=' || k.contains '\x00' || seen.contains k then
      encodeVars rest seen rev
    else if v.contains '\x00' then .error "command substitution: environment value contains NUL"
    else encodeVars rest (k :: seen) ((bytes k, bytes v) :: rev)

private def workerEnv (env : Env) : Except String ExecEnv :=
  encodeVars env ["FINE_INTERNAL"] [(bytes "FINE_INTERNAL", bytes "worker")]

private def fromRet (op : String) : Ret α → Except String α
  | .ok x => .ok x
  | .err e => .error ("command substitution: " ++ op ++ ": " ++ reprStr e)
  | .wouldBlock _ => .error ("command substitution: " ++ op ++ " would block")

-- Bounded even for an oracle returning only EINTR. Never retry close.
private def onIntr (req : FreeSys CoreCaps (Ret α)) : Nat → FreeSys CoreCaps (Ret α)
  | 0 => req
  | n + 1 => do
    match ← req with
    | .err .EINTR => onIntr req n
    | r => return r

private def checked (op : String) (req : FreeSys CoreCaps (Ret α)) (retries := 8) : M α :=
  ExceptT.mk do return fromRet op (← onIntr req retries)

-- Exactly one release even on a failing use. A cleanup error is reported if
-- the use itself succeeded. No retry: on Linux close can release on error.
private def withOwned (fd : Fd) (use : M α) : M α :=
  ExceptT.mk do
    let res ← use.run
    let r ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
    return res.bind fun a => (fromRet "close" r).map fun _ => a

-- Every successful non-final step accounts for at least one byte. Hence the
-- initial size itself bounds the number of successful reads, even with only
-- one-byte replies. Offset and remaining count advance by the actual size.
private def collect (label : String) (read : Nat → Nat → M ByteArray)
    (add : α → ByteArray → α) (fuel off left : Nat) (acc : α) : M α := do
  if left == 0 then return acc
  match fuel with
  | 0 => throw ("command substitution: " ++ label ++ " made insufficient progress")
  | n + 1 =>
    let want := min left 65536
    let bs ← read off want
    if bs.isEmpty then throw ("command substitution: unexpected EOF in " ++ label)
    if bs.size > want then throw ("command substitution: oversized reply in " ++ label)
    collect label read add n (off + bs.size) (left - bs.size) (add acc bs)
termination_by structural fuel

private def randomPath : M Bytes := do
  let nonce ← collect "entropy"
    (fun _ n => checked "getrandom" (FreeSys.call (PolyOp.observe (.entropy n)).toSys hClock))
    (· ++ ·) 16 0 16 ByteArray.empty
  let path := nonce.foldl (fun (s : String) b =>
    (s.push (b.toNat / 16).digitChar).push (b.toNat % 16).digitChar) "/tmp/fine-subst-"
  return bytes path

private def openTemp : Nat → M (Bytes × Fd)
  | 0 => throw "command substitution: could not allocate a unique capture file"
  | attempts + 1 => do
    let path ← randomPath
    let flags : OpenFlags := { access := .readWrite, create := true, excl := true,
                               cloexec := true, nofollow := true }
    let r ← liftM (onIntr (FreeSys.call (PolyOp.acquire (.openFile none path flags 0o600)).toSys hFs) 8)
    match r with
    | .err .EEXIST => openTemp attempts
    | _ =>
      match fromRet "create temporary file" r with
      | .error msg => throw msg
      | .ok fd => return (path, fd)

-- Decode only once, since a valid UTF-8 character can straddle two preads.
-- Keep tracks the last non-LF byte after NUL filtering, not the last LF run
-- of the most recent read.
private structure Output where
  data : ByteArray := .empty
  keep : Nat := 0

private def Output.add (out : Output) (chunk : ByteArray) : Output :=
  chunk.foldl (fun (o : Output) b =>
    if b == 0 then o else
    let data := o.data.push b
    { data, keep := if b == 10 then o.keep else data.size }) out

private def readOutput (fd : Fd) : M String := do
  let st ← checked "fstat" (FreeSys.call (PolyOp.getAttr (.stat (.fd fd))).toSys hIo)
  let out ← collect "pread" (fun off n =>
    checked "pread" (FreeSys.call (PolyOp.observe (.stream fd n (some off))).toSys hIo))
    Output.add st.size 0 st.size {}
  match String.fromUTF8? (out.data.extract 0 out.keep) with
  | none => throw "command substitution: output is not valid UTF-8"
  | some s => return s

private def runChild (env : ExecEnv) (inner : String) (fd : Fd) : M String := do
  let spec : SpawnSpec := {
    program := bytes "/proc/self/exe"
    argv := [bytes "executable", bytes "--internal-command", bytes inner]
    envOverride := some env
    cwd := none
    fdMap := [(fd, 1)]
    newProcessGroup := false }
  let cfd ← checked "spawn worker" (FreeSys.call (PolyOp.acquire (.spawnChild spec)).toSys hProc) 0
  withOwned cfd do
    let done ← checked "wait for worker" (FreeSys.call (PolyOp.observe (.childReap cfd false)).toSys hProc)
    if done.isNone then throw "command substitution: blocking wait did not reap worker"
  -- A nonzero exit is still a completed command; its stdout is still data.
  readOutput fd

private def capture (env : ExecEnv) (inner : String) : M String := do
  let (path, fd) ← openTemp 4
  withOwned fd do
    let _ ← checked "unlink temporary file" (FreeSys.call (PolyOp.mutate (.graph (.unlink none path false))).toSys hFs)
    if fd == 1 then
      -- If stdout was closed, open can allocate slot 1. Avoid a dup2(1,1)
      -- that would leave the close-on-exec bit set on the worker's stdout.
      let cp ← checked "duplicate capture fd" (FreeSys.call (PolyOp.acquire (.dupFrom fd 3 true)).toSys hIo)
      withOwned cp (runChild env inner cp)
    else runChild env inner fd

-- Names end with a nondigit, so different indices cannot match at the same
-- source position. There are at most source.utf8ByteSize + env.length blocked
-- candidates. Checking the original source protects even *unbound* references.
private def fresh (source : String) (env : Env) (i : Nat) : Nat → Except String (String × Nat)
  | 0 => .error "command substitution: no unused binding name"
  | tries + 1 =>
    let name := "__FINE_SUBST_" ++ toString i ++ "_"
    if source.contains name || env.any (fun p => p.1 == name) then fresh source env (i + 1) tries
    else .ok (name, i + 1)

private def takeResult (r : Except String α) : M α := ExceptT.mk (pure r)

private def render (childEnv : ExecEnv) (source : String) (env : Env)
    (i : Nat) (acc : String) : List Piece → M (Env × String)
  | [] => return (env, acc)
  | .text s :: more => render childEnv source env i (acc ++ s) more
  | .capture inner :: more => do
    let (key, next) ← takeResult (fresh source env i (source.utf8ByteSize + env.length + 1))
    let value ← capture childEnv inner
    render childEnv source ((key, value) :: env) next (acc ++ "${" ++ key ++ "}") more

private def expandM (env : Env) (command : String) : M (Env × String) := do
  let plan ← takeResult (scan {} command.toList)
  if !(plan.any fun | .capture _ => true | _ => false) then return (env, command)
  if plan.any fun | .capture s => s.contains '\x00' | _ => false then
    throw "command substitution: worker script contains NUL"
  let childEnv ← takeResult (workerEnv env)
  render childEnv command env 0 "" plan

/-- Rewrite command substitutions to fresh variable references, returning their
    values as bindings for the ordinary quote-aware word expander. No captured
    output is ever passed back to the command scanner as source. -/
def expand (env : Fine.Script.Env) (command : String) : FreeSys CoreCaps (Except String (Env × String)) :=
  (expandM env command).run

end Fine.Subst

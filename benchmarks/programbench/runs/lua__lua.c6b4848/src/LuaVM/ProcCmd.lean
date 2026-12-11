import LuaVM.Types
namespace LuaVM.ProcCmd

inductive Redir where
  | file (fd : Nat) (append : Bool) (path : String)
  | copy (fd fromFd : Nat)
  deriving Repr, BEq

structure Plan where
  argv : List String
  redirects : List Redir
  candidates : List String
  deriving Repr, BEq

private inductive Tok where
  | word (s : String)
  | file (fd : Nat) (append : Bool)
  | copy (fd fromFd : Nat)

private inductive Quote where | bare | single | doubleQ

private structure Word where
  rev : List Char := []
  active : Bool := false
  literal : Bool := true

private def pushChar (w : Word) (c : Char) := {w with rev := c :: w.rev, active := true}
private def quoted (w : Word) := {w with active := true, literal := false}
private def finish (w : Word) (ts : List Tok) :=
  if w.active then Tok.word (String.ofList w.rev.reverse) :: ts else ts

private def redirect (w : Word) (ts : List Tok) (input append : Bool) (copy : Option Nat) :
    Except String (List Tok) := do
  let fd? := if w.active && w.literal then (String.ofList w.rev.reverse).toNat? else none
  let fd := fd?.getD (if input then 0 else 1)
  if (input && fd != 0) || (!input && fd != 1 && fd != 2) then throw "unsupported file descriptor"
  let ts := if fd?.isSome then ts else finish w ts
  return (match copy with | none => Tok.file fd append | some src => Tok.copy fd src) :: ts

private def sep (c : Char) := c == ' ' || c == '\t'
private def boundary (cs : List Char) :=
  match cs with | [] => true | c :: _ => sep c || c == '>' || c == '<'

private def scan (q : Quote) (w : Word) (ts : List Tok) (cs : List Char) : Except String (List Tok) :=
  match q, cs with
  | .bare, [] => .ok (finish w ts).reverse
  | _, [] => .error "unterminated quote"
  | .single, '\'' :: tail => scan .bare w ts tail
  | .single, c :: tail => scan .single (pushChar w c) ts tail
  | .doubleQ, '"' :: tail => scan .bare w ts tail
  | .doubleQ, '\\' :: c :: tail =>
    let next := if ['"', '\\', '$', '\x60'].contains c then pushChar w c
      else if c == '\n' then w else pushChar (pushChar w '\\') c
    scan .doubleQ next ts tail
  | .doubleQ, '$' :: _ | .doubleQ, '\x60' :: _ => .error "expansion is not supported"
  | .doubleQ, c :: tail => scan .doubleQ (pushChar w c) ts tail
  | .bare, '\'' :: tail => scan .single (quoted w) ts tail
  | .bare, '"' :: tail => scan .doubleQ (quoted w) ts tail
  | .bare, ['\\'] => .error "incomplete escape"
  | .bare, '\\' :: '\n' :: tail => scan .bare w ts tail
  | .bare, '\\' :: c :: tail => scan .bare (pushChar (quoted w) c) ts tail
  | .bare, '>' :: '&' :: src :: tail => do
    if (src != '1' && src != '2') || !boundary tail then throw "unsupported descriptor duplication"
    let next ← redirect w ts false false (some (if src == '1' then 1 else 2))
    scan .bare {} next tail
  | .bare, '>' :: '>' :: tail => do
    let next ← redirect w ts false true none
    scan .bare {} next tail
  | .bare, '>' :: tail => do
    let next ← redirect w ts false false none
    scan .bare {} next tail
  | .bare, '<' :: tail => do
    let next ← redirect w ts true false none
    scan .bare {} next tail
  | .bare, c :: tail =>
    if sep c then scan .bare {} (finish w ts) tail
    else if ['\n','\r',';','|','&','(',')','$','\x60','*','?','[','~','#'].contains c then
      .error "unsupported shell syntax"
    else scan .bare (pushChar w c) ts tail

private def collect (args : List String) (rs : List Redir) :
    List Tok → Except String (List String × List Redir)
  | [] => .ok (args.reverse,rs.reverse)
  | .word s :: tail => collect (s :: args) rs tail
  | .copy fd src :: tail => collect args (.copy fd src :: rs) tail
  | .file fd a :: .word path :: tail =>
    if path.isEmpty then .error "empty redirection path" else collect args (.file fd a path :: rs) tail
  | .file .. :: _ => .error "missing redirection path"

def parse (cmd : String) : Except String (List String × List Redir) := do
  if cmd.utf8ByteSize > 65536 || cmd.toList.any (fun c => c.toNat == 0 || c.toNat > 255) then throw "invalid command string"
  let ts ← scan .bare {} [] cmd.toList
  let (args,rs) ← collect [] [] ts
  if args.isEmpty then throw "missing command"
  if args.length > 256 || rs.length > 8 then throw "command is too large"
  return (args,rs)

-- Do not search CWD or user-controlled PATH entries, launch interpreters,
-- or accept programs such as an environment wrapper that dispatch another command.
def utilities : List String :=
  ["echo","printf","true","false","pwd","cat","wc","head","tail","tr","ls","uname",
   "basename","dirname","cut","uniq","cmp","test","sleep","grep","sort"]

-- Permit sort's common ordering flags and operands, not options that name a
-- helper program or a separate output file. After --, all words are operands.
private def sortArgs : List String → Bool
  | [] | "--" :: _ => true
  | a :: rest =>
    (a == "-" || !a.startsWith "-" ||
      ((a.drop 1).toString.toList.all (fun c => "bdfghiMnrRsVuVz".toList.contains c))) &&
      sortArgs rest

private def systemDir (p : String) := p == "/bin" || p == "/usr/bin"

def plan (cmd : String) (env : List (String × String)) : Except (Nat × String) Plan := do
  let (args,rs) ← (parse cmd).mapError (fun e => (2,e))
  let prog := args.headD ""
  let base := (prog.splitOn "/").getLast?.getD ""
  if !utilities.contains base then throw (127, "command not available")
  if base == "sort" && !sortArgs (args.drop 1) then throw (2, "unsupported sort option")
  let paths := if prog.toList.contains '/' then
      if prog == "/bin/" ++ base || prog == "/usr/bin/" ++ base then [prog] else []
    else
      let path := ((env.find? (fun e => e.1 == "PATH")).map Prod.snd).getD "/usr/bin:/bin"
      ((path.splitOn ":").filter systemDir).eraseDups.map fun d => d ++ "/" ++ base
  if paths.isEmpty then throw (127, "command not in the system search path")
  return {argv := args, redirects := rs, candidates := paths}

def writtenPaths (p : Plan) : List String :=
  p.redirects.filterMap fun
    | .file fd _ path => if fd == 0 then none else some path
    | .copy .. => none

end LuaVM.ProcCmd

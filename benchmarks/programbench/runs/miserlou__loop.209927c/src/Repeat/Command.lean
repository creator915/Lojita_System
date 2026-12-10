import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Posix.Errno
import Repeat.Host
import Repeat.Types
namespace Repeat.Command
open LojitaCtx.Posix Repeat.Host Repeat.Types

structure Hooks where
  parse : String → Except String Cmd
  prepared : String → Except String Cmd
  expand : Env → Nat → String → List String
  builtin : List String → Option (Nat × ByteArray × String)
  start : List String → Env → String → Fd → Fd → Fd → List (Nat × Fd) → Sys (Except Nat Fd)
  wait : Fd → Sys Nat
  checked : Env → Nat → String → Except String (List String)
  scalar : Env → Nat → String → Except String String
  fullWord : Env → Nat → String → Except String (List String × String × Env)

structure Files where
  fin : Fd
  fout : Fd
  ferr : Fd
  more : List (Nat × Fd) := []
  deriving Inhabited

def Files.get (fds : Files) : Nat → Option Fd
  | 0 => some fds.fin
  | 1 => some fds.fout
  | 2 => some fds.ferr
  | k => (fds.more.find? fun p => p.1 == k).map Prod.snd

def Files.set (fds : Files) (n fd : Nat) : Files := match n with
  | 0 => {fds with fin := fd}
  | 1 => {fds with fout := fd}
  | 2 => {fds with ferr := fd}
  | k => {fds with more := (k,fd) :: fds.more.filter (fun kv => kv.1 != k)}

structure Frame where
  vars : Env
  exports : List String
  dir : String
  files : Files
  name : String := "sh"
  args : List String := []
  procId : Nat := 1
  status : Nat := 0
  flags : String := ""
  guarded : Nat := 0
  lastSub : Option Nat := none
  exited : Bool := false
  returned : Bool := false
  loopDepth : Nat := 0
  jump : Nat := 0
  continuing : Bool := false
  functions : List (String × Cmd) := []

def Frame.environment (s : Frame) : Env := s.vars.filter (fun kv => s.exports.contains kv.1)

def Frame.wordsEnv (s : Frame) : Env :=
  [("-",s.flags),("0",s.name),("#",toString s.args.length),("@",String.intercalate " " s.args),
   ("*",String.intercalate " " s.args),("$",toString s.procId),("?",toString s.status)] ++
  (s.args.zipIdx.map fun (a,i) => (toString (i+1),a)) ++ s.vars

def validName (s : String) : Bool := match s.toList with
  | [] => false
  | c :: cs => (c.isAlpha || c == '_') && cs.all (fun a => a == '_' || a.isAlphanum)

def assignment? (s : String) : Option (String × String) := match s.splitOn "=" with
  | k :: a :: as => if validName k then some (k,String.intercalate "=" (a::as)) else none
  | _ => none

def withAssigns (s : Frame) (a : Env) (exported : Bool) : Frame :=
  a.foldl (fun st (k,v) => {st with vars := setVar st.vars k v, exports :=
    if exported && !st.exports.contains k then k :: st.exports else st.exports}) s

def normPath (p : String) : String :=
  let els := (p.splitOn "/").foldl (fun (l : List String) a =>
    if a == "." || a.isEmpty then l else if a == ".." then l.drop 1 else a :: l) []
  "/" ++ String.intercalate "/" els.reverse

private def dirEnts (fd : Fd) : Nat → List String → Sys (List String)
  | 0, names => pure names
  | n+1, names => do
    let .ok es ← FreeSys.call (PolyOp.observe (.dirEntries fd 1024)).toSys hFs | return names
    if es.isEmpty then return names
    else dirEnts fd n (es.foldl (fun acc e => decode e.name :: acc) names)

private def members (dir : String) : Sys (List String) := do
  let .ok fd ← openPath dir {directory := true} | return []
  let r ← dirEnts fd 65536 []
  release fd
  return r

private def classHit (c : Char) : List Char → Bool
  | lo::'-'::hi::rest => (lo ≤ c && c ≤ hi) || classHit c rest
  | x::rest => c == x || classHit c rest
  | [] => false

def globMatch (pat name : String) : Bool := Id.run do
  let txt := name.toList.toArray
  let n := txt.size
  let base := List.replicate n false ++ [true]
  -- Each row records which text suffixes match the suffix of the pattern.
  let rec rows : List Char → List Bool
    | [] => base
    | '*'::cs =>
      let tail := rows cs
      (tail.foldr (fun x (acc : List Bool) => (x || acc.headD false)::acc) [])
    | '['::cs =>
      let cls := cs.takeWhile (· != ']')
      match cs.dropWhile (· != ']') with
      | [] =>
        let p := (rows cs).toArray
        (List.range n).map (fun i => txt[i]! == '[' && p[i+1]!) ++ [false]
      | _::rest =>
        let p := (rows (cs.drop (cls.length + 1))).toArray
        let neg := cls.head? == some '!' || cls.head? == some '^'
        let set := if neg then cls.drop 1 else cls
        (List.range n).map (fun i => (classHit txt[i]! set != neg) && p[i+1]!) ++ [false]
    | x::cs =>
      let p := (rows cs).toArray
      (List.range n).map (fun i => (x == '?' || x == txt[i]!) && p[i+1]!) ++ [false]
  termination_by chars => chars.length
  decreasing_by all_goals simp_all <;> omega
  return (rows pat.toList).headD false

private def wild (s : String) : Bool := s.contains '*' || s.contains '[' || s.contains '?'

private def walkGlob (cwd : String) : List String → String → Sys (List String)
  | [], p => do
    let r ← FreeSys.call (PolyOp.getAttr (.stat (.atPath none (bytes (absolute cwd p)) false))).toSys hFs
    return match r with | .ok _ => [p] | _ => []
  | seg :: ss, path => do
    let joinP := fun (x : String) => if path.isEmpty then x
      else if path.endsWith "/" then path ++ x else path ++ "/" ++ x
    if !wild seg then walkGlob cwd ss (joinP seg)
    else
      let ns ← members (if path.isEmpty then cwd else absolute cwd path)
      let hits := ns.filter (fun x => (!x.startsWith "." || seg.startsWith ".") &&
          x != "." && x != ".." && globMatch seg x)
      return (← hits.mapM (fun x => walkGlob cwd ss (joinP x))).flatten

private def unquotedWild : List Char → Option Char → Bool
  | [], _ => false
  | '\\' :: _ :: cs, none => unquotedWild cs none
  | '\\' :: _ :: cs, some '"' => unquotedWild cs (some '"')
  | c::cs, none =>
    if c == '\'' || c == '"' then unquotedWild cs (some c)
    else wild (String.singleton c) || c == '$' || unquotedWild cs none
  | c::cs, some q => unquotedWild cs (if c == q then none else some q)

private def expandFields (s : Frame) (w : String) (vals : List String) : Sys (List String) := do
  if w == "\"$@\"" || w == "\"${@}\"" then return s.args
  if s.flags.contains 'f' || !unquotedWild w.toList none then return vals
  return (← vals.mapM fun v => do
    if !wild v then return [v]
    let abs := v.startsWith "/"
    let hits ← walkGlob s.dir ((v.splitOn "/").drop (if abs then 1 else 0)) (if abs then "/" else "")
    return if hits.isEmpty then [v] else hits.mergeSort (· ≤ ·)).flatten

def expandArg (h : Hooks) (s : Frame) (w : String) : Sys (List String) :=
  expandFields s w (h.expand s.wordsEnv s.status w)

def expandCommand (h : Hooks) (s : Frame) (words : List String) : Sys (Except String (Frame × Env × List String)) := do
  let (assigns,rest) := words.span (fun x => (assignment? x).isSome)
  -- Expand arguments in their caller's environment. Prefix assignments apply
  -- only after these expansions and are evaluated one by one, left to right.
  let mut fr := s
  let mut revArgs := []
  for w in rest do
    match h.fullWord fr.wordsEnv fr.status w with
    | .error e => return .error e
    | .ok (ws,_,effects) =>
      let vals ← expandFields fr w ws
      fr := withAssigns fr effects false
      revArgs := vals.reverseAux revArgs
  let mut pairs := []
  let mut temp := fr
  for a in assigns do
    if let some (k,w) := assignment? a then
      match h.fullWord temp.wordsEnv temp.status w with
      | .error e => return .error e
      | .ok (_,v,effects) =>
        fr := withAssigns fr effects false
        temp := withAssigns (withAssigns temp effects false) [(k,v)] false
        pairs := (k,v) :: pairs
  return .ok (fr,pairs.reverse,revArgs.reverse)

def closeMany (fds : List Fd) : Sys Unit := fds.forM release

def redirs (h : Hooks) (s : Frame) :
    List Redir → Files → List Fd → Sys (Option (Files × List Fd))
  | [], fds, own => pure (some (fds,own))
  | r :: rs, fds, own => do
    let name := (h.scalar s.wordsEnv s.status r.arg).toOption.getD ""
    let readMode := r.op.startsWith "<"
    if r.op == "<<" || r.op == "<<-" then
      let some fd ← privateFile | closeMany own; return none
      put fd name
      rewindFd fd
      redirs h s rs (fds.set r.fd fd) (fd::own)
    else if (r.op == ">&" || r.op == "<&") && name != "-" then
      if let some fd := name.toNat?.bind fds.get then
        redirs h s rs (fds.set r.fd fd) own
      else
        put fds.ferr ("sh: 1: " ++ name ++ ": Bad file descriptor\n")
        closeMany own
        return none
    else
      let path := if (r.op == ">&" || r.op == "<&") && name == "-" then "/dev/null"
        else absolute s.dir name
      let fl : OpenFlags := if r.op == "<>" then {access := .readWrite,create := true}
        else if readMode then {} else {access := .writeOnly,create := true,append := r.op == ">>",trunc := r.op != ">>",excl := s.flags.contains 'C' && r.op == ">"}
      match ← openPath path fl with
      | .ok fd => redirs h s rs (fds.set r.fd fd) (fd::own)
      | other =>
        let why := match other with
          | .err .EISDIR => "Is a directory"
          | .err .EACCES | .err .EPERM => "Permission denied"
          | .err .ENOTDIR => "Not a directory"
          | _ => if readMode then "No such file" else "Directory nonexistent"
        put fds.ferr ("sh: 1: cannot " ++ (if readMode then "open " else "create ") ++ name ++ ": " ++ why ++ "\n")
        closeMany own
        return none

end Repeat.Command

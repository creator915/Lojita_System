import Dupl.Types
import Dupl.Cli
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Posix.Program
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
namespace Dupl.Posix

open Dupl.Types Dupl.Cli LojitaCtx.Posix LojitaCtx.Io

abbrev M := PosixMachine CoreCaps
abbrev F := FreeSys CoreCaps
def hIo : .fdIoCap ∈ CoreCaps := .head _
def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hClock : .clockCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
def bytes (s : String) : Bytes := s.toUTF8.data.toList
def str (b : Bytes) : String := (String.fromUTF8? b.toByteArray).getD "�"

def liftM {A : Type} (p : F A) : M Unit A := PosixMachine.ofFree p
def ret {A : Type} (a : A) : M Unit A := liftM (pure a)
def writeBytes (fd : Nat) (b : ByteArray) :=
  (writeAll hIo { fd, remaining := b.data.toList }).map (fun _ => ())
def writeString (fd : Nat) (s : String) := writeBytes fd s.toUTF8

-- Save the downstream transition function when crossing a machine boundary:
-- parsing a file or rendering a report is performed once, not once per I/O round.
abbrev Cont (S A : Type) := S × (S → F (S ⊕ A))
def saveM {S A : Type} (m : M S A) : Cont S A := ⟨m.init, m.step⟩

def follow {S T A B : Type} (m : M S A) (k : A → M T B) : M (S ⊕ Cont T B) B :=
  ⟨.inl m.init, fun
    | .inl s => (m.step s).bind fun
      | .inl n => pure (.inl (.inl n))
      | .inr a => pure (.inl (.inr (saveM (k a))))
    | .inr (t,step) => (step t).bind fun
      | .inl n => pure (.inl (.inr (n,step)))
      | .inr b => pure (.inr b)⟩

def repeatM {S X A : Type} (x : X) (body : X → M S (X ⊕ A)) : M (Cont S (X ⊕ A)) A :=
  ⟨saveM (body x), fun (s,step) => (step s).bind fun
    | .inl t => pure (.inl (t,step))
    | .inr (.inl y) => pure (.inl (saveM (body y)))
    | .inr (.inr a) => pure (.inr a)⟩

def choose {S T A : Type} (sel : M S A ⊕ M T A) : M (S ⊕ T) A := match sel with
  | .inl m => ⟨.inl m.init, fun
    | .inl s => (m.step s).bind fun | .inl t => pure (.inl (.inl t)) | .inr a => pure (.inr a)
    | .inr _ => pure (.inl (.inl m.init))⟩
  | .inr m => ⟨.inr m.init, fun
    | .inr s => (m.step s).bind fun | .inl t => pure (.inl (.inr t)) | .inr a => pure (.inr a)
    | .inl _ => pure (.inl (.inr m.init))⟩

def args : M Unit (List String) := liftM do
  match ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv with
  | .ok xs => return xs.map str
  | _ => return []

def pad (n : Nat) : String := (if n < 10 then "0" else "") ++ toString n

-- Convert days since 1970-01-01 to Gregorian civil time by decomposing March-based
-- four-hundred-year eras. All offsets here are after the Unix epoch.
def timestamp (ns : Nat) : String :=
  let secs := ns / 1000000000
  let z := secs / 86400 + 719468
  let era := z / 146097
  let doe := z % 146097
  let yoe := (doe - doe/1460 + doe/36524 - doe/146096) / 365
  let doy := doe - (365*yoe + yoe/4 - yoe/100)
  let mp := (5*doy+2)/153
  let d := doy - (153*mp+2)/5 + 1
  let m := if mp < 10 then mp+3 else mp-9
  let y := yoe + 400*era + (if m <= 2 then 1 else 0)
  toString y ++ "/" ++ pad m ++ "/" ++ pad d ++ " " ++
    pad (secs / 3600 % 24) ++ ":" ++ pad (secs / 60 % 60) ++ ":" ++ pad (secs % 60)

def clock : M Unit Nat := liftM do
  match ← FreeSys.call (PolyOp.getAttr (.clock true)).toSys hClock with
  | .ok ns => return ns
  | _ => return 0

def logBytes (msg : Bytes) := follow clock fun ns =>
  writeBytes 2 (((bytes (timestamp ns ++ " ")) ++ msg ++ [10]).toByteArray)

def logLine (msg : String) := logBytes (bytes msg)

def errText : Errno → String
  | .ENOENT => "no such file or directory"
  | .ENOTDIR => "not a directory"
  | .EISDIR => "is a directory"
  | .ELOOP => "too many levels of symbolic links"
  | .ENAMETOOLONG => "file name too long"
  | .EPERM => "operation not permitted"
  | .EACCES => "permission denied"
  | .EINVAL => "invalid argument"
  | .EMFILE => "too many open files"
  | .EAGAIN => "resource temporarily unavailable"
  | .EINTR => "interrupted system call"
  | .EIO => "input/output error"
  | .EBADF => "bad file descriptor"
  | .ENXIO => "no such device or address"
  | other => "errno " ++ toString other.code

def pathErr (op path : String) (e : Errno) := op ++ " " ++ path ++ ": " ++ errText e

def cleanPath (p : String) : String := Id.run do
  let absolute := p.startsWith "/"
  let mut st : List String := []
  for part in p.splitOn "/" do
    if part.isEmpty || part == "." then continue
    if part == ".." then
      match st with
      | prev::rest =>
        if prev != ".." then st := rest; continue
      | [] => pure ()
      if absolute then continue
    st := part :: st
  let tail := String.intercalate "/" st.reverse
  return if absolute then "/" ++ tail else if tail.isEmpty then "." else tail

structure Walk where
  todo : List (String × Bool)
  acc : List String

def listPaths (roots : List String) (vendor : Bool) :=
  let roots := if roots.isEmpty then ["."] else roots
  repeatM (A := Except String (List String)) (Walk.mk (roots.map (fun s => (s,true))) []) fun w =>
    match w.todo with
    | [] => choose (.inl (ret (.inr (.ok w.acc.reverse))))
    | (p,explicit)::todo => choose <| .inr <|
      follow (liftM (FreeSys.call (PolyOp.getAttr (.stat (.atPath none (bytes p) false))).toSys hFs)) fun
      | .ok st =>
        if st.kind == .directory then
          let dir := cleanPath p
          if !vendor && (dir.splitOn "/").contains "vendor" then
            choose (.inl (ret (.inl ⟨todo,w.acc⟩)))
          else choose <| .inr <|
            (FsLib.readDir hIo hFs (bytes p)).map fun
              | .ok ents =>
                let next := (ents.map (fun e => str e.name)).mergeSort
                let pref := if dir == "." then "" else if dir == "/" then "/" else dir ++ "/"
                .inl ⟨(next.map (fun n => (pref ++ n,false))) ++ todo,w.acc⟩
              | .err e => .inr (.error (pathErr "open" p e))
              | .wouldBlock _ => .inr (.error (pathErr "open" p .EAGAIN))
        else
          let paths := if explicit || p.endsWith ".go" then p::w.acc else w.acc
          choose (.inl (ret (.inl ⟨todo,paths⟩)))
      | .err e => choose (.inl (ret (.inr (.error (pathErr "lstat" p e)))))
      | .wouldBlock _ => choose (.inl (ret (.inr (.error (pathErr "lstat" p .EAGAIN)))))

private def stripDot : Bytes → Bytes
  | 46 :: 47 :: rest => rest
  | other => other

def stdinNames (b : Bytes) : List Bytes := Id.run do
  let mut out := []
  let mut len := 0
  let mut rev := []
  for c in b do
    if c == 10 then
      let trimmed := if rev.head? == some 13 then rev.tail else rev
      out := stripDot trimmed.reverse :: out
      rev := []
      len := 0
    else
      len := len+1
      if len >= 65536 then return out.reverse
      rev := c :: rev
  if len > 0 then
    let trimmed := if rev.head? == some 13 then rev.tail else rev
    out := stripDot trimmed.reverse :: out
  return out.reverse

def findFiles (o : Options) :=
  if o.files then choose <| .inl <|
    (readAll hIo { fd := 0 }).map fun (r,_) =>
      match r with | .ok b => .ok (stdinNames b) | _ => .ok []
  else choose (.inr ((listPaths o.paths o.vendor).map (fun res => res.map (·.map bytes))))

abbrev FileTable := Array (Source × Node)

def readSources (paths : List Bytes) (parser : Source → Except String Node) :=
  repeatM (A := FileTable) (paths,(#[] : FileTable)) fun (ps,acc) =>
    match ps with
    | [] => choose (.inl (ret (.inr acc)))
    | p::more => choose <| .inr <|
      let readPath := if p.contains 0 then choose (.inl (ret (.err .EINVAL : Ret Bytes)))
                      else choose (.inr (FsLib.readFileAll hIo hFs p))
      follow readPath fun res =>
        let entry : Except Bytes (Source × Node) := match res with
          | .ok b =>
            let src : Source := ⟨str p,b.toByteArray⟩
            match parser src with
            | .ok n => .ok (src,n)
            | .error e => .error (bytes e)
          | .err e => .error (bytes (if e == .EISDIR || e == .EIO then "read " else "open ") ++ p ++ bytes (": " ++ errText e))
          | .wouldBlock _ => .error (bytes "read " ++ p ++ bytes (": " ++ errText .EAGAIN))
        match entry with
        | .error e => choose (.inr ((logBytes e).map (fun _ => .inl (more,acc))))
        | .ok f => choose (.inl (ret (.inl (more,acc.push f))))

end Dupl.Posix

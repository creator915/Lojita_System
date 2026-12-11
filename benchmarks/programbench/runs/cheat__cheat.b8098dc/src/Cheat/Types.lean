import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import LojitaCtx.Oracle.PosixFunctor
namespace Cheat.Types
open LojitaCtx.Oracle LojitaCtx.Posix LojitaCtx.Io

abbrev Act := FreeSys CoreCaps
def hIo : .fdIoCap ∈ CoreCaps := .head _
def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hTty : .ttyCap ∈ CoreCaps := .tail _ (.tail _ (.head _))
def hNet : .netCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.head _)))
def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
def hProc : .procCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
-- POSIX filenames and sheet contents are byte streams. Keep invalid UTF-8
-- round-trippable while giving ordinary text to the parser and renderer.
private def mark : Char := Char.ofNat 0xF0100
private def special (c : Char) := c.toNat >= 0xF0000 && c.toNat <= 0xF0100
private def byteDecode : Nat → Bytes → List Char → String
  | 0, _, acc | _, [], acc => String.ofList acc.reverse
  | n+1, b :: bs, acc => Id.run do
    if b.toNat < 128 then return byteDecode n bs (Char.ofNat b.toNat :: acc)
    let len := if b.toNat < 194 then 1 else if b.toNat <= 223 then 2 else if b.toNat <= 239 then 3 else if b.toNat <= 244 then 4 else 1
    if let some s := String.fromUTF8? ((b::bs).take len).toByteArray then
      if let [c] := s.toList then
        return byteDecode n (bs.drop (len-1)) (c :: (if special c then mark::acc else acc))
    return byteDecode n bs (Char.ofNat (0xF0000+b.toNat) :: acc)
private def byteEncode : List Char → ByteArray → ByteArray
  | [], acc => acc
  | c :: rest, acc =>
    if c == mark then match rest with
      | [] => acc ++ (String.singleton c).toUTF8
      | d :: ds => byteEncode ds (acc ++ (String.singleton d).toUTF8)
    else if special c then byteEncode rest (acc.push (UInt8.ofNat (c.toNat - 0xF0000)))
    else byteEncode rest (acc ++ (String.singleton c).toUTF8)
def bytes (s : String) : Bytes :=
  if s.any special then (byteEncode s.toList ByteArray.empty).data.toList else s.toUTF8.data.toList
def str (b : Bytes) : String :=
  match String.fromUTF8? b.toByteArray with
  | some s => if s.any special then String.ofList (s.toList.flatMap (fun c => if special c then [mark,c] else [c])) else s
  | none => byteDecode b.length b []
abbrev Env := List (String × String)
def envVal (env : Env) (key : String) := ((env.find? fun p => p.1 == key).map Prod.snd).getD ""
def trim (s : String) := s.trimAscii.toString
def wordSpace (c : Char) : Bool :=
  let n := c.toNat
  (9 ≤ n && n ≤ 13) || n == 32 || n == 0x85 || n == 0xa0 || n == 0x1680 ||
  (0x2000 ≤ n && n ≤ 0x200a) || n == 0x2028 || n == 0x2029 || n == 0x202f ||
  n == 0x205f || n == 0x3000

-- Like whitespace fields, not shell syntax: quote characters are ordinary
-- characters, and the sheet path is appended afterwards as exactly one argv.
def commandWords (s : String) : List String :=
  ((String.ofList (s.toList.map fun c => if wordSpace c then ' ' else c)).splitOn " ").filter (!·.isEmpty)

def trimGoSpace (s : String) := String.ofList (((s.toList.dropWhile wordSpace).reverse.dropWhile wordSpace).reverse)
def joinPath (dir name : String) : String :=
  if name.isEmpty then dir else if dir.isEmpty then name else if dir.endsWith "/" then dir ++ name else dir ++ "/" ++ name
def cleanPath (p : String) : String := Id.run do
  let abs := p.startsWith "/"
  let mut rev : List String := []
  for seg in p.splitOn "/" do
    if seg == "" || seg == "." then continue
    if seg == ".." then
      match rev with
      | x::xs => if x != ".." then rev := xs else rev := ".."::rev
      | [] => if !abs then rev := [".."]
    else rev := seg :: rev
  let tail := "/".intercalate rev.reverse
  return if abs then "/" ++ tail else if tail.isEmpty then "." else tail

structure PathSpec where
  name : String := ""
  path : String := ""
  tags : List String := []
  readonly : Bool := false
  deriving Repr, Inhabited
structure Config where
  file : String := ""
  paths : List PathSpec := []
  editor : String := ""
  pager : String := ""
  style : String := ""
  formatter : String := ""
  colorize : Bool := false
  deriving Repr, Inhabited
structure Sheet where
  title : String := ""
  file : String := ""
  origin : PathSpec := {}
  tags : List String := []
  syntaxName : String := ""
  body : String := ""
  raw : String := ""
  deriving Repr, Inhabited
structure Opts where
  all : Bool := false
  brief : Bool := false
  colorize : Bool := false
  conf : Bool := false
  dirs : Bool := false
  help : Bool := false
  initFlag : Bool := false
  list : Bool := false
  regex : Bool := false
  tags : Bool := false
  update : Bool := false
  version : Bool := false
  completion : String := ""
  edit : String := ""
  path : String := ""
  rm : String := ""
  search : String := ""
  tag : String := ""
  args : List String := []
  deriving Repr, Inhabited
structure Reply where
  out : String := ""
  err : String := ""
  code : UInt32 := 0
  deriving Repr, Inhabited
def failMsg (msg : String) (code : UInt32 := 1) : Reply := { err := msg ++ "\n", code }
def okMsg (msg : String) : Reply := { out := msg }

def runRounds {S A : Type} (m : PosixMachine CoreCaps S A) (fallback : A) : Nat → S → Act A
  | 0, _ => pure fallback
  | n+1, s => do
    match ← m.step s with
    | .inr a => pure a
    | .inl s' => runRounds m fallback n s'
def runRet {S A : Type} (m : PosixMachine CoreCaps S (Ret A)) : Act (Ret A) :=
  runRounds m (.err .EIO) 1073741824 m.init
def readFile (p : String) : Act (Ret Bytes) := runRet (FsLib.readFileAll hIo hFs (bytes p))
def readDir (p : String) : Act (Ret (List DirEntry)) := runRet (FsLib.readDir hIo hFs (bytes p))
def writeFile (p : String) (data : Bytes) (mode : Nat := 0o666) : Act (Ret Unit) :=
  runRet (FsLib.writeFileTrunc hIo hFs (bytes p) data mode)
def mkdirAll (p : String) (mode : Nat := 0o777) : Act (Ret Unit) := runRet (FsLib.mkdirP hFs (bytes p) mode)
def statPath (p : String) (follow : Bool := true) : Act (Ret StatObs) :=
  FreeSys.call (PolyOp.getAttr (.stat (.atPath none (bytes p) follow))).toSys hFs
def putText (fd : Fd) (s : String) : Act Unit := do
  let _ ← runRet ((writeAll hIo {fd, remaining := bytes s}).map Prod.fst)
  pure ()
def errText : Errno → String
  | .ENOENT => "no such file or directory"
  | .EACCES => "permission denied"
  | .EISDIR => "is a directory"
  | .ENOTDIR => "not a directory"
  | .EEXIST => "file exists"
  | .EROFS => "read-only file system"
  | .ELOOP => "too many levels of symbolic links"
  | _ => "input/output error"

end Cheat.Types

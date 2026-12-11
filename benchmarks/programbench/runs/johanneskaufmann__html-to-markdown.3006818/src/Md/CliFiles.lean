import Md.CliArgs
import Md.CliGlob
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Utf8
import Md.NameHash
import Std.Data.HashSet
namespace Md.CliFiles
open LojitaCtx.Posix Md.CliArgs Md.CliGlob

abbrev Sys (α : Type) := FreeSys CoreCaps α

def hIo : .fdIoCap ∈ CoreCaps := .head _
def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hTty : .ttyCap ∈ CoreCaps := .tail _ (.tail _ (.head _))
def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

def bytes (s : String) : Bytes := s.toUTF8.data.toList

def decode (bs : Bytes) : String :=
  match String.fromUTF8? bs.toByteArray with
  | some s => s
  | none => LojitaCtx.Utf8.decodeLossy bs

/-- The shared converter consumes scalar text. Most HTML is UTF-8 and can
    go through unchanged. For malformed input, carry each non-decodable
    byte as a private-use scalar and quote literal appearances of those
    scalars. This lets preserved text round-trip without losing byte values. -/
private def byteTag (n : Nat) : Char := Char.ofNat (0xf0000 + n)
private def escapeTag := Char.ofNat 0xf0100
private def isByteTag (n : Nat) := 0xf0080 ≤ n && n < 0xf0100

private def pushScalar (acc : List Char) (n : Nat) : List Char :=
  let c := Char.ofNat n
  if isByteTag n || c == escapeTag then c :: escapeTag :: acc else c :: acc

private def cont (b : UInt8) := 0x80 ≤ b && b < 0xc0

private def tagInvalid (acc : List Char) : List UInt8 → List Char
  | [] => acc.reverse
  | x::xs =>
    let b := x.toNat
    let bad := fun _ : Unit => tagInvalid (byteTag b :: acc) xs
    if b < 128 then tagInvalid (Char.ofNat b :: acc) xs
    else if 0xc2 ≤ b && b < 0xe0 then
      match xs with
      | y::ys => if cont y then tagInvalid (pushScalar acc ((b%32)*64 + y.toNat%64)) ys else bad ()
      | _ => bad ()
    else if 0xe0 ≤ b && b < 0xf0 then
      match xs with
      | y::z::ys =>
        let n := (b%16)*4096 + (y.toNat%64)*64 + z.toNat%64
        if cont y && cont z && n ≥ 2048 && (n < 0xd800 || n ≥ 0xe000) then tagInvalid (pushScalar acc n) ys
        else bad ()
      | _ => bad ()
    else if 0xf0 ≤ b && b ≤ 0xf4 then
      match xs with
      | y::z::t::ys =>
        let n := (b%8)*262144 + (y.toNat%64)*4096 + (z.toNat%64)*64 + t.toNat%64
        if cont y && cont z && cont t && n ≥ 65536 && n < 0x110000 then tagInvalid (pushScalar acc n) ys
        else bad ()
      | _ => bad ()
    else bad ()
  termination_by structural bs => bs

def documentText (ba : ByteArray) : String × Bool :=
  match String.fromUTF8? ba with
  | some s => (s,false)
  | none => (String.ofList (tagInvalid [] ba.data.toList),true)

private def hexVal (c : Char) : Nat :=
  if c.isDigit then c.toNat - 48 else
    let v := c.toLower.toNat
    if 97 ≤ v && v ≤ 102 then v-87 else 16

private def pctByte (x y : Char) := hexVal x * 16 + hexVal y

private def digitHex (n : Nat) := Char.ofNat (if n < 10 then 48 + n else 55 + n)

/-- URL renderers can have percent-encoded a marker's four UTF-8 bytes. -/
private def uriTag? : List Char → Option (Nat × List Char)
  | '%' :: a :: b :: '%' :: c :: d :: '%' :: e :: f :: '%' :: g :: h :: xs =>
    let hi := pctByte e f
    let lo := pctByte g h
    if [a,b,c,d,e,f,g,h].all (fun x => hexVal x < 16) &&
        pctByte a b == 0xf3 && pctByte c d == 0xb0 && (hi == 0x82 || hi == 0x83 || hi == 0x84) &&
        lo ≥ 0x80 && lo < 0xc0 then
      let n := (hi - 0x80) * 64 + (lo - 0x80)
      if n ≤ 256 then some (n,xs) else none
    else none
  | _ => none

private def zchar (acc : List UInt8) (c : Char) := (String.utf8EncodeChar c).reverse ++ acc

private def fromTags (acc : List UInt8) (esc : Bool) : List Char → List UInt8
  | [] => if esc then (zchar acc escapeTag).reverse else acc.reverse
  | x :: xs =>
    if esc then
      let start := if isByteTag x.toNat || x == escapeTag then acc else zchar acc escapeTag
      fromTags (zchar start x) false xs
    else if x == escapeTag then fromTags acc true xs
    else if isByteTag x.toNat then fromTags (UInt8.ofNat (x.toNat-0xf0000) :: acc) false xs
    else fromTags (zchar acc x) false xs

private def restoreUrls (acc : List Char) (skip : Nat) : List Char → List Char
  | [] => acc.reverse
  | x :: xs =>
    if skip > 0 then restoreUrls acc (skip-1) xs
    else match uriTag? (x :: xs) with
      | some (n,after) =>
        if n < 256 then restoreUrls (digitHex (n%16) :: digitHex (n/16) :: '%' :: acc) 11 xs
        else if (uriTag? after).isSome then restoreUrls ((after.take 12).reverse ++ acc) 23 xs
        else restoreUrls (x::acc) 0 xs
      | none => restoreUrls (x::acc) 0 xs

def markdownBytes (tagged : Bool) (s : String) (source : String := "") : Bytes :=
  if !tagged then bytes s else
    let rewriteUrls := (s.contains "%F3" || s.contains "%f3") && !(source.toLower.contains "%f3%b0%")
    let cs := if rewriteUrls then restoreUrls [] 0 s.toList else s.toList
    fromTags [] false cs

def errnoText : Errno → String
  | .ENOENT => "no such file or directory"
  | .EINTR => "interrupted system call"
  | .EIO => "input/output error"
  | .EBADF => "bad file descriptor"
  | .EAGAIN => "resource temporarily unavailable"
  | .EACCES => "permission denied"
  | .EPERM => "operation not permitted"
  | .EEXIST => "file exists"
  | .EXDEV => "invalid cross-device link"
  | .ENOTDIR => "not a directory"
  | .EISDIR => "is a directory"
  | .EINVAL => "invalid argument"
  | .EMFILE => "too many open files"
  | .ENOSPC => "no space left on device"
  | .ESPIPE => "illegal seek"
  | .EROFS => "read-only file system"
  | .EPIPE => "broken pipe"
  | .ENAMETOOLONG => "file name too long"
  | .ENOTEMPTY => "directory not empty"
  | .ELOOP => "too many levels of symbolic links"
  | .ENXIO => "no such device or address"
  | .ENOSYS => "function not implemented"
  | .EOPNOTSUPP => "operation not supported"
  | e => "errno " ++ toString e.code

def pathError (op path : String) (e : Errno) : Issue :=
  ⟨op ++ " " ++ path ++ ": " ++ errnoText e, ""⟩

def pathStat (s : String) (follow := true) : Sys (Ret StatObs) :=
  FreeSys.call (PolyOp.getAttr (.stat (.atPath none (bytes s) follow))).toSys hFs

def noMatches (input : String) : Sys Issue := do
  if let .ok st ← pathStat input then
    if st.kind == .directory then return ⟨"input path " ++ quoted input ++ " is a directory, not a file",globHint⟩
  return ⟨"no files found matching pattern " ++ quoted input, globHint⟩

private def parentSpells : List String → List String
  | [] => []
  | x :: xs =>
    if x.isEmpty then parentSpells xs else
    let p := String.intercalate "/" xs.reverse
    if p.isEmpty then [] else p :: parentSpells xs

/-- Keep original directory spelling both when following symlinks and in
    diagnostics. Recheck a failed mkdir if another writer created the dir. -/
private def ensureDirs : List String → Sys (Except Issue Unit)
  | [] => return .ok ()
  | p :: ps => do
    if let .ok st ← pathStat p then
      if st.kind == .directory then return .ok ()
      return .error (pathError "mkdir" p .ENOTDIR)
    match ← ensureDirs ps with
    | .error e => return .error e
    | .ok _ =>
      let made ← FreeSys.call (PolyOp.mutate (.graph (.mkdir none (bytes p) 0o755))).toSys hFs
      match made with
      | .ok _ => return .ok ()
      | .err e =>
        if let .ok st ← pathStat p false then
          if st.kind == .directory then return .ok ()
        return .error (pathError "mkdir" p e)
      | .wouldBlock _ => return .error (pathError "mkdir" p .EAGAIN)

def fileDir (p : String) : String :=
  let d := String.intercalate "/" (p.splitOn "/").dropLast
  if d.isEmpty && p.startsWith "/" then "/" else clean d

structure Job where
  src : Option String
  dst : Option String
  deriving Inhabited

/-- Relatives are relative to the literal root of the expression, not to
    cwd or to the output directory. They determine both stems and hashes. -/
private def outputJobs (dir : String) (entries : List (Option String × String)) : List Job :=
  let result := entries.foldl (fun (acc : Std.HashSet String × List Job) (src, rel) =>
    let base := stem rel
    let name := if acc.1.contains base then
        base ++ "." ++ Md.NameHash.prefix10 rel ++ ".md"
      else base ++ ".md"
    let j : Job := ⟨src,some (join (clean dir) name)⟩
    (acc.1.insert base,j :: acc.2)) ({},[])
  result.2.reverse

def prepareJobs (f : Flags) (entries : List (Option String × String)) : Sys (Except Issue (List Job)) := do
  let many := entries.length > 1
  if f.output.isEmpty then
    if many then return .error ⟨"when processing multiple input files --output needs to be a directory",globHint⟩
    return .ok (entries.map fun (src,_) => ⟨src,none⟩)
  let dir := f.output.endsWith "/"
  let b := baseName f.output
  if !dir then
    if many then
      return .error ⟨"when processing multiple input files, --output " ++ quoted b ++ " must end with " ++ quoted (b ++ "/") ++ " to indicate a directory", ""⟩
    if let .ok st ← pathStat f.output then
      if st.kind == .directory then
        return .error ⟨"path " ++ quoted b ++ " exists and is a directory, did you mean " ++ quoted (b ++ "/") ++ "?",
          "The --output must end with \"/\" to indicate a directory"⟩
  let d := if dir then f.output else fileDir f.output
  match ← ensureDirs (d :: parentSpells (d.splitOn "/").reverse) with
  | .error e => return .error e
  | .ok _ => return .ok (if dir then outputJobs d entries else entries.map fun (src,_) => ⟨src,some f.output⟩)

def fileWriteError (f : Flags) (op path : String) (e : Errno) : Issue :=
  if e == .EEXIST then
    ⟨"output path " ++ quoted f.output ++ " already exists. Use --output-overwrite to replace existing files",""⟩
  else
    let before := if f.output.endsWith "/" then "error while writing the file into the directory: "
      else "error while writing the file: "
    ⟨before ++ (pathError op path e).msg, ""⟩

def noColor : Sys Bool := do
  let .ok true ← FreeSys.call (PolyOp.getAttr (.isatty 1)).toSys hTty | return true
  if let .ok env ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv then
    return env.any (fun (k,v) => (k == bytes "NO_COLOR" && !v.isEmpty) || (k == bytes "TERM" && v == bytes "dumb"))
  return false

end Md.CliFiles

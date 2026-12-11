import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Errno
namespace RunKit.Types

inductive Source where
  | stdin
  | code (s : String)
  | file (path : String)
  deriving Repr, Inhabited

structure Request where
  lang : Option String := none
  source : Source := .stdin
  noDetect : Bool := false
  forceStdin : Bool := false
  deriving Repr, Inhabited

inductive Action where
  | message (status : UInt32) (out err : String)
  | run (req : Request)
  deriving Repr, Inhabited

/-- Inherit stdin, replay the piped source itself, or supply EOF. -/
inductive StdinMode where
  | inheritFd
  | sourceText
  | empty
  deriving Repr, Inhabited

structure Cmd where
  /-- Ordered executable names (PATH lookup) or literal executable paths. -/
  programs : List String
  args : List String := []
  stdinMode : StdinMode := .inheritFd
  /-- Full stderr message used when no candidate can be started. -/
  missing : String := "Error: No such file or directory (os error 2)\n"
  /-- Optional explicit working directory; normally inherit the user's cwd. -/
  cwd : Option String := none
  env : List (String × String) := []
  deriving Repr, Inhabited

inductive FileIssue where
  | nonRegular (directory : Bool)
  | invalidText
  | syscall (e : LojitaCtx.Posix.Errno)
  deriving Repr, Inhabited

def FileIssue.reason (textRead : Bool) : FileIssue → String
  | .invalidText => "stream did not contain valid UTF-8"
  | .nonRegular isDir =>
    if textRead && isDir then "Is a directory (os error 21)"
    else "the source path is neither a regular file nor a symlink to a regular file"
  | .syscall e =>
    let desc := match e with
      | .ENOENT => "No such file or directory" | .ENOTDIR => "Not a directory"
      | .EISDIR => "Is a directory" | .EACCES => "Permission denied"
      | .EPERM => "Operation not permitted" | .ENAMETOOLONG => "File name too long"
      | .ELOOP => "Too many levels of symbolic links" | .EMFILE => "Too many open files"
      | _ => "Input/output error"
    desc ++ " (os error " ++ toString e.code ++ ")"

structure Context where
  lang : String
  source : Source
  /-- Source contents for code, piped stdin, or a readable text file. -/
  text : String
  /-- None when the input file does not exist or cannot be read. -/
  fileData : Option LojitaCtx.Posix.Bytes := none
  fileIssue : Option FileIssue := none
  /-- Private per-invocation scratch directory (absolute). -/
  tempDir : String
  deriving Repr, Inhabited

structure Plan where
  /-- Temp files beneath tempDir, identified by their relative name. -/
  files : List (String × LojitaCtx.Posix.Bytes) := []
  /-- Ordered compile / run stages; stop on the first nonzero status. -/
  cmds : List Cmd := []
  /-- Short circuit and emit this stderr diagnostic before running any stage. -/
  error : Option String := none
  deriving Repr, Inhabited

def bytes (s : String) : LojitaCtx.Posix.Bytes := s.toUTF8.data.toList

/-- Text operands follow the Unicode White_Space property (not just ASCII space).
    Script bytes themselves are never trimmed when handed to an interpreter. -/
def textSpace (c : Char) : Bool :=
  let n := c.toNat
  (9 ≤ n && n ≤ 13) || n == 32 || n == 0x85 || n == 0xA0 || n == 0x1680 ||
  (0x2000 ≤ n && n ≤ 0x200A) || n == 0x2028 || n == 0x2029 || n == 0x202F ||
  n == 0x205F || n == 0x3000

def trimName (s : String) : String :=
  String.ofList (((s.dropWhile textSpace).toString.toList.reverse.dropWhile textSpace).reverse)

end RunKit.Types

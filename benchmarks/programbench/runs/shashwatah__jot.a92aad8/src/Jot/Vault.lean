import Jot.Types
import Jot.Fs
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.PolyOp
namespace Jot.Vault
open Jot.Types Jot.Fs LojitaCtx.Posix

private def listing (s : JState) (locations : Bool) : Reply :=
  let rows := s.vaults.map fun (name, root) =>
    (if locations then blue name ++ "\t" ++ root else blue name) ++ "\n"
  { out := String.join rows }

private def enter (s : JState) (name : String) : JState × Reply :=
  match root? s name with
  | none => (s, failure ("vault " ++ name ++ " doesn't exist"))
  | some _ =>
    -- Use the exact registry key, never interpret the argument as a path.
    ({s with current := name, rel := ""}, msg ("entered vault " ++ blue name))

private def validName (name : String) : Bool :=
  !name.toList.any (fun c => "/\\:%*?\"<>|".contains c || c == '\x00')

private def missingPath : Reply := failure "couldn't find the path specified"

private def occupied (name : String) : Reply :=
  failure ("a folder named " ++ name ++ " already exists in this location")

private def osFailure (e : Errno) : Reply :=
  let description := match e with
    | .ENOTDIR => "Not a directory"
    | .EACCES => "Permission denied"
    | .EPERM => "Operation not permitted"
    | .EROFS => "Read-only file system"
    | .ENOSPC => "No space left on device"
    | .ENAMETOOLONG => "File name too long"
    | .ELOOP => "Too many levels of symbolic links"
    | .EINTR => "Interrupted system call"
    | .EAGAIN => "Resource temporarily unavailable"
    | .EINVAL => "Invalid argument"
    | .EIO => "Input/output error"
    | _ => "Unknown error " ++ toString e.code
  failure ("undefined error: " ++ description ++ " (os error " ++ toString e.code ++ ")")

private def create (s : JState) (name location : String) : Act (JState × Reply) := letI := actMonad; do
  if !location.startsWith "/" then
    return (s, failure "specified path isn't absolute")
  if location.contains '\x00' then return (s, missingPath)
  -- Follow the parent (a symlink to a directory is a valid location).
  let some parent ← info? location | return (s, missingPath)
  if !validName name then return (s, failure "invalid name")
  if name.isEmpty then return (s, occupied name)
  if parent.kind != .directory then return (s, osFailure .ENOTDIR)
  if name == "." || name == ".." then return (s, occupied name)
  if (root? s name).isSome then return (s, failure ("vault " ++ name ++ " already exists"))

  let root := joinPath location name
  -- A single mkdir is also the collision check. In particular, a dangling
  -- symlink at the destination occupies the name; never follow or replace it.
  match ← call (.mutate (.graph (.mkdir none (bytes root) 0o777))) hFs with
  | .ok () =>
    let root ← resolvedDir root
    return ({s with vaults := s.vaults ++ [(name, root)]}, msg ("vault " ++ blue name ++ " created"))
  | .err .EEXIST => return (s, occupied name)
  | .err .ENOENT => return (s, missingPath)
  | .err e => return (s, osFailure e)
  | .wouldBlock _ => return (s, osFailure .EAGAIN)

def run (s : JState) (c : Cmd) : Act (JState × Reply) := letI := actMonad; do
  match c.name, c.args with
  | "vault", [] => return (s, listing s c.locations)
  | "vault", [_, ""] =>
    return (s, { code := 2, err := "error: The argument '<vault location>' requires a value but none was supplied\n\nFor more information try --help\n" })
  | "vault", [name, location] => create s name location
  | "enter", [name] => return enter s name
  | _, _ => return (s, failure ("invalid arguments for " ++ c.name))

end Jot.Vault

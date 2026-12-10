import Argc.Front
import Argc.Actions
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Errno
namespace Argc.Store

open Argc.Actions Argc.Front LojitaCtx.Posix

def built (path content : String) (out : Option String) : Job :=
  match out with
  | none => output content
  | some target =>
    let bad := fun e => failure (cause ("Invalid output path '" ++ target ++ "'") (errDesc e))
    .ask (.stat target) fun st =>
      let dir := target.endsWith "/" || (match st with | .ok obs => obs.kind == .directory | _ => false)
      let dest := if dir then joinPath target (baseName path) else target
      .ask (.mkdirs (dirName dest)) fun
        | .ok _ => .ask (.save dest content 0o755) fun
          | .ok _ => .done 0
          | .err e => failure (cause ("Failed to write script to '" ++ dest ++ "'") (errDesc e))
          | _ => bad .EIO
        | .err e => bad (if e == .ENOTDIR then .EEXIST else e)
        | _ => bad .EIO

private def manFiles (dir : String) : List (String × String) → Job
  | [] => .done 0
  | (name,body) :: rest =>
    let path := joinPath dir name
    .ask (.save path body 0o644) fun
      | .ok _ => .ask (.display 1 ("saved " ++ path ++ "\n")) (fun _ => manFiles dir rest)
      | .err e => failure (cause ("Failed to write '" ++ path ++ "'") (errDesc e))
      | _ => failure ("Failed to write '" ++ path ++ "'")

def manPages (dir : String) (pages : List (String × String)) : Job :=
  let bad := fun reason => failure (cause "Invalid output dir" reason)
  if dir.isEmpty then manFiles dir pages else .ask (.stat dir) fun
    | .ok st => if st.kind == .directory then manFiles dir pages else bad "Not an directory"
    | _ => .ask (.mkdirs dir) fun
      | .ok _ => manFiles dir pages
      | .err e => bad (errDesc e)
      | _ => bad (errDesc .EIO)

end Argc.Store

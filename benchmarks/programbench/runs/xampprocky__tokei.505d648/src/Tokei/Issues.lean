import LojitaCtx.Posix.Errno
namespace Tokei.Issues
open LojitaCtx.Posix

def osError (e : Errno) : String :=
  let msg := match e with
    | .EACCES => "Permission denied"
    | .ENOENT => "No such file or directory"
    | .EINTR => "Interrupted system call"
    | .EPERM => "Operation not permitted"
    | .EISDIR => "Is a directory"
    | .ENOTDIR => "Not a directory"
    | .ELOOP => "Too many levels of symbolic links"
    | .EINVAL => "Invalid argument"
    | .EAGAIN => "Resource temporarily unavailable"
    | .EMFILE => "Too many open files"
    | .ENAMETOOLONG => "File name too long"
    | _ => "Input/output error"
  msg ++ " (os error " ++ toString e.code ++ ")"

private def shortPresent (c : Char) : List Char → Bool
  | [] => false
  | a :: tail => a == c || ("fvClhV".toList.contains a && shortPresent c tail)

def argPresent (short : Char) (long : String) : List String → Bool
  | [] => false
  | x :: xs =>
    if x == "--" then false else
    if x.startsWith "--" then x == "--" ++ long || x.startsWith ("--" ++ long ++ "=") || argPresent short long xs
    else (x.startsWith "-" && shortPresent short (x.toList.drop 1)) || argPresent short long xs

end Tokei.Issues

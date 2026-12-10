import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Errno
namespace Elfcat.Cli
open LojitaCtx.Posix

def usage : String := "Usage: elfcat <filename>\nWrites <filename>.html to CWD.\n"
def version : String := "elfcat 0.1.10\n"
def bytes (s : String) : Bytes := s.toUTF8.data.toList

inductive Request where
  | showText (s : String) (code : UInt32)
  | inspectFile (path : Bytes)
  deriving Inhabited

def parseArgs : List Bytes → Request
  | [arg] =>
    if arg == bytes "-h" || arg == bytes "--help" then .showText usage 0
    else if arg == bytes "-v" || arg == bytes "--version" then .showText version 0
    else .inspectFile arg
  | _ => .showText usage 1

def fileName (path : Bytes) : Bytes :=
  (path.reverse.takeWhile (· != 47)).reverse

def reportName (path : Bytes) : Bytes := fileName path ++ bytes ".html"

def displayPath (path : Bytes) : String :=
  (String.fromUTF8? path.toByteArray).getD (String.ofList (path.map fun b => Char.ofNat b.toNat))

private def errorText : Nat → String
  | 1 => "Operation not permitted"
  | 2 => "No such file or directory"
  | 3 => "No such process"
  | 4 => "Interrupted system call"
  | 5 => "Input/output error"
  | 6 => "No such device or address"
  | 7 => "Argument list too long"
  | 9 => "Bad file descriptor"
  | 10 => "No child processes"
  | 11 => "Resource temporarily unavailable"
  | 12 => "Cannot allocate memory"
  | 13 => "Permission denied"
  | 14 => "Bad address"
  | 16 => "Device or resource busy"
  | 17 => "File exists"
  | 18 => "Invalid cross-device link"
  | 19 => "No such device"
  | 20 => "Not a directory"
  | 21 => "Is a directory"
  | 22 => "Invalid argument"
  | 23 => "Too many open files in system"
  | 24 => "Too many open files"
  | 25 => "Inappropriate ioctl for device"
  | 26 => "Text file busy"
  | 27 => "File too large"
  | 28 => "No space left on device"
  | 29 => "Illegal seek"
  | 30 => "Read-only file system"
  | 31 => "Too many links"
  | 32 => "Broken pipe"
  | 34 => "Numerical result out of range"
  | 36 => "File name too long"
  | 38 => "Function not implemented"
  | 39 => "Directory not empty"
  | 40 => "Too many levels of symbolic links"
  | 75 => "Value too large for defined data type"
  | 95 => "Operation not supported"
  | 110 => "Connection timed out"
  | n => "Unknown error " ++ toString n

def osError (e : Errno) : String :=
  errorText e.code ++ " (os error " ++ toString e.code ++ ")"

def readError (path : Bytes) (e : Errno) : String :=
  "Failed to read file \"" ++ displayPath path ++ "\": " ++ osError e ++ "\n"

def writeError (e : Errno) : String := "Failed to write report: " ++ osError e ++ "\n"

def parseError (detail : String) : String := "Failed to parse ELF: " ++ detail ++ "\n"

end Elfcat.Cli

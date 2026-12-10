import Sloth.Types
import Sloth.ModelText
import Sloth.Mtl
import Sloth.Obj
import Sloth.Stl
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Io.BufferState
import LojitaCtx.Io.FsLib
namespace Sloth.Model

open Sloth.Types LojitaCtx.Posix LojitaCtx.Io

def hIo : .fdIoCap ∈ CoreCaps := .head _
def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)

def osMessage (e : Errno) : String :=
  let message := match e.code with
    | 1 => "Operation not permitted"
    | 2 => "No such file or directory"
    | 3 => "No such process"
    | 4 => "Interrupted system call"
    | 5 => "Input/output error"
    | 6 => "No such device or address"
    | 9 => "Bad file descriptor"
    | 10 => "No child processes"
    | 11 => "Resource temporarily unavailable"
    | 12 => "Cannot allocate memory"
    | 13 => "Permission denied"
    | 17 => "File exists"
    | 18 => "Invalid cross-device link"
    | 20 => "Not a directory"
    | 21 => "Is a directory"
    | 22 => "Invalid argument"
    | 23 => "Too many open files in system"
    | 24 => "Too many open files"
    | 25 => "Inappropriate ioctl for device"
    | 28 => "No space left on device"
    | 29 => "Illegal seek"
    | 30 => "Read-only file system"
    | 32 => "Broken pipe"
    | 34 => "Numerical result out of range"
    | 36 => "File name too long"
    | 38 => "Function not implemented"
    | 39 => "Directory not empty"
    | 40 => "Too many levels of symbolic links"
    | 88 => "Socket operation on non-socket"
    | 95 => "Operation not supported"
    | 98 => "Address already in use"
    | 106 => "Transport endpoint is already connected"
    | 107 => "Transport endpoint is not connected"
    | 110 => "Connection timed out"
    | 111 => "Connection refused"
    | n => "Unknown error " ++ toString n
  message ++ " (os error " ++ toString e.code ++ ")"

abbrev ReaderState := Option (Fd × ReadProgress)

inductive Purpose where
  | obj
  | stl
  | mtl (state : Obj.ObjState) (rest : List (Option String))

inductive LoadState where
  | start
  | read (path : String) (why : Purpose) (reader : ReaderState)

abbrev Round := Sum LoadState (Except Panic Mesh)

def continueObj (file : String) : Obj.ParseStep → Round
  | .done result => .inr result
  | .material name s rest => .inl (.read (ModelText.sibling file name) (.mtl s rest) none)

def finishMtl (file : String) (s : Obj.ObjState) (rest : List (Option String))
    (lib : Except String Mtl.Library) : Round :=
  continueObj file (Obj.resume file rest (Obj.acceptMtl s lib))

def readError (file : String) (why : Purpose) (opening : Bool) (e : Errno) : Round :=
  match why with
  | .obj => .inr (.error (Obj.fault file (if opening then "open file failed" else "read error")))
  | .stl =>
    let context := if opening then "STL load failed. " else "stl_io couldnt parse STL. "
    .inr (.error (ModelText.loadError file (context ++ osMessage e)))
  | .mtl s rest =>
    finishMtl file s rest (.error (if opening then "OpenFileFailed" else "ReadError"))

def onBytes (file : String) (why : Purpose) (bs : Bytes) : Round :=
  match why with
  | .obj => continueObj file (Obj.resume file (ModelText.linesOfBytes bs) {})
  | .mtl s rest => finishMtl file s rest (Mtl.parseLines (ModelText.linesOfBytes bs))
  | .stl =>
    match Stl.parse bs with
    | .ok mesh => .inr (.ok mesh)
    | .error msg => .inr (.error (ModelText.loadError file ("stl_io couldnt parse STL. " ++ msg)))

def load (file : String) : PosixMachine CoreCaps LoadState (Except Panic Mesh) :=
  ⟨.start, fun
    | .start =>
      pure <| match ModelText.extension file with
        | none => .inr (.error (ModelText.loadError file "couldn't determine filename extension. "))
        | some "obj" => .inl (.read file .obj none)
        | some "stl" => .inl (.read file .stl none)
        | some _ => .inr (.error (ModelText.loadError file "unknown filename extension. "))
    | .read path why reader => do
      match ← (FsLib.readFileAll hIo hFs path.toUTF8.data.toList).step reader with
      | .inl next => return .inl (.read path why next)
      | .inr (.ok bs) => return onBytes file why bs
      | .inr (.err e) => return readError file why reader.isNone e
      | .inr (.wouldBlock _) => return readError file why reader.isNone .EAGAIN⟩

end Sloth.Model

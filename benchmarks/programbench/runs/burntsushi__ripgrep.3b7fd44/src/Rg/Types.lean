import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Errno
namespace Rg.Types
open LojitaCtx.Posix

def b (s : String) : Bytes := s.toUTF8.data.toList
def str (bs : Bytes) : String :=
  (String.fromUTF8? bs.toByteArray).getD (String.ofList (bs.map (fun x => Char.ofNat x.toNat)))

-- Options are canonical long names, without dashes, newest occurrence first.
structure Opts where
  opts : List (String × String) := []
  deriving Inhabited
def Opts.put (o : Opts) (key : String) (v : String := "") : Opts := ⟨(key,v) :: o.opts⟩
def Opts.pick (o : Opts) (keys : List String) : Option (String × String) :=
  o.opts.find? fun p => keys.contains p.1
def Opts.last (o : Opts) (keys : List String) : String :=
  ((o.pick keys).map Prod.fst).getD ""
def Opts.get? (o : Opts) (key : String) : Option String :=
  (o.pick [key]).map Prod.snd
def Opts.get (o : Opts) (key : String) (d : String := "") : String := (o.get? key).getD d
def Opts.has (o : Opts) (key : String) : Bool := (o.get? key).isSome
def Opts.on (o : Opts) (key : String) (d : Bool := false) : Bool :=
  ((o.pick [key, "no-" ++ key]).map (fun p => p.1 == key)).getD d
def Opts.all (o : Opts) (key : String) : List String :=
  (o.opts.filterMap (fun p => if p.1 == key then some p.2 else none)).reverse
def Opts.num? (o : Opts) (key : String) : Option Nat := (o.get? key).bind String.toNat?
def Opts.num (o : Opts) (key : String) (d : Nat := 0) : Nat := (o.num? key).getD d

structure Hit where
  start : Nat
  stop : Nat
  -- Capture name (numeric or named) to half-open byte range relative to input.
  caps : List (String × Nat × Nat) := []
  deriving Inhabited, Repr
abbrev Finder := Bytes → List Hit

structure FoundFile where
  path : String
  direct : Bool := false
  deriving Inhabited, Repr
structure Walked where
  files : List FoundFile := []
  errors : List String := []  -- full newline-terminated diagnostics
  sawDir : Bool := false
  deriving Inhabited
structure FileResult where
  out : Bytes := []
  selected : Bool := false   -- success exit (after invert/files-without-match)
  matchCount : Nat := 0
  matchedLines : Nat := 0
  bytesSearched : Nat := 0
  deriving Inhabited

def hIo : .fdIoCap ∈ CoreCaps := .head _
def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hTty : .ttyCap ∈ CoreCaps := .tail _ (.tail _ (.head _))
def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
def hClock : .clockCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
def errText : Errno → String
  | .ENOENT => "No such file or directory (os error 2)"
  | .EACCES => "Permission denied (os error 13)"
  | .EISDIR => "Is a directory (os error 21)"
  | .ENOTDIR => "Not a directory (os error 20)"
  | .ELOOP => "Too many levels of symbolic links (os error 40)"
  | _ => "Input/output error (os error 5)"

end Rg.Types

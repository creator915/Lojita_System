import Dupl.Cli
import Dupl.Types
import Dupl.Posix
import LojitaCtx.Posix.Program
namespace Dupl.Driver

open Dupl.Cli Dupl.Types Dupl.Posix LojitaCtx.Posix

def note (yes : Bool) (msg : String) :=
  if yes then choose (.inl (logLine msg)) else choose (.inr (ret ()))

def run (parser : Source → Except String Node) (report : Options → FileTable → Output) :=
  follow args fun xs =>
    match parse xs with
    | .error msg => choose (.inl ((writeString 2 (msg ++ usage)).map (fun _ => (2 : UInt32))))
    | .ok o => choose <| .inr <|
      if o.html && o.plumbing then choose <| .inl <|
        (logLine "you can have either plumbing or HTML output").map (fun _ => (1 : UInt32))
      else choose <| .inr <|
        follow (note o.verbose "Building suffix tree") fun _ =>
          follow (findFiles o) fun
          | .error e => choose (.inl ((logLine e).map fun _ => (1 : UInt32)))
          | .ok ps => choose <| .inr <| follow (readSources ps parser) fun fs =>
            follow (note o.verbose "Searching for clones") fun _ =>
              let r := report o fs
              follow (writeBytes 1 r.stdout) fun _ =>
                (writeString 2 r.stderr).map (fun _ => r.code)

end Dupl.Driver

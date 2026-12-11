import Scc.Types
import Scc.Cli
import Scc.Catalog
import Scc.Driver
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.Errno
import LojitaCtx.Io.BufferState
import LojitaCtx.Io.FsLib
namespace Scc.Frontend
open Scc.Types Scc.Driver LojitaCtx.Posix

def put (c : Config) (key val : String) : Config := { c with opts := (key,val)::c.opts }

def imply (c : Config) (condition : Bool) (key : String) : Config :=
  if condition then put c key "true" else c

def normalize (c : Config) : Config :=
  let c := imply c (c.flag "no-min-gen") "min-gen"
  let c := imply c (c.flag "no-min-gen") "no-min"
  let c := imply c (c.flag "no-min-gen") "no-gen"
  let c := imply c (c.flag "no-min" || c.flag "min-gen") "min"
  let c := imply c (c.flag "no-gen" || c.flag "min-gen") "gen"
  let c := imply c (c.flag "dryness") "uloc"
  let c := if c.flag "cost-comparison" then put (put c "locomo" "true") "no-cocomo" "false" else c
  let c := if c.flag "wide" then put (put c "no-complexity" "false") "format" "wide" else c
  c

def expand (args : List String) : PosixMachine CoreCaps (Option (Fd × LojitaCtx.Io.ReadProgress)) (Except String (List String)) :=
  match args with
  | [arg] =>
    if arg.startsWith "@" then
      let path := (arg.drop 1).toString
      (LojitaCtx.Io.FsLib.readFileAll ioc fsc (bytes path)).map fun
        | .ok bs => .ok (((unbytes bs).splitOn "\n").map fun s => s.trimAscii.toString)
        | .err e =>
          let (op,reason) := match e with
            | .EISDIR => ("read ", "is a directory")
            | .ENOENT => ("open ", "no such file or directory")
            | .EACCES => ("open ", "permission denied")
            | .ENOTDIR => ("open ", "not a directory")
            | _ => ("read ", "input/output error")
          .error ("Error reading flags from a file: " ++ op ++ path ++ ": " ++ reason ++ "\n")
        | _ => .error ("Error reading flags from a file: read " ++ path ++ ": resource temporarily unavailable\n")
    else ⟨none, fun _ => pure (.inr (.ok args))⟩
  | _ => ⟨none, fun _ => pure (.inr (.ok args))⟩

def dispatch {S : Type} (run : Config → PosixMachine CoreCaps S UInt32) (args : List String) :=
    choose <| match Scc.Cli.parse args with
    | .error err => .inl (emit [(.fd 2, "Error: " ++ err ++ "\n" ++ Scc.Cli.usage)] 1)
    | .ok c =>
      if c.flag "help" then .inl (emit [(.fd 1, Scc.Cli.helpText)])
      else if c.flag "version" then .inl (emit [(.fd 1, "scc version 3.7.0\n")])
      else if c.flag "languages" then .inl (emit [(.fd 1, Scc.Catalog.languages)])
      else .inr (run (normalize (put c "mcp" "false")))

def start {S : Type} (run : Config → PosixMachine CoreCaps S UInt32) :=
  (PosixMachine.ofFree argsFree).bind fun args =>
    if args.contains "--mcp" then choose (.inl (run (put {} "mcp" "true")))
    else choose <| .inr <| (expand args).bind fun
      | .error msg => choose (.inl (emit [(.fd 1,msg)] 1))
      | .ok xs => choose (.inr (dispatch run xs))

end Scc.Frontend

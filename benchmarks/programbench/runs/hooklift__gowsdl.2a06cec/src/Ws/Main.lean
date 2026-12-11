import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import LojitaCtx.Oracle.PosixFunctor
import Ws.Core
import Ws.Cli
import Ws.Xml
import Ws.Names
import Ws.Schema
import Ws.Ports
import Ws.Server
import Ws.Client
import Ws.SystemAccess
import Ws.Load
namespace Ws.Main
open LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle
open Ws.Core Ws.SystemAccess Ws.Load Ws.Ports

def finish (err : Option String) :=
  let (msg,exitCode) := match err with
    | some e => (line e, (1 : UInt32))
    | none => (line "Done 👍", (0 : UInt32))
  (print msg).map (fun _ => exitCode)

def server (o : Options) (src : String) (ss : List Service) (dir : String) :=
  let err := Ws.Server.serverError src ss
  let code := Ws.Server.renderServer o src ss err.isSome
  let path := Ws.Cli.join [dir,"/server" ++ o.out]
  chain (writeGo path code) fun we => finish (we.orElse (fun _ => err))

def save (o : Options) (doc : Document) (ss : List Service) :=
  let dir := Ws.Cli.join [o.dir,o.pkg]
  let path := Ws.Cli.join [dir,o.out]
  let err := Ws.Client.diagnostics o doc.root doc.schemas ss
  let code := if err.isSome then Ws.Client.rawClient o doc.root doc.schemas ss
    else Ws.Client.renderClient o doc.root doc.schemas ss
  chain (PosixMachine.ofFree (mkdir dir)) fun _ =>
    chain (writeGo path code) fun we =>
      match we.orElse (fun _ => err) with
      | some e => choose (.inl (finish (some e)))
      | none => choose (.inr (server o doc.source ss dir))

def process (o : Options) (cwd file : String) :=
  chain (load cwd file o.skipTLS) fun
    | .error e => choose (.inl (finish (some e)))
    | .ok doc =>
      let ss := services doc.root doc.schemas o
      let logs := String.join ((warnings ss).map line)
      choose <| .inr <| chain (print logs) fun _ => save o doc ss

def early (code : UInt32) (out err : String) :=
  chain (print out) fun _ => (print err 2).map fun _ => code

def app :=
  chain (PosixMachine.ofFree startup) fun (args,cwd) =>
    match Ws.Cli.parse args with
    | .error (code,out,err) => choose (.inl (early code out err))
    | .ok (o,f) =>
      let file := f.trimAscii.toString
      if o.out == f then choose (.inl (early 1 (line "Output file cannot be the same WSDL file") ""))
      else if file.isEmpty then choose (.inl (early 1 (line "WSDL file is required to generate Go proxy") ""))
      else choose (.inr (process o cwd file))

end Ws.Main

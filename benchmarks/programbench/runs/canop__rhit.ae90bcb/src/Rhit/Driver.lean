import Rhit.Types
import Rhit.Load
import Rhit.Report
import Rhit.Help
import Rhit.Cli
import Rhit.Gzip
import Rhit.Log
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
namespace Rhit.Driver
open Rhit.Types Rhit.Load Rhit.Report LojitaCtx.Posix LojitaCtx.Io

def gzipError (s : String) : String :=
  if s == "unexpected end of file" then "Error: Io(Kind(UnexpectedEof))\n" else
  let msg := if s.startsWith "corrupt deflate stream" then "corrupt deflate stream" else s
  "Error: Io(Custom { kind: InvalidInput, error: " ++ rustQuote msg ++ " })\n"

def unzip (bs : Bytes) : Except String (Bytes × Option String) :=
  match Rhit.Gzip.readFirst bs with
  | .ok (out, late) => .ok (out, late.map gzipError)
  | .error msg => .error (gzipError msg)

inductive Phase where
  | start
  | walk (cfg : Config) (noColor : Bool) (s : Walk)
  | load (cfg : Config) (noColor : Bool) (s : LoadState)
  | send (queue : List (Fd × Bytes)) (code : UInt32)

def send (r : Result) : Phase :=
  let (code,out,err) := r
  .send ([(2,b err),(1,b out)].filter (fun p => !p.2.isEmpty)) code

def fail (msg : String) : Phase := send (1,"",msg)

def run (features : Features) : PosixMachine CoreCaps Phase UInt32 where
  init := .start
  step := fun
    | .start => do
      let rt ← context
      match Rhit.Cli.parse rt.args rt.width with
      | .error (code,out,err) =>
        if out == "__HELP__" then
          let help := Rhit.Help.render rt.width rt.tty
          return .inl (send (0, if rt.noColor then uncolor help else help, ""))
        else return .inl (send (code,out,if rt.colorErrors then Rhit.Cli.styleError err else err))
      | .ok cfg =>
        let cfg := {cfg with colored := cfg.color == "yes" || (cfg.color == "auto" && rt.tty)
                             silent := cfg.silent || (cfg.output != "tables" && rt.tty)}
        return .inl (.walk cfg rt.noColor (collectPaths cfg).init)
    | .walk cfg noColor s => do
      match ← (collectPaths cfg).step s with
      | .inl s' => return .inl (.walk cfg noColor s')
      | .inr (.error e) => return .inl (fail e)
      | .inr (.ok paths) => return .inl (.load cfg noColor ⟨paths,[],none⟩)
    | .load cfg noColor s => do
      match ← (collectLogs [] unzip Rhit.Log.parse).step s with
      | .inl s' => return .inl (.load cfg noColor s')
      | .inr (.error e) => return .inl (fail e)
      | .inr (.ok batches) =>
        let (code,out,err) := render features cfg batches
        return .inl (send (code, if noColor && cfg.output == "tables" then uncolor out else out,
                                 if noColor then uncolor err else err))
    | .send [] code => pure (.inr code)
    | .send ((fd,bytes)::rest) code => do
      match ← FreeSys.call (PolyOp.mutate (.stream fd bytes.toByteArray none)).toSys hIo with
      | .ok (n : Nat) =>
        if n == 0 then return .inr 1
        let next := if n ≥ bytes.length then rest else (fd,bytes.drop n)::rest
        return .inl (.send next code)
      | .err .EINTR => return .inl (.send ((fd,bytes)::rest) code)
      | _ => return .inr 1

end Rhit.Driver

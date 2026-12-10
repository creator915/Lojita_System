import Grex.Types
import Grex.HelpEnv
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Posix.Program
import LojitaCtx.Io.BufferState
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import LojitaCtx.Oracle.PosixFunctor
namespace Grex.Stream
open LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle
open Grex.Types

abbrev Req := Grex.Types.Request

def hIo : .fdIoCap ∈ CoreCaps := .head _
def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

def bytes (s : String) : Bytes := s.toUTF8.data.toList

def args (parse : List String → Req) : FreeSys CoreCaps Req := do
  match ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv with
  | .ok xs =>
    match xs.mapM (fun x => String.fromUTF8? x.toByteArray) with
    | some ss =>
      let req := parse ss
      match req with
      | .emit .. =>
        let er ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
        let env := match er with
          | .ok pairs => pairs.filterMap fun (k, v) => do
            let name ← String.fromUTF8? k.toByteArray
            let value ← String.fromUTF8? v.toByteArray
            pure (name,value)
          | _ => []
        return Grex.HelpEnv.adjust env req
      | _ => return req
    | none => return .emit 2 "" "error: invalid UTF-8 was detected in one or more arguments\n\nUsage: grex [OPTIONS] {INPUT...|--file <FILE>}\n\nFor more information, try '--help'.\n"
  | _ => return .emit 1 "" "error: failed to read command line arguments\n"

def unixLines : List String → List String
  | [] => []
  | [s] => if s.isEmpty then [] else [s]
  | s::t::ts => (if s.endsWith "\r" then (s.dropEnd 1).toString else s) :: unixLines (t::ts)

def isWs (c : Char) : Bool :=
  let n := c.toNat
  (9 ≤ n && n ≤ 13) || n == 32 || n == 133 || n == 160 || n == 5760 ||
    (8192 ≤ n && n ≤ 8202) || n == 8232 || n == 8233 || n == 8239 || n == 8287 || n == 12288

def pathFromStdin (s : String) : String :=
  String.ofList (((s.toList.dropWhile isWs).reverse.dropWhile isWs).reverse)

def fileErr : Errno → String
  | .ENOENT => "the specified file could not be found"
  | .EACCES => "permission denied when trying to read the specified file"
  | .EISDIR => "Is a directory (os error 21)"
  | .ENOTDIR => "Not a directory (os error 20)"
  | .ENAMETOOLONG => "File name too long (os error 36)"
  | .ELOOP => "Too many levels of symbolic links (os error 40)"
  | e => "I/O error (os error " ++ toString e.code ++ ")"

def decodeInput (cfg : Config) (filename : Bool) (data : Ret Bytes) : Req :=
  match data with
  | .ok bs => match String.fromUTF8? bs.toByteArray with
    | some s => if filename then .file cfg (pathFromStdin s) else .inputs cfg (unixLines (s.splitOn "\n"))
    | none => .emit 1 "" "error: the specified file's encoding is not valid UTF-8\n"
  | .err e => .emit 1 "" ("error: " ++ fileErr e ++ "\n")
  | .wouldBlock _ => .emit 1 "" "error: Resource temporarily unavailable (os error 11)\n"

def consumeStdin (req : Req) :=
  let source : Option (Config × Bool) := match req with
    | .inputs cfg ["-"] => some (cfg,false)
    | .file cfg "-" => some (cfg,true)
    | _ => none
  PosixMachine.doneOr (Δ := CoreCaps) <| match source with
    | none => .inl req
    | some (cfg,fn) => .inr <| (readAll hIo {fd := 0}).map fun (res,_) => decodeInput cfg fn res

def consumeFile (req : Req) :=
  PosixMachine.doneOr (Δ := CoreCaps) <| match req with
    | .file cfg path =>
      if path.toList.any (fun c => c.toNat == 0) then
        .inl (.emit 1 "" "error: file name contained an unexpected NUL byte\n")
      else .inr <| (FsLib.readFileAll hIo hFs (bytes path)).map (decodeInput cfg false)
    | _ => .inl req

structure Output where
  code : UInt32
  out : String
  err : String

def backtraceHint := "note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace\n"

def panicOutput (msg : String) : FreeSys CoreCaps Output := do
  let r ← FreeSys.call (PolyOp.getAttr .sysInfo).toSys hEnv
  let pid := match r with | .ok inf => toString inf.pid | _ => "1"
  let er ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
  let wantTrace := match er with
    | .ok env => env.any (fun (k,v) => k == bytes "RUST_BACKTRACE" && v != bytes "0")
    | _ => false
  let body := if wantTrace && msg.endsWith backtraceHint then
      let callStack := if msg.startsWith "src/regexp.rs:" then
          "   2: core::result::unwrap_failed\n   3: grex::regexp::RegExp::convert_expr_to_regex\n   4: grex::regexp::RegExp::from\n   5: grex::builder::RegExpBuilder::build\n   6: grex::cli::handle_input\n   7: grex::main\n"
        else "   2: grex::cli::handle_input\n   3: grex::main\n"
      (msg.dropEnd backtraceHint.length).toString ++
        "stack backtrace:\n   0: __rustc::rust_begin_unwind\n   1: core::panicking::panic_fmt\n" ++ callStack ++
        "note: Some details are omitted, run with `RUST_BACKTRACE=full` for a verbose backtrace.\n"
    else msg
  return ⟨101, "", "\nthread 'main' (" ++ pid ++ ") panicked at " ++ body⟩

def makeOutput (gen : Config → List String → Except String String) : Req → FreeSys CoreCaps Output
  | .emit c s e => pure ⟨c,s,e⟩
  | .inputs _ [] => panicOutput ("/workspace/src/builder.rs:48:13:\nNo test cases have been provided for regular expression generation\n" ++ backtraceHint)
  | .inputs cfg ss => match gen cfg ss with
    | .ok rendered => pure ⟨0,(rendered ++ "\n"),""⟩
    | .error msg => panicOutput msg
  | .file .. => pure ⟨1,"","error: the specified file could not be found\n"⟩

def output (o : Output) :=
  (writeAll hIo {fd := 1, remaining := bytes o.out}).andThen
    ((writeAll hIo {fd := 2, remaining := bytes o.err}).map (fun _ => o.code))

def run (parse : List String → Req) (gen : Config → List String → Except String String) :=
  ((((PosixMachine.ofFree (args parse)).bind consumeStdin).bind consumeFile).bind
    (fun r => PosixMachine.ofFree (makeOutput gen r))).bind output

end Grex.Stream

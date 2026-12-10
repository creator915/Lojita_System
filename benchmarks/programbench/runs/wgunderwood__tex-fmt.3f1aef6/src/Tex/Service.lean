import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Oracle.PosixFunctor
import Tex.Types
import Tex.Runtime
namespace Tex.Service

open LojitaCtx.Posix LojitaCtx.Oracle Tex.Types Tex.Runtime

abbrev Format := Opts → String → String → Reply

/-- Diagnostics are buffered in processing order. Only stdin reports the raw
    byte count, even when file mode is writing its result to standard output. -/
def formatText (fmt : Format) (o : Opts) (path data : String) (pid : Nat) : Reply :=
  let r := fmt o path data
  if let some e := r.fault then panicReply pid e.location e.message else
  let read := if o.stdin then logLine o "TRACE" path ("Read " ++ toString data.utf8ByteSize ++ " bytes. ") else ""
  { r with err := read ++ logLine o "INFO" path "Formatting started. " ++ r.err ++
    logLine o "INFO" path "Formatting complete. " }

private def readStdin (fmt : Format) (o : Opts) (pid : Nat) :=
  (readFd 0).map fun result =>
    match result with
    | .ok bytes =>
      match String.fromUTF8? bytes with
      | some s => formatText fmt o "<stdin>" s pid
      | none => diag o "<stdin>" "Could not read from stdin."
    | _ => diag o "<stdin>" "Could not read from stdin."

private def oneFile (fmt : Format) (valid : String → Bool) (o : Opts) (pid : Nat) (path : String) :=
  let failed :=
    let last := ((path.splitOn "/").filter (fun x => !x.isEmpty && x != ".")).getLast?.getD ""
    if valid path then diag o path "Could not open file."
    else if last.isEmpty || last == ".." then
      panicReply pid "src/read.rs:17:32" "called `Option::unwrap()` on a `None` value"
    else diag o path "File type invalid."
  next (readPath path) fun raw =>
      PosixMachine.doneOr (A := Reply) <| match raw with
      | .ok bytes =>
        match String.fromUTF8? bytes with
        | none => .inl failed
        | some s =>
          let r := formatText fmt o path s pid
          if r.code == 101 || o.print then .inl r
          else if s == r.out then .inl {r with out := ""}
          else if o.check then
            .inl { out := "", err := r.err ++ logLine o "ERROR" path "Incorrect formatting. ", code := 1 }
          else
            .inr <| (writePath path r.out).map fun w =>
              match w with
              | .ok _ => {
                  err := r.err ++ (if o.fail then logLine o "INFO" path "Fixed incorrect formatting. " else "")
                  code := if o.fail then 1 else r.code }
              | _ => { err := r.err ++ logLine o "ERROR" path "Could not write file. ", code := 1 }
      | _ => .inl failed

structure Batch where
  files : List String
  outs : Array String := #[]
  errs : Array String := #[]
  status : UInt32 := 0

private def batchFiles (fmt : Format) (valid : String → Bool) (o : Opts) (pid : Nat) :=
  repeatM ({files := o.files} : Batch) fun cur =>
    PosixMachine.doneOr (A := Batch ⊕ Reply) <|
      match cur.files with
      | [] => .inl (.inr {
                out := String.join cur.outs.toList, err := String.join cur.errs.toList, code := cur.status })
      | path :: rest => .inr <|
        (oneFile fmt valid o pid path).map fun r =>
          if r.code == 101 then .inr { r with out := String.join cur.outs.toList ++ r.out }
          else .inl {
            files := rest
            status := max cur.status r.code
            outs := if r.out.isEmpty then cur.outs else cur.outs.push r.out
            errs := if r.err.isEmpty then cur.errs else cur.errs.push r.err }

def payload (fmt : Format) (valid : String → Bool) (showOpts : Opts → String)
    (o : Opts) (dirError : Bool) (pid : Nat) :=
  PosixMachine.doneOr (A := Reply) <|
    if dirError && o.recursive && o.verbosity == "trace" then
      .inl (panicReply pid "src/logging.rs:93:18" "explicit panic")
    else if o.showArgs then .inl {out := showOpts o}
    else
      let noFiles := !o.stdin && o.files.isEmpty
      let extraFiles := o.stdin && !o.files.isEmpty
      let dirs := !o.recursive && dirError
      if noFiles || extraFiles || dirs then .inl {
        code := 1
        err := (if noFiles then logLine o "ERROR" "" "No files specified. Provide filenames, or pass --recursive or --stdin. " else "") ++
          (if dirs then logLine o "ERROR" "" "A directory was passed without --recursive. " else "") ++
          (if extraFiles then logLine o "ERROR" "" "Do not provide file name(s) when using --stdin. " else "") }
      else .inr <| next (readStdinOrNot o) fun raw =>
          PosixMachine.doneOr (A := Reply) <|
            match raw with
            | some r => .inl r
            | none => .inr (batchFiles fmt valid o pid)
where
  readStdinOrNot (opts : Opts) :=
    PosixMachine.doneOr (A := Option Reply) <|
      if opts.stdin then .inr ((readStdin fmt opts pid).map some) else .inl none

end Tex.Service

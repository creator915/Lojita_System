import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import Got.Types
import Got.Flags
import Got.Files
import Got.Generate
namespace Got.Main
open LojitaCtx.Posix LojitaCtx.Io Got.Types Got.Files Got.Generate

def save (outputs : List OutputFile) :=
  (gather outputs fun file =>
    (writeText file.name file.content).map fun
      | .ok _ => file.report
      | .err e => "output.Write: open " ++ file.name ++ ": " ++ errmsg e ++ "\n"
      | _ => "").map String.join

def produce (o : Options) (suites : List Suite) :=
  next (gather suites (materialize o)) fun rs =>
    doneOr (A := Result) <| match rs.mapM id with
    | .error e => .inl {out := e ++ "\n"}
    | .ok pairs =>
      let err := String.join (pairs.map Prod.snd)
      let outputs := pairs.map Prod.fst
      if o.cfg.write then .inr <| (save outputs).map (fun out => {out,err})
      else .inl {out := String.join (outputs.map fun f => f.report ++ f.content), err}

def pathAction (cwd : String) (o : Options) (arg : String) :=
  next (selectFiles cwd arg) fun sel =>
    next (loadSources sel) fun data =>
      doneOr (A := Result) <|
        if sel.error != "" then .inl {out := sel.error} else
        match generate o sel data with
        | .error e => .inl {out := e ++ "\n"}
        | .ok [] => .inl {out := "No tests generated for " ++ arg ++ "\n"}
        | .ok suites => .inr (produce o suites)

def run (env : Invocation) :=
  doneOr (A := Result) <|
    match Got.Flags.parse env.args env.env with
    | .error r => .inl r
    | .ok (cfg, paths) =>
      match check cfg with
      | .error r => .inl r
      | .ok o => .inr <| next (parameters o) fun result => doneOr <|
        match result with
        | .error r => .inl r
        | .ok p =>
          let err := warning cfg
          if paths.isEmpty then .inl {out := "Please specify a file or directory containing the source\n", err}
          else .inr <|
            next (writeAll hIo {fd := 2, remaining := bytes err}) fun _ =>
              next (templates p) fun opts =>
                (gather paths (pathAction env.cwd opts)).map fun parts =>
                  {out := String.join (parts.map (·.out)), err := String.join (parts.map (·.err))}

def app := next (next (PosixMachine.ofFree invocation) run) emit

end Got.Main

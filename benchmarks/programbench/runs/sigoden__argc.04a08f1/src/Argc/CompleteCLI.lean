import Argc.Types
import Argc.Actions
import Argc.Front
import Argc.Parser
import Argc.Completions
import LojitaCtx.Posix.Types
namespace Argc.CompleteCLI

open Argc.Types Argc.Actions Argc.Front LojitaCtx.Posix

abbrev Generator := Script → String → List String → Env → Job

private def loadGen (gen : Generator) (cfg : Config) (path sh : String) (words : List String) : Job :=
  .ask (.read path) fun
    | .ok bs => match Argc.Parser.parse path (string bs) with
      | .ok s => gen s sh words cfg.env
      | .error _ => .done 0
    | _ => .done 0

private def cmdStem (path : String) : String :=
  let name := baseName path
  let stem := String.intercalate "." ((name.splitOn ".").dropLast)
  if stem.isEmpty then name else stem

private def candidates (dirs : List String) (cmd : String) (args : List String) : List (String × Nat) :=
  let root := dirs.map (fun dir => (joinPath dir (cmd ++ ".sh"), 0))
  match args with
  | head :: _ :: _ =>
    if head.isEmpty || head == "." || head == ".." || head.contains '/' then root
    else dirs.map (fun dir => (joinPath dir (cmd ++ "/" ++ head ++ ".sh"), 1)) ++ root
  | _ => root

private def tryScripts (gen : Generator) (cfg : Config) (sh cmd : String) (args : List String) (otherwise : Job) :
    List (String × Nat) → Job
  | [] => otherwise
  | (path,n) :: rest => .ask (.stat path) fun
    | .ok s => if s.kind == .regular then loadGen gen cfg path sh (cmd :: args.drop n)
        else tryScripts gen cfg sh cmd args otherwise rest
    | _ => tryScripts gen cfg sh cmd args otherwise rest

def run (gen : Generator) (cfg : Config) : List String → Job
  | sh :: path :: words@(cmd :: args@(_ :: _)) =>
    if sh != "generic" && !Argc.Completions.shellNames.contains sh then .done 0
    else if cmd == "argc" && (args.head?.getD "").startsWith "--argc" then gen {} sh words cfg.env
    else if !path.isEmpty then loadGen gen cfg path sh words
    else
      let fallback := gen {} sh words cfg.env
      if cmd == "argc" then findRunner cfg true (fun | some p => loadGen gen cfg p sh words | none => fallback)
      else
        let dirs := ((getKV cfg.env "ARGC_COMPLETIONS_PATH").getD "").splitOn ":" |>.filter (!·.isEmpty)
        let paths := candidates dirs (cmdStem cmd) args
        tryScripts gen cfg sh cmd args fallback paths
  | _ => .done 0

end Argc.CompleteCLI

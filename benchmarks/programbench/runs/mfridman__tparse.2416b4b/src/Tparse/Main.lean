import LojitaCtx.Posix.Program
import LojitaCtx.Oracle.PosixFunctor
import Tparse.Types
import Tparse.Cli
import Tparse.Runtime
import Tparse.Diagnostic
import Tparse.Feed
import Tparse.Model
import Tparse.Adjust
import Tparse.Tables
import Tparse.Failures
namespace Tparse.Main

open Tparse.Types Tparse.Runtime

def allPackages (s : Tparse.Feed.State) : List Package :=
  Tparse.Adjust.mergeFailed (Tparse.Model.packages s.rev.reverse) s.failed.reverse

def comparable (oldFile : Bool) (s : Tparse.Feed.State) : Bool :=
  s.seen && (oldFile || !s.failed.isEmpty || s.rev.any fun e => !Tparse.Model.isControlOutput e)

private def exitCode (ps : List Package) : UInt32 :=
  if ps.any (fun p => !p.buildProblem.isEmpty) then 2
  else if ps.any (fun p => p.action == "fail" || p.action == "panic" || Tparse.Model.hasDataRace p) then 1 else 0

def report (o : Options) (s : Tparse.Feed.State) (old : Option Tparse.Feed.State) : Reply :=
  if !s.seen then (1, "", Tparse.Feed.noEvents ++ "\n") else
    let pkgs := allPackages s
    if pkgs.isEmpty then (1, "", "found no go test packages\n") else
      let rows := match old with
        | none => pkgs
        | some hist => Tparse.Adjust.withDeltas pkgs (allPackages hist)
      let summary := Tparse.Tables.summaryTable o rows
      let details := Tparse.Tables.testTables o pkgs
      (exitCode pkgs, details ++ Tparse.Failures.panels o pkgs ++ summary, "")

def driver : Driver Tparse.Feed.State where
  options := Tparse.Cli.parse
  init := {}
  line := Tparse.Feed.next Tparse.Diagnostic.message
  valid := comparable
  report := report

def app := Tparse.Runtime.machine driver

end Tparse.Main

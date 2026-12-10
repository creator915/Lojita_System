import Bartib.Types
import Bartib.Cli
import Bartib.LogFormat
import Bartib.Actions
import Bartib.Views
import Bartib.Reports
import Bartib.Runtime
namespace Bartib.Main
open Bartib.Types

def dispatch (c : Cmd) (log : Log) (now : Stamp) : Result :=
  match c.name with
  | "list" | "report" | "status" => Bartib.Reports.run c log now
  | "current" | "last" | "projects" | "search" => Bartib.Views.run c log now
  | _ => Bartib.Actions.run c log now

private def argNotes (c : Cmd) (now : Stamp) : String :=
  match c.name with
  | "start" | "stop" | "change" | "continue" => Bartib.Actions.argNotes c now
  | "list" | "report" => Bartib.Reports.argNotes c now
  | "last" => Bartib.Views.argNotes c
  | _ => ""

def app := Bartib.Runtime.machine Bartib.Cli.parseNamed Bartib.LogFormat.parse dispatch argNotes Bartib.Reports.earlyError

end Bartib.Main

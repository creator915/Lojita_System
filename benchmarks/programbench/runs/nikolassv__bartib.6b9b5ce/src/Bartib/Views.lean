import Bartib.Types
import Bartib.Display
import Bartib.Table
import Std.Data.HashSet.Basic
namespace Bartib.Views
open Bartib.Types

private def extendWidths (widths : List Nat) (row : List String) : List Nat :=
  List.zipWith (fun w s => max w s.length) widths row

private def table (titles : List String) (rows : List (List String)) : String :=
  let widths := rows.foldl extendWidths (titles.map String.length)
  "\n" ++ Bartib.Table.line widths "4" titles ++ String.join (rows.map (Bartib.Table.line widths "")) ++ "\n"

-- Preserve the first representative of each key, independent of hash-table order.
private def distinctOn {α κ : Type} [BEq κ] [Hashable κ] (key : α → κ) (xs : List α) :
    List α :=
  let step := fun (acc : Std.HashSet κ × List α) (a : α) =>
    let k := key a
    if acc.1.contains k then acc else (acc.1.insert k, a :: acc.2)
  (xs.foldl step ({}, [])).2.reverse

-- Number from the most recent start. A later file entry wins a timestamp tie.
private def history (log : Log) : List (Activity × Nat) :=
  let chronological := log.acts.mergeSort (fun a b => a.startKey ≤ b.startKey)
  (distinctOn (fun a => (a.project, a.desc)) chronological.reverse).zipIdx

private def historyTable (entries : List (Activity × Nat)) (emptyMsg : String) : String :=
  if entries.isEmpty then emptyMsg else
  let rows := entries.reverse.map fun (a, i) => ["[" ++ toString i ++ "]", a.desc, a.project]
  table [" #", "Description", "Project"] rows

private def noLast := "No activities have been tracked yet\n"
private def noSearch := "No matching activities found\n"
private def defaultNumber : Nat := 10

private def lastView (c : Cmd) (log : Log) : Result :=
  let (count, diagnostic) := match c.opt "number" with
    | none => (defaultNumber, "")
    | some s => match parseCount s with
      | some n => (n, "")
      | none => (defaultNumber, "Can not parse \"" ++ s ++
          "\" as number. Argument for -n/--number is ignored\n")
  success (diagnostic ++ log.warnings ++ historyTable ((history log).take count) noLast)

private def searchView (c : Cmd) (log : Log) : Result :=
  match c.pos with
  | [] | [_] =>
    let query := c.pos.headD "''"
    let q := Bartib.Display.lower query
    let hits := (history log).filter fun (a, _) =>
      (Bartib.Display.lower a.desc).contains q || (Bartib.Display.lower a.project).contains q
    success (log.warnings ++ historyTable hits noSearch)
  | _ :: extra :: _ =>
    failure ("error: Found argument '" ++ extra ++
      "' which wasn't expected, or isn't valid in this context\n\nUSAGE:\n" ++
      "    executable search <SEARCH_TERM>\n\nFor more information try --help\n")

private def currentView (log : Log) (now : Stamp) (second : Int) : Result :=
  let rows := log.acts.filterMap fun a =>
    if a.stop.isSome then none else some
      [stampString a.start, a.desc, a.project, durationString (a.elapsed now second / 60)]
  success (log.warnings ++ (if rows.isEmpty then "No Activity is currently running\n"
    else table ["Started At", "Description", "Project", "Duration"] rows))

private def projectsView (c : Cmd) (log : Log) : Result :=
  let runningOnly := c.flag "current"
  let unquoted := c.flag "no-quotes"
  let names := log.acts.filterMap fun a =>
    if runningOnly && a.stop.isSome then none else some a.project
  let sorted := (distinctOn id names).mergeSort (fun a b => a ≤ b)
  let lines := sorted.map fun p => (if unquoted then p else "\"" ++ p ++ "\"") ++ "\n"
  success (log.warnings ++ String.join lines)

def argNotes (c : Cmd) : String :=
  match c.opt "number" with
  | some s => if (parseCount s).isNone then
      "Can not parse \"" ++ s ++ "\" as number. Argument for -n/--number is ignored\n" else ""
  | none => ""

def run (c : Cmd) (log : Log) (now : Stamp) : Result :=
  match c.name with
  | "current"  => currentView log now c.second
  | "last"     => lastView c log
  | "search"   => searchView c log
  | "projects" => projectsView c log
  | _          => failure ("Unsupported view: " ++ c.name ++ "\n")

end Bartib.Views

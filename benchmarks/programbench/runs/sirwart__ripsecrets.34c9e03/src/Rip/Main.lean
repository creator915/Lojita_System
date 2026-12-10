import Rip.Types
import Rip.Platform
import Rip.Cli
import Rip.Rules
import Rip.Parser
import Rip.Matcher
import Rip.Plan
import Rip.Filter
import Rip.Walk
import Rip.Files
import Rip.Install
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
namespace Rip.Main
open LojitaCtx.Posix Rip.Types Rip.Platform

inductive Action where
  | message (result : UInt32 × String × String)
  | install (opts : Opts)
  | search (opts : Opts) (prog : Rip.Plan.SearchPlan)

/-- Limit the unfolded size of counted patterns before compiling. -/
private def sizeBound : Re → Nat
  | .eps | .charP _ | .octet _ | .check _ => 1
  | .cat a b | .alt a b => min 1000001 (sizeBound a + sizeBound b)
  | .capture _ a => min 1000001 (sizeBound a + 2)
  | .rep a lo hi _ => min 1000001 (sizeBound a * (hi.getD (max lo 1)))

def prepare (argv : List String) : Action :=
  match Rip.Cli.parse argv with
  | .error r => .message r
  | .ok opts =>
    if opts.install then .install opts else
    let source := expression opts.patterns
    match Rip.Parser.parse source with
    | .error e => .message (2, "", Rip.Rules.syntaxError source e)
    | .ok expr =>
      if sizeBound expr > 500000 then
        .message (2, "", "Error: Compiled regex exceeds size limit of 10485760 bytes.\n")
      else .search opts (Rip.Plan.prepare expr)

def scanLine (prog : Rip.Plan.SearchPlan) (printContext : Bool) : Rip.Files.Selector :=
  fun line offset terminated ignored =>
    match Rip.Plan.forLine prog line with
    | none => []
    | some selected =>
      let chars := line.toList.toArray
      let ms := Rip.Matcher.findAll selected chars
      let vs := Rip.Filter.values chars ms ignored
      if vs.isEmpty then []
      else if printContext && terminated && offset >= 4 then
        -- The matching-line gate uses the line in isolation. The output pass
        -- has one scalar of left context once four look-behind bytes exist.
        let printed := Rip.Filter.values chars (Rip.Matcher.findAll selected chars (some '\n')) ignored
        if printed.isEmpty then [line] else printed
      else if !terminated && vs.getLast? == some "" &&
          ms.getLast?.any (fun h => h.start == chars.size && h.stop == chars.size) then
        let earlier := vs.dropLast
        if earlier.isEmpty then [line] else earlier
      else vs

def search (opts : Opts) (prog : Rip.Plan.SearchPlan) :=
  (Rip.Walk.collect opts).bind fun (files,errors) =>
    (output 2 errors).andThen
      (Rip.Files.scan (scanLine prog (opts.onlyMatching && opts.patterns.any
        (fun s => s.contains '^' || s.contains "\\A"))) opts.onlyMatching files)

def app :=
  (PosixMachine.ofFree (do return prepare (← args))).bind fun
    | .message r => eitherM (.inl (reply r))
    | .install o => eitherM (.inr (eitherM (.inl (Rip.Install.run o))))
    | .search o p => eitherM (.inr (eitherM (.inr (search o p))))

end Rip.Main

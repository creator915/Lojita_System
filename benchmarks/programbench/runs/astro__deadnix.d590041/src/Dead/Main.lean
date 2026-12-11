import Dead.Types
import Dead.Cli
import Dead.CliStyle
import Dead.Lex
import Dead.Parse
import Dead.Analyze
import Dead.Edit
import Dead.Render
import Dead.Driver
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
namespace Dead.Main
open LojitaCtx.Posix
open Dead.Types Dead.Driver

def errorReply (opts : Options) (noColor : Bool) (op file : String) (messages : List String) : Reply :=
  if opts.json then
    {out := Dead.Render.report opts noColor file "" [] messages}
  else
    {err := String.join (messages.map fun m => "Error " ++ op ++ " file " ++ file ++ ": " ++ m ++ "\n")}

def parse (s : String) : Parsed := Dead.Parse.parseTokens (Dead.Lex.lex s)

def editFailure (src : String) (why : Dead.Edit.EditError) : String × String :=
  match why with
    | .overlap cursor nextStart =>
      let preview := if src.utf8ByteSize <= 256 then "`" ++ src ++ "`"
        else "`" ++ ((String.Pos.Raw.mk 0).extract src ⟨256⟩) ++ "`[...]"
      ("src/edit.rs:20:33", "begin <= end (" ++ toString cursor ++ " <= " ++ toString nextStart ++ ") when slicing " ++ preview)
    | .missingBody => ("src/edit.rs:185:26", "let_in.body")

def inspectFile (opts : Options) (noColor : Bool) (path src : String) : Reply :=
  let p := parse src
  if !p.errors.isEmpty then errorReply opts noColor "parsing" path p.errors
  else
    let fs := Dead.Analyze.find opts src p
    let out := Dead.Render.report opts noColor path src fs []
    let r : Reply := { out, flagged := !fs.isEmpty }
    if opts.edit then match Dead.Edit.applyWithParserChecked parse src p fs with
      | .error e => { r with editError := some (editFailure src e) }
      | .ok s => if s == src then r else { r with modified := some s }
    else r

/-- Malformed input is reported but is never marked for rewriting, even when
    the edit option was supplied. -/
theorem malformed_not_edited (opts : Options) (nc : Bool) (path src : String)
    (bad : (parse src).errors.isEmpty = false) :
    (inspectFile opts nc path src).modified = none := by
  simp only [inspectFile, bad, Bool.not_false, ↓reduceIte, errorReply]
  split <;> rfl

def hooks (opts : Options) (noColor : Bool) : Hooks where
  process := inspectFile opts noColor
  fileError := fun action path msg => errorReply opts noColor action path [msg]

def setup : FreeSys CoreCaps (Options × List FileId × Bool × List Job) := do
  let (args,noColor) ← inputs
  match Dead.Cli.parse args with
  | .stop code out err =>
    let colored ← cliColor (if err.isEmpty then 1 else 2)
    let sty := fun s => if colored then Dead.CliStyle.styled s else s
    return ({}, [], noColor, addOutput 1 (sty out) (addOutput 2 (sty err) [.quit code]))
  | .run opts paths excludes =>
    let ids ← exclusionIds excludes
    return (opts, ids, noColor, paths.map Job.root)

def app := (PosixMachine.ofFree setup).bind fun (opts,ids,noColor,jobs) =>
  machine opts ids (hooks opts noColor) jobs

end Dead.Main

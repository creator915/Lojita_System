import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import Std.Data.TreeMap.Basic
import Nom.Types
import Nom.Files
import Nom.Terminfo
import Nom.Terminal
import Nom.Walk
namespace Nom.Driver
open LojitaCtx.Posix Nom.Types Nom.Files Nom.Terminal

-- Pure vocabulary of the name transformations; only the driver interprets
-- changes of cwd, directory traversal, the rename journal and output effects.
structure Grammar where
  parseArgs : List String → Option String × Parsed
  matcher : String → Except String (String → Option Groups)
  formatter : String → Except String (Groups → String)
  naturalLE : String → String → Bool
  readMap : String → Except String Pairs
  showMap : Pairs → String
  table : Nom.Terminfo.Style → Pairs → String

def outputName (cfg : Config) (render : Groups → String) (src : String) (g : Groups) :=
  let out := render g
  if cfg.noExtension then out else out ++ extension src

def rule (lib : Grammar) (cfg : Config) : Except String (List String → Pairs) := do
  if let some pat := cfg.regex then
    let getGroups ← lib.matcher pat
    let render ← lib.formatter cfg.output
    return fun paths => paths.filterMap fun src =>
      (getGroups src).map fun gs => (src, outputName cfg render src gs)
  let render ← lib.formatter cfg.output
  let desc := cfg.sort == some "desc"
  return fun paths =>
    let ordered := paths.mergeSort (fun a b => if desc then lib.naturalLE b a else lib.naturalLE a b)
    ordered.zipIdx.map fun (src,i) =>
      (src, outputName cfg render src [("0",src), ("1",toString (i+1))])

def plan (lib : Grammar) (cfg : Config) :=
  if cfg.regex.isSome || cfg.sort.isSome then choose <| .inl <| orValue <|
    match rule lib cfg with
    | .error e => .inl (.error e)
    | .ok build =>
      let walkCfg := if cfg.regex.isSome then cfg else {cfg with depth := none, maxDepth := none}
      .inr ((Nom.Walk.scan walkCfg).map fun paths => paths.map build)
  else choose <| .inr <|
    thenDo (readText (cfg.mapPath.getD "")) fun contents => PosixMachine.ofFree do
      match contents.bind lib.readMap with
      | .error e => return .error e
      | .ok pairs =>
        match lib.formatter cfg.output with
        | .error e => return .error e
        | .ok _ => return .ok (← mapOrder pairs)

structure Output where
  code : UInt32
  out : String := ""
  err : String := ""

def failOut (ui : Interface) (e : String) : Output :=
  {code := 1, err := appError ui ("error: " ++ e ++ "\n")}

def reports (lib : Grammar) (cfg : Config) (ui : Interface) (j : Journal) :=
  let inv := j.inverse.toList
  let errLines := j.failures.reverse.map fun s =>
    if ui.rowColor then "[" ++ ansi "1;31" "error" ++ "]" ++ (s.drop 7).toString else s
  let stderr := String.join errLines
  let produce := fun (res : Except String Unit) => match res with
    | .error why =>
      let o := failOut ui why
      { o with err := stderr ++ o.err }
    | .ok _ =>
      let result := if cfg.quiet then "" else lib.table ui.style (inv.map Prod.swap)
      { code := if j.failures.isEmpty then 0 else 1, out := result, err := stderr : Output }
  match cfg.generate with
  | none => orValue (.inl (produce (.ok ())))
  | some p => orValue <| .inr ((writeText p (lib.showMap inv)).map produce)

def execute (lib : Grammar) (cfg : Config) (ui : Interface) :=
  thenDo (plan lib cfg) fun result => orValue <|
    match result with
    | .error e => .inl (failOut ui e)
    | .ok pairs => .inr <| thenDo (renameAll cfg pairs) (reports lib cfg ui)

def invoke (lib : Grammar) (args : List String) (ui : Interface) :=
  let (dir, parsed) := lib.parseArgs args
  let change : Call (Except String Unit) := match dir with
    | some path => chdir path
    | none => pure (.ok ())
  thenDo (PosixMachine.ofFree change) fun result => orValue <| match result with
    | .error e => .inl (failOut ui e)
    | .ok () => match parsed with
      | .stop code out err =>
        .inl {code, out := if ui.cliOut then mapLines helpLine out else out,
                    err := if code == 2 then (if ui.cliErr then mapLines clapLine err else err)
                           else appError ui err}
      | .run cfg => .inr (execute lib cfg ui)

def program (lib : Grammar) :=
  thenDo (PosixMachine.ofFree environment) fun (args,ui) =>
    thenDo (invoke lib args ui) fun result => printBoth result.out result.err result.code

end Nom.Driver

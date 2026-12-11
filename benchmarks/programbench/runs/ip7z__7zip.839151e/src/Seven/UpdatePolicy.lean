import Seven.Types
import Seven.Match
import Std.Data.HashMap.Basic
namespace Seven.UpdatePolicy
open Seven.Types

inductive State | p | q | r | x | y | z | w
  deriving Repr, BEq, DecidableEq

inductive Action | omit | copy | pack | anti
  deriving Repr, BEq, DecidableEq

inductive Mode | add | update | delete
  deriving Repr, BEq, DecidableEq

/-- Copy needs an archive item; pack needs a selected disk item. Anti-item
    *encoding* is a separate capability of the destination writer. -/
def feasible : State → Action → Bool
  | .r, .copy | .p, .pack | .q, .pack => false
  | _, _ => true

def defaultAction : Mode → State → Action
  | .add, .p | .add, .q => .copy
  | .add, _ => .pack
  | .update, .r | .update, .y | .update, .w => .pack
  | .update, _ => .copy
  | .delete, .p => .copy
  | .delete, _ => .omit

theorem default_feasible (m : Mode) (s : State) : feasible s (defaultAction m s) = true := by
  cases m <;> cases s <;> rfl

private def state? : Char → Option State
  | 'p' => some .p
  | 'q' => some .q
  | 'r' => some .r
  | 'x' => some .x
  | 'y' => some .y
  | 'z' => some .z
  | 'w' => some .w
  | _ => none

private def action? : Char → Option Action
  | '0' => some .omit
  | '1' => some .copy
  | '2' => some .pack
  | '3' => some .anti
  | _ => none

private structure Override where
  state : State
  action : Action
  valid : feasible state action = true

private def readPairs (seen : List Override) : List Char → Except String (List Override)
  | [] => .ok seen
  | [s] => .error ("-u: missing action after '" ++ toString s ++ "'")
  | s :: a :: rest => do
    let some st := state? s.toLower | throw ("-u: unknown state '" ++ toString s ++ "'")
    let some act := action? a | throw ("-u: expected action 0, 1, 2 or 3 after '" ++ toString s ++ "'")
    if h : feasible st act = true then
      readPairs (⟨st, act, h⟩ :: seen) rest
    else
      throw ("-u: no source item for action " ++ String.ofList [s, a])

/-- A mask cannot ask for a nonexistent side of an archive/disk pair. -/
abbrev Mask := (s : State) → { a : Action // feasible s a = true }

private def lookup (m : Mode) (s : State) : List Override → { a : Action // feasible s a = true }
  | [] => ⟨defaultAction m s, default_feasible m s⟩
  | ov :: rest =>
    if h : s = ov.state then ⟨ov.action, by simpa only [h] using ov.valid⟩
    else lookup m s rest

/-- Parse bare pairs, e.g. "q0r2", not a switch or a destination.
    The empty string denotes the unmodified command defaults. -/
def parseMask (m : Mode) (actionSpec : String) : Except String Mask := do
  let ovs ← readPairs [] actionSpec.toList
  return fun s => lookup m s ovs

structure Output where
  path : String
  primary : Bool
  actionSpec : String
  deriving Repr, BEq, DecidableEq, Inhabited

private def validPath (p : String) : Bool :=
  let last := (p.splitOn "/").getLast?.getD ""
  !last.isEmpty && last != "." && last != ".." && !p.contains (Char.ofNat 0)

/-- Conservative lexical collision check for output paths. This does not
    resolve a working directory, extension inference, hard links or symlinks. -/
private def destKey (p : String) : String := Id.run do
  let absolute := p.startsWith "/"
  let mut rev : List String := []
  for part in Seven.Match.components p do
    if part == ".." then
      match rev with
      | [] => if !absolute then rev := [".."]
      | x :: xs => rev := if x == ".." then ".." :: rev else xs
    else rev := part :: rev
  return (if absolute then "/" else "") ++ String.intercalate "/" rev.reverse

/-- The primary, if enabled, comes first. Named outputs follow in CLI order;
    each overrides the command defaults, not the primary mask. The first '!'
    ends the mask; the rest of the name is literal. No output is synthesized
    for a disabled primary. This is lexical planning, not a filesystem check. -/
def parseOutputs (o : Options) : Except String (List Output) := do
  if !validPath o.arc then throw "-u: expected a base archive file name"
  let mut primaryOn := true
  let mut primarySpec : Option String := none
  let mut extras : List Output := []
  let mut paths : Std.HashMap String Unit := {}
  paths := paths.insert (destKey o.arc) ()
  for sw in o.switches do
    if sw.toLower.startsWith "-u" then
      let arg := (sw.drop 2).toString
      if arg == "-" then
        if !primaryOn || primarySpec.isSome then throw "-u: duplicate or conflicting primary directive"
        primaryOn := false
      else
        match arg.splitOn "!" with
        | [] => throw "-u: invalid switch"
        | [raw] =>
          if !primaryOn then throw "-u: cannot configure a disabled primary"
          let spec := primarySpec.getD "" ++ raw
          let _ ← readPairs [] spec.toList
          primarySpec := some spec
        | raw :: first :: more =>
          let _ ← readPairs [] raw.toList
          let dest := String.intercalate "!" (first :: more)
          if !validPath dest then throw "-u: expected a file name after '!'"
          let k := destKey dest
          if paths.contains k then throw ("-u: duplicate archive destination: " ++ dest)
          paths := paths.insert k ()
          extras := ⟨dest, false, raw⟩ :: extras
  return (if primaryOn then [⟨o.arc, true, primarySpec.getD ""⟩] else []) ++ extras.reverse

structure Plan where
  /-- Disk items to encode, in disk order. In the opt-in anti-item API this
      also contains new markers (markers sourced from the archive come last). -/
  add : List Entry := []
  /-- Items copied from the original archive, in archive order. -/
  keep : List Entry := []
  /-- Items omitted by action 0, in archive order. Replacements are not deletes. -/
  removed : List Entry := []
  deriving Inhabited

/-- Compare the supplied modification times exactly. The Entry ABI does not
    record timestamp precision; if a codec truncates times, the caller should
    compare at that precision. A change of kind at a tied time is not 'same',
    even for a zero-byte file versus a directory. Payload bytes are not read. -/
def pairedState (arch disk : Entry) : State :=
  if disk.mtimeNs/100 < arch.mtimeNs/100 then .x
  else if arch.mtimeNs/100 < disk.mtimeNs/100 then .y
  else if arch.size == disk.size && arch.isDir == disk.isDir then .z
  else .w

private def modeFor : String → Except String Mode
  | "a" => .ok .add
  | "u" => .ok .update
  | "d" => .ok .delete
  | "rn" => .error "rn requires a rename plan, not an archive/disk selection"
  | cmd => .error ("no update policy for command: " ++ cmd)

private def isAnti (e : Entry) : Bool := e.props.contains ("Anti", "+")

private def antiMarker (e : Entry) : Entry :=
  { name := e.name, isDir := e.isDir, props := [("Anti", "+")] }

private def makePlan (allow7zAnti : Bool) (o : Options) (fmt : String)
    (old disk : List Entry) (actionSpec : String) : Except String Plan := do
  let mask ← parseMask (← modeFor o.cmd) actionSpec
  let supportsAnti := allow7zAnti && fmt.toLower == "7z"
  let antiError := if fmt.toLower != "7z" then "anti-items require the 7z format"
    else "anti-items require an anti-item capable 7z writer"
  if !supportsAnti && [State.p, .q, .r, .x, .y, .z, .w].any (fun s => (mask s).val == .anti) then
    throw antiError

  let insensitive := o.has "-ssc-"
  let key := fun (path : String) =>
    let n := Seven.Match.normalize path
    if insensitive then n.toLower else n
  let chosen := disk.map fun d => (key d.name, d)
  let mut fresh : Std.HashMap String Entry := {}
  for (k, d) in chosen do
    if fresh.contains k then throw ("ambiguous disk name: " ++ d.name)
    fresh := fresh.insert k d

  let mut oldActions : Std.HashMap String Action := {}
  let mut kept := []
  let mut removed := []
  let mut oldAntis := []
  for e in old do
    let k := key e.name
    if oldActions.contains k then throw ("ambiguous archive name: " ++ e.name)
    let d? := fresh[k]?
    let selected := d?.isSome || Seven.Match.selected o e.name
    let s := if !selected then State.p else (d?.map (pairedState e)).getD .q
    let a := (mask s).val
    oldActions := oldActions.insert k a
    match a with
    | .copy =>
      if !supportsAnti && isAnti e then throw (antiError ++ ": " ++ e.name)
      kept := e :: kept
    | .omit => removed := e :: removed
    | .anti => oldAntis := antiMarker e :: oldAntis
    | .pack => pure ()  -- emitted in disk order below

  let mut added := []
  for (k, d) in chosen do
    let prev := oldActions[k]?
    match prev.getD (mask .r).val with
    | .pack =>
      if isAnti d then throw ("disk item unexpectedly marked Anti: " ++ d.name)
      added := d :: added
    | .anti => if prev.isNone then added := antiMarker d :: added
    | _ => pure ()
  return { add := added.reverse ++ oldAntis.reverse, keep := kept.reverse, removed := removed.reverse }

/-- Plan one output without modifying either input. Supply archive-relative
    candidate names in the same namespace on both sides; exclude the archive
    file(s) from disk. Pairing honors -ssc-, keeps original payloads/names,
    and rejects ambiguous duplicate keys. Call parseOutputs first and pass
    each output's bare actionSpec against the *original* inventories.
    Action 3 (and copying an existing Anti marker) fails closed. -/
def plan (o : Options) (fmt : String) (old disk : List Entry) (actionSpec : String) :
    Except String Plan :=
  makePlan false o fmt old disk actionSpec

/-- Opt in only if the 7z writer encodes ("Anti", "+") as a real anti-item,
    not an empty regular item. Other formats still reject anti-items. -/
def planWithAnti (o : Options) (fmt : String) (old disk : List Entry) (actionSpec : String) :
    Except String Plan :=
  makePlan true o fmt old disk actionSpec

end Seven.UpdatePolicy

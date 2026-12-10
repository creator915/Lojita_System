import Argc.Types
import Argc.EvalBase
namespace Argc.EvalScan
open Argc.Types Argc.EvalBase

-- The four event lists and each pending value list are stored in reverse scan order.
structure Cursor where
  past : List Frame := []
  frame : Frame
  pending : Nat := 0
  revPos : List String := []
  numPos : Nat := 0
  separator : Option Nat := none
  index : Nat := 0
  cmdIndex : Nat := 0
  lastOpt : Option String := none
  literal : Bool := false
  deriving Inhabited

def strict (s : Script) (c : Cmd) := !c.opts.isEmpty || !(s.children c).isEmpty
def delegates (s : Script) (c : Cmd) :=
  !strict s c && c.args.length == 1 && (c.args.headD {}).terminated

def freeze (f : Frame) : Frame :=
  { f with uses := f.uses.reverse.map (fun u => {u with vals := u.vals.reverse}),
           specials := f.specials.reverse, symbols := f.symbols.reverse }

def enter (s : Script) (st : Cursor) (c : Cmd) : Cursor :=
  { past := freeze st.frame :: st.past, frame := {cmd := c}, literal := delegates s c,
    index := st.index, cmdIndex := st.index }

def defaultChild (s : Script) (c : Cmd) :=
  (s.children c).find? (fun sub => (sub.getMeta "default-subcommand").isSome)

def positional (st : Cursor) (word : String) : Cursor :=
  let n := st.numPos + 1
  let ps := st.frame.cmd.args
  let ended := (ps.getLast?.getD {}).terminated && n >= ps.length - 1
  { st with revPos := word :: st.revPos, numPos := n, literal := st.literal || ended, pending := 0 }

def special (st : Cursor) (sp : Special) : Cursor :=
  { st with frame := {st.frame with specials := sp :: st.frame.specials}, pending := 0 }

def optionParts (word : String) : String × Option String :=
  match word.splitOn "=" with
  | [] => (word, none)
  | [name] => (name, none)
  | name :: values => (name, some (String.intercalate "=" values))

def looksOption (c : Cmd) (word : String) : Bool :=
  let name := (optionParts word).1
  let minus := word.startsWith "-" && word != "-" && !word.startsWith "---"
  let plus := word.startsWith "+" && word != "+" && !word.startsWith "++" &&
    c.opts.any (fun p => p.longName.startsWith "+" || p.shortName.startsWith "+")
  (minus || plus) && !name.toList.any Char.isWhitespace

def optMatches (p : Param) (name : String) :=
  p.longName == name || (!p.shortName.isEmpty && p.shortName == name)

def prefixMatches (p : Param) (name : String) :=
  p.prefixed && ((!p.longName.isEmpty && name.startsWith p.longName) ||
    (!p.shortName.isEmpty && name.startsWith p.shortName))

def addUse (st : Cursor) (p : Param) (key : String) (assigned : Option String) : Cursor :=
  let count := if assigned.isSome || p.assigned then 0 else p.numArgs.2
  { st with pending := count, lastOpt := some (varOf p), frame := { st.frame with uses := ⟨p, key, assigned.toList⟩ :: st.frame.uses } }

def builtin? (c : Cmd) (name : String) : Option Special :=
  let userOpt := c.opts.find? (fun p => optMatches p name)
  if name == "-help" || name == "--help" ||
      (name == "-h" && (userOpt.map Param.id).getD "help" == "help") then some .help
  else if (c.path.isEmpty || (c.getMeta "version").isSome) &&
      (name == "-version" || name == "--version" ||
       (name == "-V" && (userOpt.map Param.id).getD "version" == "version")) then some .version
  else none

def symbol? (c : Cmd) (word : String) : Option (String × String) := do
  let ch ← word.toList.head?
  let sym ← c.metadata.find? fun (key, value) => key == "symbol" &&
    value.toList.head? == some ch
  let id := String.ofList ((sym.2.toList.drop 1).takeWhile (fun a => a != '[' && !a.isWhitespace))
  if id.isEmpty then none else some (id, String.ofList (word.toList.drop 1))

def combined? (s : Script) (st : Cursor) (key : String) : Option Cursor := do
  if !((s.root.getMeta "combine-shorts").isSome) || !(key.startsWith "-" || key.startsWith "+") ||
      key.startsWith "--" || key.startsWith "++" then
    none
  else
    let shorts := (key.toList.drop 1).map (fun x => "-" ++ String.singleton x)
    let first ← shorts.head?
    let sub := if st.numPos == 0 then findChild s st.frame.cmd first else none
    let st' := sub.elim st (enter s st)
    let names := if sub.isSome then shorts.drop 1 else shorts
    if names.isEmpty then none else
      names.foldlM (fun acc short => do
        let p ← acc.frame.cmd.opts.find? (fun param => optMatches param short)
        return addUse acc p short none) st'

/-- A word may select an implicit default command before matching one of its options.
    Every such reclassification crosses a proper child path. -/
def matchWord (s : Script) : Nat → Cursor → String → Cursor
  | depth, st, word => Id.run do
    let c := st.frame.cmd
    if st.literal then return positional st word
    if word == "--" then
      return { st with pending := 0, separator := some st.numPos, literal := true }
    let active := strict s c
    let (name, assigned) := if active then optionParts word else (word, none)
    if let some sp := builtin? c name then return special st sp
    if st.numPos == 0 then
      if let some sub := findChild s c word then return enter s st sub
    if active && looksOption c word then
      if let some p := c.opts.find? (fun p => optMatches p name) then
        return addUse st p name assigned
      if let some p := c.opts.find? (fun p => prefixMatches p name) then
        return addUse st p name assigned
      if assigned.isNone then
        if let some st' := combined? s st word then return st'
        if let some sym := symbol? c word then
          return {st with frame := {st.frame with symbols := sym :: st.frame.symbols}, pending := 0}
      if st.numPos == 0 then
        if let some sub := defaultChild s c then
          if let d+1 := depth then return matchWord s d (enter s st sub) word
      return special st (.unknown name)
    if active then
      if let some sym := symbol? c word then
        return {st with frame := {st.frame with symbols := sym :: st.frame.symbols}, pending := 0}
    if st.numPos == 0 then
      if let some sub := defaultChild s c then return positional (enter s st sub) word
    return positional st word

def advance (s : Script) (prior : Cursor) (word : String) : Cursor :=
  let st := {prior with index := prior.index + 1, lastOpt := none}
  if st.pending > 0 then
    match st.frame.uses with
    | u :: us =>
      if u.param.terminated || (!looksOption st.frame.cmd word && word != "--") then
        { st with
          pending := st.pending - 1
          lastOpt := some (varOf u.param)
          frame := { st.frame with uses := {u with vals := word :: u.vals} :: us } }
      else matchWord s s.cmds.length {st with pending := 0} word
    | [] => matchWord s s.cmds.length st word
  else matchWord s s.cmds.length st word

def scan (s : Script) (argv : List String) : Matched :=
  let init : Cursor := {frame := {cmd := s.root}, literal := delegates s s.root}
  let st := argv.foldl (advance s) init
  let finalSt :=
    if st.numPos == 0 && st.frame.uses.isEmpty && st.frame.specials.isEmpty then
      match defaultChild s st.frame.cmd with
      | some d => if d.fn.isEmpty then st else {enter s st d with separator := st.separator}
      | none => st
    else st
  { frames := finalSt.past.reverse, last := freeze finalSt.frame,
    pos := finalSt.revPos.reverse, separator := finalSt.separator,
    cmdIndex := finalSt.cmdIndex, lastOpt := finalSt.lastOpt }

end Argc.EvalScan

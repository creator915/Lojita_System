import LojitaCtx.Posix.Program
import LojitaCtx.Posix.Types
import Pier.Host
import Pier.Words
namespace Pier.Flow
open LojitaCtx.Posix Pier.Host Pier.Words

-- Shell-like control words are distinguished from arguments only at
-- command boundaries. A frame holds the dynamic part of a loop.
def markWords (ws : List String) (after : String) (line : Nat) : List Command :=
  match ws with
  | [] => []
  | w :: rest =>
    if ["then","else","if","elif","do","while","until","{","}"].contains w then
      ⟨[w],";",line⟩ :: markWords rest after line
    else [⟨ws,after,line⟩]

def mark (cmds : List Command) : Array Command :=
  (cmds.flatMap fun c => markWords c.words c.after c.line).toArray

def isLoop (w : String) : Bool := w == "for" || w == "while" || w == "until"

def wordAt (program : Array Command) (i : Nat) : String :=
  ((program[i]?.getD default).words.headD "")

-- Scan to the first alternative or closing marker at the original depth.
def jump (program : Array Command) (pc : Nat) (loop alternative : Bool) : Nat := Id.run do
  let mut depth := 0
  for i in [pc+1:program.size] do
    let w := wordAt program i
    if (if loop then isLoop w else w == "if") then depth := depth + 1
    if w == (if loop then "done" else "fi") then
      if depth == 0 then return i
      depth := depth-1
    if alternative && depth == 0 && (w == "else" || w == "elif") then return i
  return program.size

structure Frame where
  pc : Nat
  kind : String
  variableName : String := ""
  todo : List String := []
  deriving Inhabited

structure State where
  ctx : Context
  pc : Nat := 0
  stack : List Frame := []
  gate : String := ""
  pipe : Option Fd := none
  deriving Inhabited

structure Actions where
  expandList : Context → List String → Sys (List String)
  setVariable : Context → String → String → Context
  execute : Context → Command → Option Fd → Sys (Context × Option Fd)
  syntaxError : Context → Nat → String → Sys Context

def again (act : Actions) (st : State) (frame : Frame) (tail : List Frame) (stop : Nat) : State :=
  if frame.kind != "for" then {st with pc := frame.pc, stack := tail}
  else match frame.todo with
    | [] => {st with pc := stop+1, stack := tail}
    | v :: rest =>
      {st with pc := frame.pc+2, stack := {frame with todo := rest} :: tail,
               ctx := act.setVariable st.ctx frame.variableName v}

def step (act : Actions) (program : Array Command) (st : State) : Sys (State ⊕ Context) := do
  if st.ctx.exited || st.pc ≥ program.size then
    if let some fd := st.pipe then close fd
    return .inr st.ctx
  let pc := st.pc
  let cmd := program[pc]?.getD default
  let w := cmd.words.headD ""
  let ctx := st.ctx
  let next := {st with pc := pc+1, gate := ""}
  match w with
  | "if" | "fi" | "{" | "}" => return .inl next
  | "then" =>
    if ctx.code == 0 then return .inl next
    let dest := jump program pc false true
    return .inl {next with pc := dest+1, ctx := {ctx with code := 0}}
  | "else" | "elif" => return .inl {next with pc := jump program pc false false + 1}
  | "for" | "while" | "until" =>
    let stop := jump program pc true false
    if stop == program.size then
      return .inr (← act.syntaxError ctx cmd.line "end of file unexpected (expecting \"done\")")
    let mut frame : Frame := {pc, kind := w}
    if w == "for" then
      let name := cmd.words[1]?.getD ""
      if !identifier name then
        return .inr (← act.syntaxError ctx cmd.line "Bad for loop variable")
      let vals ← if cmd.words[2]? == some "in" then act.expandList ctx (cmd.words.drop 3)
        else pure ctx.args
      let v::vs := vals | return .inl {next with pc := stop+1, ctx := {ctx with code := 0}}
      frame := {frame with variableName := name, todo := vs}
      return .inl {next with stack := frame :: st.stack, ctx := act.setVariable ctx name v}
    return .inl {next with stack := frame :: st.stack}
  | "do" =>
    if let f :: tail := st.stack then
      if (f.kind == "while" && ctx.code != 0) || (f.kind == "until" && ctx.code == 0) then
        return .inl {next with pc := jump program pc true false + 1, stack := tail, ctx := {ctx with code := 0}}
    return .inl next
  | "done" | "break" | "continue" =>
    let frame::rest := st.stack | return .inl next
    let stop := if w == "done" then pc else jump program pc true false
    if w == "break" then return .inl {next with pc := stop+1, stack := rest}
    return .inl (again act next frame rest stop)
  | _ =>
    let skip := (st.gate == "&&" && ctx.code != 0) || (st.gate == "||" && ctx.code == 0)
    if skip then return .inl {next with gate := cmd.after}
    let (result,source) ← act.execute ctx cmd st.pipe
    let stop := result.errexit && result.code != 0 && !["&&","||","|"].contains cmd.after &&
                !["then","do"].contains (wordAt program (pc+1))
    return .inl {next with ctx := {result with exited := result.exited || stop},
                           gate := cmd.after, pipe := source}

def machine (act : Actions) (ctx : Context) (input : String) : PosixMachine CoreCaps State Context :=
  match tokenize input with
  | .error (line,msg) =>
    ⟨{ctx},fun _ => do return .inr (← act.syntaxError ctx line msg)⟩
  | .ok cmds => ⟨{ctx},step act (mark cmds)⟩

end Pier.Flow

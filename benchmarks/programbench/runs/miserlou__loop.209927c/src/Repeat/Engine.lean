import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import Repeat.Types
import Repeat.Host
import Repeat.Command
import Repeat.ShellFlags
import Repeat.ScriptFile
import Repeat.Predicate
import Repeat.Stage
import Repeat.Substitution
namespace Repeat.Engine
open LojitaCtx.Posix Repeat.Types Repeat.Host Repeat.Command

-- Continuations rather than recursion on strings: nested scripts, substitutions,
-- and conditional branches all run on the same small-step machine.
inductive Action where
  | subEnd (key : String) (oldStatus : Option Nat)
  | readLine (ifs : String) (raw escaped : Bool) (keys : List String) (rev : Bytes)
  | run (cmd : Cmd)
  | sourceText (cmd : String)
  | subText (cmd : String)
  | readScript (f : Frame) (prog : String) (rev : List Bytes)
  | unguard
  | checkExit
  | choose (onTrue onFalse : Option Cmd)
  | invert
  | exitFrame
  | restore (old : Frame)
  | closeRedirs (old : Files) (owned : List Fd)
  | invoke (args : List String) (assigns : Env)
  | stages (cmds : List Cmd)
  | pipeEnd (old : Frame) (fd : Fd) (child : Option Fd)
  | testLoop (untilZero : Bool) (cond body : Cmd) (lastStatus : Nat)
  | forValues (name : String) (values : List String) (body : Cmd)
  | loopTestAgain (untilZero : Bool) (cond body : Cmd)
  | loopForAgain (name : String) (values : List String) (body : Cmd)
  | endFn (origArgs : List String)
  | substitute (old : Frame) (fd : Fd) (key : String) (next : Cmd)

structure MachineState where
  frame : Frame
  todo : List Action
  serial : Nat := 0
  jobs : List Fd := []
  permanent : List Fd := []

private def schedule (m : MachineState) (actions : List Action) : MachineState :=
  {m with todo := actions ++ m.todo}

private def result (m : MachineState) (n : Nat) : MachineState :=
  {m with frame := {m.frame with status := n}}

private def emit (m : MachineState) (code : Nat) (stdout stderr : String) : Sys MachineState := do
  put m.frame.files.fout stdout
  put m.frame.files.ferr stderr
  return result m code

private def baseName (s : String) : String := (s.splitOn "/").getLastD s

def shellName (s : String) : Bool := ["sh","dash","bash","ash","ksh","zsh"].contains (baseName s)

private def shellText (m : MachineState) (s : Frame) (prog script zero : String) (argv : List String) : MachineState :=
  let env := setVar (setVar s.environment "IFS" " \t\n") "PPID" (toString s.procId)
  let f := {s with vars := env, args := argv, name := if zero.isEmpty then prog else zero, status := 0,guarded := 0,loopDepth := 0,functions := []}
  {m with frame := f, todo := .sourceText script :: .restore m.frame :: m.todo}

private def sourceFile (m : MachineState) (s : Frame) (prog file : String) (args : List String) : Sys MachineState := do
  let .ok fd ← openPath (absolute s.dir file) | emit m 2 "" (prog ++ ": 0: cannot open " ++ file ++ ": No such file\n")
  let bs ← contents fd
  release fd
  return shellText m s prog (decode bs) file args

private def shellCmd (m : MachineState) (s : Frame) (prog : String) (args : List String) : Sys MachineState := do
  let opts := Repeat.ShellFlags.parse true "" args
  let .ok o := opts | return ← emit m 2 "" (prog ++ ": 0: " ++ (match opts with | .error why => why | _ => "") ++ "\n")
  let s := {s with flags := o.flags}
  put s.files.fout o.stdout
  if o.command then
    match o.args with
    | [] => emit m 2 "" (prog ++ ": 0: -c requires an argument\n")
    | script::pos =>
      return shellText m s prog script (pos.headD prog) (pos.drop 1)
  else if let file :: pos := o.args then sourceFile m s prog file pos
  else return schedule m [.readScript s prog []]

private def changeDir (m : MachineState) (args : List String) : Sys MachineState := do
  let f := m.frame
  let target := match args.head? with
    | some "-" => (lookup f.vars "OLDPWD").getD ""
    | some p => p
    | none => (lookup f.vars "HOME").getD ""
  let dir := if target.isEmpty then f.dir else normPath (absolute f.dir target)
  let r ← FreeSys.call (PolyOp.getAttr (.stat (.atPath none (bytes dir) true))).toSys hFs
  if let .ok st := r then
    if st.kind == .directory then
      if args.head? == some "-" then put f.files.fout (dir ++ "\n")
      let fr := withAssigns f [("OLDPWD",f.dir),("PWD",dir)] true
      return {m with frame := {fr with dir, status := 0}}
  emit m 2 "" ("sh: 1: cd: can't cd to " ++ target ++ "\n")

private def sigNo (s : String) : Option Nat :=
  let ss := if s.startsWith "-" then (s.drop 1).toString else s
  let name := if ss.startsWith "SIG" then (ss.drop 3).toString else ss
  match name with
  | "TERM" => some 15 | "KILL" => some 9 | "INT" => some 2 | "HUP" => some 1
  | "USR1" => some 10 | "USR2" => some 12 | "QUIT" => some 3 | "PIPE" => some 13
  | "ABRT" => some 6 | "ALRM" => some 14 | _ => ss.toNat?

private def cmdEnv (m : MachineState) (s : Frame) (args : List String) : Option MachineState := Id.run do
  let empty := args.head? == some "-i" || args.head? == some "-"
  let (options,argv) := (args.drop (if empty then 1 else 0)).span (fun a => (assignment? a).isSome)
  if argv.isEmpty || (argv.headD "").startsWith "-" then return none
  let clean := if empty then {s with vars := [],exports := []} else s
  let f := withAssigns clean (options.filterMap assignment?) true
  return some {m with frame := f, todo := .invoke argv [] :: .restore m.frame :: m.todo}

private def envListing (env : Env) (pfx : String) : String :=
  let entries := env.mergeSort fun a b => a.1 <= b.1
  String.join (entries.map fun (k,v) => pfx ++ k ++ "='" ++ v.replace "'" "'\\''" ++ "'\n")

private def invoke (h : Hooks) (m : MachineState) (args : List String) (assigns : Env) : Sys MachineState := do
  let f := m.frame
  let s := withAssigns f assigns true
  if f.flags.contains 'x' then
    put f.files.ferr ((lookup f.vars "PS4").getD "+ " ++ String.intercalate " " (assigns.map (fun (k,v) => k ++ "=" ++ v) ++ args) ++ "\n")
  let name :: tail := args | return {m with frame := {withAssigns f assigns (f.flags.contains 'a') with status := f.lastSub.getD 0}}
  if let some (_,body) := f.functions.find? (fun kv => kv.1 == name) then
    return {m with frame := {s with args := tail}, todo := .run body :: .endFn f.args :: m.todo}
  if shellName name then return ← shellCmd m s name tail
  if baseName name == "env" then
    if let some next := cmdEnv m s tail then return next
  match name with
  | "exit" | "return" =>
    let value := match tail.head? with
      | none => some f.status
      | some a => a.toNat?
    if value.isNone then put f.files.ferr ("sh: 1: " ++ name ++ ": Illegal number: " ++ tail.headD "" ++ "\n")
    return {m with frame := {f with exited := name == "exit", returned := name == "return", status := value.getD 2 % 256}}
  | "break" | "continue" =>
    let lv := (tail.headD "1").toNat?.getD 0
    if lv == 0 then return ← emit m 2 "" ("sh: 1: " ++ name ++ ": Illegal number: " ++ tail.headD "" ++ "\n")
    return {m with frame := {f with jump := min lv f.loopDepth, continuing := name == "continue", status := 0}}
  | "cd" => return ← changeDir m tail
  | "pwd" => return ← emit m 0 (f.dir ++ "\n") ""
  | "export" | "readonly" =>
    if tail.isEmpty || tail == ["-p"] then return ← emit m 0 (envListing s.environment (name ++ " ")) ""
    let mut fr := withAssigns f assigns true
    for x in tail do
      if let some kv := assignment? x then fr := withAssigns fr [kv] true
      else if validName x && !fr.exports.contains x then fr := {fr with exports := x :: fr.exports}
    return {m with frame := {fr with status := 0}}
  | "unset" =>
    return {m with frame := {f with vars := f.vars.filter (!tail.contains ·.1), status := 0}}
  | "set" =>
    if tail.isEmpty then return ← emit m 0 (envListing f.vars "") ""
    match Repeat.ShellFlags.parse false f.flags tail with
    | .ok o =>
      put f.files.fout o.stdout
      return {m with frame := {f with flags := o.flags,args := if o.positional then o.args else f.args,status := 0}}
    | .error why =>
      put f.files.ferr ("sh: 1: set: " ++ why ++ "\n")
      return {m with frame := {f with exited := true,status := 2}}
  | "shift" =>
    let i := (tail.headD "1").toNat?.getD 1
    return {m with frame := {f with args := f.args.drop i, status := if i > f.args.length then 2 else 0}}
  | "wait" =>
    let mut status := 0
    for fd in m.jobs.reverse do status ← h.wait fd
    return {result m (if tail.isEmpty then 0 else status) with jobs := []}
  | "read" =>
    let (flags,keys) := tail.span (fun k => k.startsWith "-")
    if let some flag := flags.find? (fun a => a != "-r" && a != "--") then
      return ← emit m 2 "" ("sh: 1: read: Illegal option " ++ (flag.take 2).toString ++ "\n")
    if keys.isEmpty then return ← emit m 2 "" "sh: 1: read: arg count\n"
    let ifs := (lookup s.vars "IFS").getD " \t\n"
    return schedule m [.readLine ifs (flags.contains "-r") false keys []]
  | "eval" => return schedule m [.sourceText (String.intercalate " " tail)]
  | "." | "source" =>
    let file := tail.headD ""
    let .ok fd ← openPath (absolute f.dir file) | return ← emit m 2 "" ("sh: 1: .: cannot open " ++ file ++ ": No such file\n")
    let bs ← contents fd
    release fd
    return schedule m [.sourceText (decode bs)]
  | "exec" =>
    return if tail.isEmpty then result m 0 else schedule m [.invoke tail assigns,.exitFrame]
  | "command" | "builtin" =>
    if !(tail.headD "").startsWith "-" then return schedule m [.invoke tail assigns]
  | "kill" =>
    if tail.contains (toString f.procId) then
      let sig := if (tail.headD "").startsWith "-" then sigNo (tail.headD "") else some 15
      if sig == some 0 then return result m 0
      else
        let isRoot := f.procId == (← pid) && m.todo.all fun | .restore _ => false | _ => true
        let num := sig.getD 15
        if !isRoot then
          let label := match num with | 15 => "Terminated\n" | 9 => "Killed\n" | 3 => "Quit\n" | 1 => "Hangup\n" | _ => ""
          put f.files.ferr label
        return {m with frame := {f with status := if isRoot then 99 else 128+num,exited := true}}
  | _ => pure ()
  if let some (code,err) ← Repeat.Predicate.run f.dir args then return ← emit m code "" err
  if let some (code,out,err) := h.builtin args then
    put f.files.ferr err
    putBytes f.files.fout out
    return result m code
  if let some (path,script,opts) ← Repeat.ScriptFile.load s.dir s.environment name then
    let flags := (Repeat.ShellFlags.parse true "" opts).toOption.map (·.flags) |>.getD ""
    return shellText m {s with flags} name script path tail
  match ← h.start args s.environment f.dir f.files.fin f.files.fout f.files.ferr f.files.more with
  | .ok cfd => return result m (← h.wait cfd)
  | .error code => return result m code

private def pipeList : Cmd → List Cmd
  | .pipe a b => pipeList a ++ pipeList b
  | c => [c]

private def pipeline (h : Hooks) (m : MachineState) (a : Cmd) (rest : List Cmd) : Sys MachineState := do
  let f := m.frame
  let .ok (rd,wr) ← FreeSys.call (PolyOp.acquire (.pipe false true)).toSys hIo | return result m 2
  let child ← Stage.start a f {f.files with fout := wr}
  release wr
  return {m with frame := {f with files := {f.files with fin := rd}}, todo := .stages rest :: .pipeEnd f rd child :: m.todo}

private def guardCmd (m : MachineState) (c : Cmd) (tail : List Action) : MachineState :=
  {m with frame := {m.frame with guarded := m.frame.guarded+1},todo := .run c :: .unguard :: tail ++ m.todo}

private def perform (h : Hooks) (m : MachineState) (cmd : Cmd) : Sys MachineState := do
  let f := m.frame
  let key := "__LoopSub_" ++ toString m.serial
  if let some (script,next) := Substitution.command key cmd then
    let some fd ← privateFile | return result m 2
    return {m with frame := {f with files := {f.files with fout := fd}}, serial := m.serial+1, todo := .subText script :: .substitute f fd key next :: m.todo}
  match cmd with
  | .skip => return result m 0
  | .seq a b => return schedule m [.run a,.run b]
  | .andThen a b => return guardCmd m a [.choose (some b) none]
  | .orElse a b => return guardCmd m a [.choose none (some b)]
  | .branch c y n => return guardCmd m c [.choose (some y) (some n)]
  | .redirected rs body =>
    let some (files,own) ← redirs h f rs f.files [] | return result m 2
    return {m with frame := {f with files}, todo := .run body :: .closeRedirs f.files own :: m.todo}
  | .whileDo z c b => return guardCmd m c [.testLoop z c b 0]
  | .forIn name values b =>
    let vals ← match values with
      | some ws => (·.flatten) <$> ws.mapM (expandArg h f)
      | none => pure f.args
    return schedule (result m 0) [.forValues name vals b]
  | .caseOf word clauses =>
    let v := (h.scalar f.wordsEnv f.status word).toOption.getD ""
    for (pats,b) in clauses do
      if pats.any (fun pat =>
         let p := (h.scalar f.wordsEnv f.status pat).toOption.getD ""
         if pat.startsWith "'" || pat.startsWith "\"" then v == p else globMatch p v) then
        return schedule m [.run b]
    return result m 0
  | .background cmd =>
    if let some fd ← Stage.start cmd f f.files then
      return {result m 0 with jobs := fd::m.jobs}
    else return result m 2
  | .declareFn name body =>
    return {m with frame := {f with functions := (name,body)::f.functions, status := 0}}
  | .group c => return schedule m [.run c,.restore f,.checkExit]
  | .neg a => return guardCmd m a [.invert]
  | .pipe a b => return schedule m [.stages (pipeList a ++ pipeList b),.checkExit]
  | .simple words rs =>
    let exp ← expandCommand h f words
    match exp with
    | .error err =>
      put f.files.ferr err
      return {m with frame := {f with exited := true,status := 2}}
    | .ok (sf,assigns,argv) =>
      let some (files,own) ← redirs h sf rs f.files [] | return result m 2
      if argv == ["exec"] && !rs.isEmpty then
        return {m with frame := {sf with files,status := 0},permanent := own ++ m.permanent}
      let after := if rs.isEmpty then .checkExit :: m.todo else .closeRedirs f.files own :: .checkExit :: m.todo
      return {m with frame := {sf with files}, todo := .invoke argv assigns :: after}

private def assignInput (ifs : String) (text : List Char) (env : Env) : List String → Env
  | [] => env
  | [k] =>
    let cs := ((text.dropWhile (fun c => c.isWhitespace && ifs.contains c)).reverse.dropWhile
               (fun c => c.isWhitespace && ifs.contains c)).reverse
    setVar env k (String.ofList cs)
  | k :: ks =>
    let (cs,rest) := (text.dropWhile (fun c => c.isWhitespace && ifs.contains c)).span (!ifs.contains ·)
    assignInput ifs (rest.drop 1) (setVar env k (String.ofList cs)) ks

private def readByte (m : MachineState) (ifs : String) (raw escaped : Bool) (keys : List String) (rev : Bytes) : Sys MachineState := do
  let r : Ret ByteArray ← FreeSys.call (PolyOp.observe (.stream m.frame.files.fin 1 none)).toSys hIo
  let b := match r with | .ok ba => ba.data[0]? | _ => none
  if let .err .EINTR := r then return schedule m [.readLine ifs raw escaped keys rev]
  if b.isNone || (b == some 10 && !escaped) then
    let vars := assignInput ifs (decode rev.reverse).toList m.frame.vars keys
    return {m with frame := {m.frame with vars, status := if b.isNone then 1 else 0}}
  let c := b.getD 0
  if c == 0 || (escaped && c == 10) then return schedule m [.readLine ifs raw false keys rev]
  if !raw && !escaped && c == 92 then return schedule m [.readLine ifs raw true keys rev]
  return schedule m [.readLine ifs raw false keys (c::rev)]

private def act (h : Hooks) (m : MachineState) (a : Action) : Sys MachineState := do
  let f := m.frame
  match a with
  | .unguard => return {m with frame := {f with guarded := f.guarded-1}}
  | .checkExit =>
    if f.flags.contains 'e' && f.guarded == 0 && f.status != 0 then return {m with frame := {f with exited := true}}
    else return m
  | .subEnd key oldStatus =>
    return {m with frame := {f with vars := f.vars.filter (fun kv => kv.1 != key),lastSub := oldStatus}}
  | .endFn args => return {m with frame := {f with args, returned := false}}
  | .loopTestAgain z c body =>
    let st := {m with frame := {f with loopDepth := f.loopDepth-1, jump := f.jump-1}}
    if f.exited || f.returned || f.jump > 1 || (f.jump == 1 && !f.continuing) then return st
    return guardCmd st c [.testLoop z c body f.status]
  | .loopForAgain name vals body =>
    let st := {m with frame := {f with loopDepth := f.loopDepth-1, jump := f.jump-1}}
    if f.exited || f.returned || f.jump > 1 || (f.jump == 1 && !f.continuing) then return st
    return schedule st [.forValues name vals body]
  | .restore old => return {m with frame := {old with status := f.status}}
  | .closeRedirs orig own => closeMany own; return {m with frame := {f with files := orig}}
  | .pipeEnd old fd child =>
    release fd
    if let some ch := child then let _ ← h.wait ch; pure ()
    return {m with frame := {old with status := f.status}}
  | .substitute old fd key next =>
    let bs ← contents fd
    release fd
    let value := String.ofList (((decode bs).toList.reverse.dropWhile (· == '\n')).reverse.filter (· != Char.ofNat 0))
    return {m with frame := {old with vars := setVar old.vars key value,lastSub := some f.status}, todo := .run next :: .subEnd key old.lastSub :: m.todo}
  | _ =>
    if f.exited || f.returned || f.jump > 0 then return m
    match a with
    | .readLine ifs raw escaped keys rev => readByte m ifs raw escaped keys rev
    | .testLoop z cond body last =>
      if (f.status == 0) != z then
        return schedule {m with frame := {f with loopDepth := f.loopDepth+1}} [.run body,.loopTestAgain z cond body]
      else return result m last
    | .forValues _ [] _ => return m
    | .forValues name (v :: vs) body =>
      let fr := {f with vars := setVar f.vars name v, loopDepth := f.loopDepth+1}
      return schedule {m with frame := fr} [.run body,.loopForAgain name vs body]
    | .run c => if f.flags.contains 'n' then pure (result m 0) else perform h m c
    | .subText script =>
      match h.prepared script with
      | .ok c => return schedule m [.run c]
      | .error err => emit m 2 "" err
    | .readScript sf prog rev =>
      let r : Ret ByteArray ← FreeSys.call (PolyOp.observe (.stream sf.files.fin 65536 none)).toSys hIo
      if let .ok ba := r then
        if !ba.isEmpty then return schedule m [.readScript sf prog (ba.data.toList :: rev)]
      return shellText m sf prog (decode rev.reverse.flatten) prog []
    | .sourceText script =>
      match h.parse script with
      | .ok c => return schedule m [.run c]
      | .error err => emit m 2 "" err
    | .choose y n =>
      let cmd := if f.status == 0 then y else n
      return match cmd with | some c => schedule m [.run c] | none => m
    | .invert => return result m (if f.status == 0 then 1 else 0)
    | .exitFrame => return {m with frame := {f with exited := true}}
    | .invoke args assigns => invoke h m args assigns
    | .stages [] => return result m 0
    | .stages [c] => return schedule m [.run c]
    | .stages (c::rest) => pipeline h m c rest
    | _ => return m

def run (h : Hooks) (cmd : Except String Cmd) (f : Frame) : PosixMachine CoreCaps MachineState Nat :=
  let initial := match cmd with | .ok c => [Action.run c] | .error _ => []
  ⟨{frame := f,todo := initial}, fun st => do
    match cmd with
    | .error msg => put f.files.ferr msg; return .inr 2
    | .ok _ =>
      match st.todo with
      | [] =>
        closeMany st.permanent
        for job in st.jobs do let _ ← h.wait job; pure ()
        return .inr st.frame.status
      | a :: as => return .inl (← act h {st with todo := as} a)⟩

end Repeat.Engine

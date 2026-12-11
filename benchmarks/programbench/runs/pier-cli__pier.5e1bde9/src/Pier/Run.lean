import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import LojitaCtx.Oracle.PosixFunctor
import Pier.Types
import Pier.Host
import Pier.Words
import Pier.Flow
namespace Pier.Run
open LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle Pier.Types Pier.Host Pier.Words

-- The execution layer interprets control/expansion itself. External utilities
-- get a resolved executable and a vector of words, not a command string.
structure Ports where
  input : Fd := 0
  output : Fd := 1
  error : Fd := 2
  owned : List Fd := []
  deriving Inhabited

def Ports.get (p : Ports) (n : Nat) := if n == 0 then p.input else if n == 2 then p.error else p.output

def Ports.set (p : Ports) (n fd : Nat) : Ports :=
  if n == 0 then {p with input := fd}
  else if n == 2 then {p with error := fd}
  else {p with output := fd}

def writeText (fd : Fd) (s : String) : Sys Unit := do
  if s != "" then
    let _ ← FreeSys.call (PolyOp.mutate (.stream fd s.toUTF8 none)).toSys hIo
  return ()

def capture : Sys (Option Fd) := do
  let some (path,fd) ← tmpFile "/tmp" | return none
  unlink path
  return some fd

def rewind (fd : Fd) : Sys Unit := do
  let _ ← FreeSys.call (PolyOp.setAttr (.seek fd 0 .set)).toSys hIo
  return ()

def cwd : Sys String := do
  let .ok s ← FreeSys.call (PolyOp.getAttr .cwd).toSys hFs | return ""
  return str s

def setEnv (env : Env) (name value : String) : Env :=
  (name,value) :: env.filter (fun e => e.1 != name)

def assign (ctx : Context) (key value : String) (exported : Bool) : Context :=
  if exported || (ctx.env.lookup key).isSome then
    {ctx with env := setEnv ctx.env key value, localVars := ctx.localVars.filter (fun e => e.1 != key)}
  else {ctx with localVars := setEnv ctx.localVars key value}

def assignment (s : String) : Option (String × String) := do
  let name :: rest := s.splitOn "=" | none
  if rest.isEmpty || !identifier name then none else some (name, String.intercalate "=" rest)

def echoText (args : List String) : String := Id.run do
  let noNewline := args.head? == some "-n"
  let input := String.intercalate " " (if noNewline then args.tail else args)
  let mut escaped := false
  let mut acc := ""
  let mut skip := 0
  let chars := input.toList.toArray
  for i in [:chars.size] do
    if skip > 0 then
      skip := skip - 1
      continue
    let c := chars[i]?.getD ' '
    if escaped then
      escaped := false
      match c with
      | 'c' => return acc
      | 'a' => acc := acc.push '\x07'
      | 'b' => acc := acc.push '\x08'
      | 'e' => acc := acc.push '\x1b'
      | 'f' => acc := acc.push '\x0c'
      | 'n' => acc := acc.push '\n'
      | 't' => acc := acc.push '\t'
      | 'r' => acc := acc.push '\r'
      | 'v' => acc := acc.push '\x0b'
      | '\\' => acc := acc.push '\\'
      | '0' | '1' | '2' | '3' | '4' | '5' | '6' | '7' =>
        let start := if c == '0' then i+1 else i
        let oct := ((chars.extract start (start+3)).toList.takeWhile fun d => '0' ≤ d && d ≤ '7')
        skip := start + oct.length - i - 1
        acc := acc.push (Char.ofNat ((oct.foldl (fun x d => x*8+d.toNat-48) 0)%256))
      | _ => acc := (acc.push '\\').push c
    else if c == '\\' then escaped := true else acc := acc.push c
  if escaped then acc := acc.push '\\'
  return if noNewline then acc else acc.push '\n'

def diagnostic (ctx : Context) (p : Ports) (line : Nat) (message : String) (code : Nat) : Sys Context := do
  writeText p.error (ctx.name ++ ": " ++ toString line ++ ": " ++ message ++ "\n")
  return {ctx with code}

def readVar (ctx : Context) (p : Ports) (args : List String) : Sys Context := do
  let names := args.filter (!·.startsWith "-")
  let text ← if p.input == 0 && !ctx.readAhead.isEmpty then pure ctx.readAhead else do
    let .ok ba ← FreeSys.call (PolyOp.observe (.stream p.input 65536 none)).toSys hIo
      | return {ctx with code := 1}
    pure (str ba.data.toList)
  let lines := text.splitOn "\n"
  let fields := splitFields (lines.headD "")
  let mut s := {ctx with readAhead := if p.input == 0 then String.intercalate "\n" lines.tail else ctx.readAhead}
  for (name,i) in names.zipIdx do
    let v := if i+1 == names.length then String.intercalate " " (fields.drop i) else fields[i]?.getD ""
    s := assign s name v false
  return {s with code := if text.contains '\n' then 0 else 1}

def isInterpreter (name : String) : Bool :=
  ["sh","bash","dash","ash","ksh","zsh","fish","csh","tcsh"].contains ((name.splitOn "/").getLast?.getD "")

abbrev Nested := Context → Ports → String → Sys Context

def utility (ctx : Context) (p : Ports) (line : Nat) (name : String) (args : List String) : Sys Context := do
  match ← spawn ctx.env name args p.input p.output p.error with
  | .ok fd => return {ctx with code := ← reap fd}
  | .err .EACCES => diagnostic ctx p line (name ++ ": Permission denied") 126
  | _ => diagnostic ctx p line (name ++ ": not found") 127

-- Account for the builtin's option processing and reuse of format strings
-- before sending a printf invocation directly to the POSIX utility.
def formatOutput (ctx : Context) (p : Ports) (line : Nat) (args : List String) : Sys Context := do
  let explicitEnd := args.head? == some "--"
  let fmt :: values := (if explicitEnd then args.tail else args)
    | return ← diagnostic ctx p line "printf: usage: printf format [arg ...]" 2
  if !explicitEnd && fmt.startsWith "-" && fmt.length > 1 then
    return ← diagnostic ctx p line ("printf: Illegal option " ++ (fmt.take 2).toString) 2
  let fmt := (fmt.replace "\\x" "\\\\x").replace "\\c" "\\\\c"
  let plain := fmt.replace "%%" ""
  if plain.endsWith "%" || plain.contains "%q" then
    let bad := if plain.contains "%q" then "%q" else "%"
    let first := ((fmt.splitOn bad).headD "")
    if first != "" then
      let _ ← utility ctx p line "printf" ("--" :: first :: (if first.contains "%" then values else []))
    let why := if bad == "%" then "missing format character" else "%q: invalid directive"
    return ← diagnostic ctx p line ("printf: " ++ why) 2
  let values := if plain.contains "%" then values else []
  utility ctx p line "printf" ("--" :: fmt :: values)

def invoke (nest : Nested) (ctx : Context) (p : Ports) (line : Nat) (argv : List String) : Sys Context := do
  let s := {ctx with code := 0}
  let name :: args := argv | return s
  match name with
  | "echo" => writeText p.output (echoText args); return s
  | "printf" => return ← formatOutput s p line args
  | "true" | ":" => return s
  | "false" => return {s with code := 1}
  | "exit" | "return" =>
    let val := args.headD (toString ctx.code)
    let some n := val.toNat?
      | return ← diagnostic {s with exited := true} p line (name ++ ": Illegal number: " ++ val) 2
    return {s with code := n % 256, exited := true}
  | "pwd" => writeText p.output ((← cwd) ++ "\n"); return s
  | "cd" =>
    let dir := args.headD ((ctx.get "HOME").getD "")
    let old ← cwd
    match ← FreeSys.call (PolyOp.setAttr (.chdir (.path (b dir)))).toSys hFs with
    | .ok _ => return assign (assign s "OLDPWD" old true) "PWD" (← cwd) true
    | _ => return ← diagnostic s p line ("cd: can't cd to " ++ dir) 2
  | "shift" =>
    let n := ((args.headD "1").toNat?).getD 1
    if n > s.args.length then return ← diagnostic {s with exited := true} p line "shift: can't shift that many" 2
    return {s with args := s.args.drop n}
  | "set" =>
    if args.head? == some "--" then return {s with args := args.tail}
    return {s with errexit := (args.contains "-e" || s.errexit) && !args.contains "+e"}
  | "export" | "unset" =>
    let mut next := s
    for x in args do
      if name == "unset" then
        next := {next with env := next.env.filter (·.1 != x), localVars := next.localVars.filter (·.1 != x)}
      else
        let (k,v) := (assignment x).getD (x,(next.get x).getD "")
        next := assign next k v true
    return next
  | "read" => return ← readVar s p args
  | _ =>
    let (program,params) := if ["env","/usr/bin/env","/bin/env"].contains name && isInterpreter (args.headD "") then
        (args.headD "",args.tail) else (name,args)
    if isInterpreter program then
      let rest := params.dropWhile (fun a => a.startsWith "-" && !a.contains 'c')
      if (rest.headD "").startsWith "-" && (rest.headD "").contains 'c' then
        let old ← cwd
        let inside : Context := {name := rest[2]?.getD program, env := ctx.env, args := rest.drop 3}
        let result ← nest inside p (rest[1]?.getD "")
        let _ ← FreeSys.call (PolyOp.setAttr (.chdir (.path (b old)))).toSys hFs
        return {s with code := result.code}
      return ← diagnostic ctx p line (name ++ ": not found") 127
    match ← spawn ctx.env name args p.input p.output p.error with
    | .ok fd => return {s with code := ← reap fd}
    | .err .EACCES => diagnostic ctx p line (name ++ ": Permission denied") 126
    | _ => diagnostic ctx p line (name ++ ": not found") 127

def redirection (op : String) : Option (Nat × String) := do
  let first := op.toList.head?.getD ' '
  let key := if first.isDigit then (op.drop 1).toString else op
  if ![">",">>","<",">&","<&"].contains key then none
  else some (if first.isDigit then first.toNat-48 else if key.startsWith "<" then 0 else 1, key)

def redirect (p : Ports) (n : Nat) (op path : String) : Sys (Except String Ports) := do
  if op.endsWith "&" then
    let some k := path.toNat? | return .error "Bad fd number"
    return .ok (p.set n (p.get k))
  let flags : OpenFlags := if op == "<" then {} else
    {access := .writeOnly, create := true, trunc := op == ">", append := op == ">>"}
  match ← openPath path flags with
  | .ok fd => return .ok {p.set n fd with owned := fd :: p.owned}
  | .err e =>
    let verb := if op == "<" then "open " else "create "
    return .error ("cannot " ++ verb ++ path ++ ": " ++ osText e)
  | _ => return .error "Resource temporarily unavailable"

-- One dynamic-programming row per pattern symbol; no recursive
-- backtracking when several wildcard parts are adjacent.
def matchesName (pat name : String) : Bool := Id.run do
  if name.startsWith "." && !pat.startsWith "." then return false
  let chars := name.toList
  let mut dp := true :: List.replicate chars.length false
  for c in pat.toList do
    if c == '*' then
      let mut any := false
      let mut rev := []
      for hit in dp do
        any := any || hit
        rev := any :: rev
      dp := rev.reverse
    else
      dp := false :: List.zipWith (fun hit d => hit && (c == '?' || d == c)) dp chars
  return dp.getLast?.getD false

def glob (word : String) : Sys (List String) := do
  if !word.contains '*' && !word.contains '?' then return [word]
  let parts := word.splitOn "/"
  let pat := parts.getLast?.getD ""
  let base := if parts.length == 1 then "" else String.intercalate "/" parts.dropLast ++ "/"
  let .ok fd ← openPath (if base == "" then "." else base) {directory := true} | return [word]
  let result ← FreeSys.call (PolyOp.observe (.dirEntries fd 4096)).toSys hFs
  close fd
  let .ok entries := result | return [word]
  let names := entries.filterMap fun e =>
    let name := str e.name
    if name != "." && name != ".." && matchesName pat name then some (base ++ name) else none
  return if names.isEmpty then [word] else names.mergeSort

def arguments (ctx : Context) (sub : String → Sys String) (words : List String) : Sys (List String) := do
  let mut args := []
  for word in words do
    let fields ← expand ctx sub word
    if word.contains '"' || word.contains '\'' || word.contains '\\' then
      args := args ++ fields
    else
      for field in fields do args := args ++ (← glob field)
  return args

def simple (nest : Nested) (sub : String → Sys String) (ctx : Context) (cmd : Command) (ports : Ports) : Sys Context := do
  let mut p := ports
  let mut pending : Option (Nat × String) := none
  let mut args := []
  let mut vars := []
  for word in cmd.words do
    if let some (n,op) := pending then
      let file := String.intercalate " " (← expand ctx sub word true)
      match ← redirect p n op file with
      | .error msg =>
        for f in p.owned do close f
        return ← diagnostic ctx ports cmd.line msg 2
      | .ok q => p := q
      pending := none
    else if let some redir := redirection word then pending := some redir
    else if args.isEmpty && (assignment word).isSome then
      if let some (key,raw) := assignment word then
        let v := String.intercalate " " (← expand ctx sub raw true)
        vars := (key,v) :: vars
    else
      args := args ++ (← arguments ctx sub [word])
  let assigned := vars.reverse.foldl (fun s (k,v) => assign s k v (!args.isEmpty)) ctx
  let neg := args.head? == some "!"
  if neg then args := args.tail
  let exec := args.head? == some "exec"
  let next ← if pending.isSome then diagnostic ctx p cmd.line "Syntax error: end of file unexpected" 2
    else invoke nest assigned p cmd.line (if exec || args.head? == some "command" then args.tail else args)
  for fd in p.owned do close fd
  let next := if vars.isEmpty || args.isEmpty then next else {next with env := ctx.env, localVars := ctx.localVars}
  return {next with code := if neg then (if next.code == 0 then 1 else 0) else next.code,
                    exited := next.exited || exec}

def substitute (nest : Nested) (p : Ports) (ctx : Context) (inner : String) : Sys String := do
  let some fd ← capture | return ""
  let old ← cwd
  let _ ← nest ctx {p with output := fd, owned := []} inner
  let _ ← FreeSys.call (PolyOp.setAttr (.chdir (.path (b old)))).toSys hFs
  let data ← FreeSys.call (PolyOp.observe (.stream fd 1048576 (some 0))).toSys hIo
  close fd
  let .ok ba := data | return ""
  return String.ofList (((str ba.data.toList).toList.reverse.dropWhile (· == '\n')).reverse)

def actions (nest : Nested) (p : Ports) : Flow.Actions where
  expandList := fun ctx ws => arguments ctx (substitute nest p ctx) ws
  setVariable := fun s k v => assign s k v false
  syntaxError := fun s l msg => diagnostic s p l ("Syntax error: " ++ msg) 2
  execute := fun ctx cmd source => do
    let pipe ← if cmd.after == "|" then capture else pure none
    let here := {p with input := source.getD p.input, output := pipe.getD p.output, owned := []}
    let result ← simple nest (substitute nest here ctx) ctx cmd here
    if let some fd := source then close fd
    if let some fd := pipe then rewind fd
    return (result,pipe)

-- Substitutions are finite subcomputations of a word, whereas the outer
-- instruction stream below can iterate across machine rounds indefinitely.
def nested (depth : Nat) : Nested :=
  fun ctx p code => do
    match depth with
    | 0 => return {ctx with code := 2}
    | n+1 =>
      let machine := Flow.machine (actions (nested n) p) ctx code
      let mut state := machine.init
      for _ in [:(code.length + 2) * (ctx.args.length + 2)] do
        match ← machine.step state with
        | .inr result => return result
        | .inl next => state := next
      if let some fd := state.pipe then close fd
      return {state.ctx with code := 2}

def target (env : Env) (cfg : Config) (sc : Script) (args : List String) : List String :=
  let defaults := [(env.lookup "SHELL").getD "/bin/sh", "-c"]
  let pre := cfg.interpreter.getD defaults
  let pre := if ["env","/usr/bin/env","/bin/env"].contains (pre.headD "") &&
                isInterpreter (pre[1]?.getD "") then pre.tail else pre
  pre ++ (sc.command :: sc.name :: args)

abbrev Initial := Except Errno (Nat ⊕ (Context × String))

def start (env : Env) (cfg : Config) (sc : Script) (args : List String) (err : Fd) : Sys Initial := do
  if sc.command.startsWith "#!" then return .error .EACCES
  let interpreter :: params := target env cfg sc args | return .error .ENOENT
  if !isInterpreter interpreter then
    match ← spawn env interpreter params 0 1 err with
    | .ok fd => return .ok (.inl (← reap fd))
    | .err e => return .error e
    | _ => return .error .EIO
  if let .err e ← resolve env interpreter then return .error e
  let flags := params.takeWhile (fun s => s.startsWith "-" && !s.contains 'c')
  let rest := params.drop flags.length
  let commandLine := (rest.headD "").startsWith "-" && (rest.headD "").contains 'c'
  let name := if commandLine then rest[2]?.getD interpreter else rest.headD ""
  let actualArgs := if commandLine then rest.drop 3 else rest.drop 1
  let code ← if commandLine then pure (rest[1]?.getD "") else do
    let .ok fd ← openPath name {} | do
      if interpreter.endsWith "bash" then
        writeText err (interpreter ++ ": " ++ name ++ ": No such file or directory\n")
        return .ok (.inl 127)
      writeText err (interpreter ++ ": 0: cannot open " ++ name ++ ": No such file\n")
      return .ok (.inl 2)
    let data ← FreeSys.call (PolyOp.observe (.stream fd 1048576 none)).toSys hIo
    close fd
    let .ok bs := data | return .ok (.inl 2)
    pure (str bs.data.toList)
  let errexit := (params.take (flags.length+1)).any (·.contains 'e')
  let info ← FreeSys.call (PolyOp.getAttr .sysInfo).toSys hEnv
  let vars := match info with
    | .ok pr => [("$",toString pr.pid), ("PPID",toString pr.ppid)]
    | _ => []
  let ctx : Context := {name, args := actualArgs, env := setEnv env "PWD" (← cwd), localVars := vars, errexit}
  return .ok (.inr (ctx,code))

def runProgram (err : Fd) (initial : Initial) :=
  PosixMachine.doneOr (A := Except Errno Nat) <| match initial with
  | .error e => .inl (.error e)
  | .ok (.inl code) => .inl (.ok code)
  | .ok (.inr (ctx,code)) =>
    let program := Flow.machine (actions (nested (code.length + 1)) {error := err}) ctx code
    .inr (program.map fun result => .ok result.code)

def execute (env : Env) (cfg : Config) (sc : Script) (args : List String) (verbose : Bool) :=
  let rule := "-------------------------\n"
  let intro := if verbose then "Starting script \"" ++ sc.name ++ "\"\n" ++ rule else ""
  let outro := if verbose then rule ++ "Script complete\n" else ""
  if !sc.command.startsWith "#!" && cfg.interpreter == some [] then
    PosixMachine.doneOr (.inl {panicReport "52:44" "index out of bounds: the len is 0 but the index is 0" with out := intro})
  else if (target env cfg sc args).any (·.contains '\x00') then
    PosixMachine.doneOr (.inl {fail "Command execution failed with: nul byte found in provided data" with out := intro})
  else PosixMachine.doneOr <| .inr <| (emit 1 intro).andThen <|
    (PosixMachine.ofFree capture).bind fun captured =>
      let err := captured.getD 2
      ((PosixMachine.ofFree (start env cfg sc args err)).bind (runProgram err)).bind fun status =>
        let getErrors := FsLib.withFd hIo (if captured.isSome then do
              rewind err
              return .ok err
            else pure (.err .EBADF)) fun fd => (readAll hIo {fd}).map Prod.fst
        getErrors.map fun bytes =>
          let errors := match bytes with
            | .ok bs => if bs.isEmpty then "" else str bs ++ "\n"
            | _ => ""
          match status with
          | .error e => fail ("Command execution failed with: " ++ osError e)
          | .ok code => {out := outro, code := UInt32.ofNat code, err := errors}

end Pier.Run

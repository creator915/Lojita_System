import Argc.Process
import Argc.Words
import Argc.Front
import Argc.Actions
import Argc.Types
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Errno
namespace Argc.Runner

open Argc.Types Argc.Actions Argc.Front Argc.Words LojitaCtx.Posix

abbrev Continue := ShState → Job
abbrev Callable := ShState → Loc → String → List String → Continue → Job
abbrev EvalScript := String → String → List String → Env → String

private def runnerEnv (s : ShState) : Env :=
  ("PWD",s.cwd) :: (s.vals.filter (fun p => p.1 != "PWD" && s.exports.contains p.1)).map (fun (k,v) => (k,v.head?.getD ""))

private def code (n : Nat) := UInt32.ofNat (n % 256)
private def say (fd : Nat) (t : String) (job : Job) : Job := .ask (.display fd t) (fun _ => job)

private def shError (s : ShState) (loc : Loc) (msg : String) :=
  s.path ++ ": line " ++ toString loc.lineNo ++ ": " ++ msg ++ "\n"

private abbrev Target := String × Bool

-- Decide which tokens are operators before expanding their values.
private def getRedir (s : ShState) (raw : List String) : List String × Nat × Option Target := Id.run do
  let mut rev := []
  let mut fd := 1
  let mut dest : Option Target := none
  let mut pending : Option Bool := none
  for r in raw do
    if let some append := pending then
      dest := some (expandOne s r, append)
      pending := none
    else if r == ">&2" || r == "1>&2" then fd := 2
    else if r == ">" || r == "1>" then pending := some false
    else if r == ">>" || r == "1>>" then pending := some true
    else if r.startsWith ">>" then dest := some (expandOne s (r.drop 2).toString,true)
    else if r.startsWith ">" then dest := some (expandOne s (r.drop 1).toString,false)
    else rev := (expandWord s r).reverse ++ rev
  return (rev.reverse,fd,dest)

private def writeCmd (s : ShState) (fd : Nat) (dest : Option Target) (val : String) (next : Continue) : Job :=
  if let some (p,append) := dest then
    let path := joinPath s.cwd p
    let finish : Ret Unit → Job := fun | .ok _ => next s | _ => next {s with status := 1}
    if append then .ask (.writeAs path val 0o666 .append) finish else .ask (.save path val 0o666) finish
  else say fd val (next s)

private def testAtom (s : ShState) (args : List String) (next : Bool → Job) : Job :=
  let ps := if args.head? == some "!" then args.drop 1 else args
  let next := fun b => next (if ps.length != args.length then !b else b)
  match ps with
  | [u] => next (!u.isEmpty)
  | ["-n",u] => next (!u.isEmpty)
  | ["-z",u] => next u.isEmpty
  | [test,u] => if ["-d","-f","-e","-s","-x"].contains test then
      .ask (.stat (joinPath s.cwd u)) fun
        | .ok st => next (if test == "-d" then st.kind == .directory else if test == "-f" then st.kind == .regular else if test == "-s" then st.size > 0 else if test == "-x" then (st.mode &&& 0o111) != 0 else true)
        | _ => next false
    else next false
  | [a,op,b] => next (match op with
    | "=" | "==" => a == b | "!=" => a != b | "-eq" => a.toInt? == b.toInt?
    | "-ne" => a.toInt? != b.toInt? | "-lt" => a.toInt?.getD 0 < b.toInt?.getD 0
    | "-le" => a.toInt?.getD 0 ≤ b.toInt?.getD 0 | "-gt" => a.toInt?.getD 0 > b.toInt?.getD 0
    | "-ge" => a.toInt?.getD 0 ≥ b.toInt?.getD 0 | _ => false)
  | _ => next false

private def testCond (s : ShState) (args : List String) (k : Bool → Job) : Job :=
  let orLoop := (args.splitOn "||").foldr (fun terms next a =>
    if a then next true else
    let andLoop := (terms.splitOn "&&").foldr (fun atom go ok =>
      if ok then testAtom s atom go else go false) next
    andLoop true) k
  orLoop false

private def setVar (s : ShState) (assignment : String) (expanded : Bool := false) : ShState :=
  let pieces := assignment.splitOn "="
  let key := pieces.head?.getD ""
  let val := String.intercalate "=" (pieces.drop 1)
  if pieces.length < 2 then s else
  let xs := if val.startsWith "(" && val.endsWith ")" then
    words s ((val.drop 1).dropEnd 1).toString
    else [if expanded then val else expandOne s val]
  let a := s.assign key xs
  if val.startsWith "(" && val.endsWith ")" then {a with arrayVars := key :: a.arrayVars} else a

private def catFiles (s : ShState) (paths : List String) (acc : String) (next : String → Job) : Job :=
  match paths with
  | [] => next acc
  | p :: ps =>
    if p == "-" && s.inputData.isSome then catFiles s ps (acc ++ string (s.inputData.getD [])) next else
    .ask (if p == "-" then .input else .read (joinPath s.cwd p)) (fun r => by
      split at r
      · cases r with
        | ok bs => exact catFiles s ps (acc ++ string bs) next
        | _ => exact catFiles s ps acc next
      · cases r with
        | ok bs => exact catFiles s ps (acc ++ string bs) next
        | _ => exact catFiles s ps acc next)

private def readData (s : ShState) (k : Bytes → Job) : Job :=
  if let some bs := s.inputData then k bs else
  .ask .input fun | .ok bs => k bs | _ => k []

private def takeInput (s : ShState) (args : List String) (ifs : String) (k : Continue) : Job :=
  readData s fun bs =>
    let line := bs.takeWhile (· != 10)
    let vars := args.filter (fun a => !a.startsWith "-")
    let txt := string line
    let fields := ((String.ofList (txt.toList.map (fun c =>
      if ifs.toList.contains c then ' ' else c))).splitOn " ").filter (!·.isEmpty)
    let a := {s with inputData := some (bs.drop (line.length + 1)), status := if line.length == bs.length then 1 else 0}
    if vars.isEmpty then k (a.assign "REPLY" [txt])
    else if args.contains "-a" then k (a.assign (vars.head?.getD "REPLY") fields)
    else if ifs.isEmpty then k (a.assign (vars.head?.getD "REPLY") [txt])
    else k (vars.zipIdx.foldl (fun st (name,i) =>
      st.assign name [if i+1 == vars.length then String.intercalate " " (fields.drop i) else (fields[i]?).getD ""]) a)

private def doubleQuote (v : String) := "\"" ++ String.join (v.toList.map fun c =>
  (if ['\\','"','$','`'].contains c then "\\" else "") ++ String.singleton c) ++ "\""

private def shellData (s : ShState) (k : String) (declaration : Bool) :=
  let vs := s.get k
  let arr := s.arrayVars.contains k
  let val := if arr then "(" ++ String.intercalate " " (vs.zipIdx.map fun (v,i) =>
    "[" ++ toString i ++ "]=" ++ doubleQuote v) ++ ")"
    else if declaration then doubleQuote (vs.head?.getD "") else shQuote (vs.head?.getD "")
  (if declaration then "declare " ++ (if arr then "-a" else if s.exports.contains k then "-x" else "--") ++ " " else "") ++ k ++ "=" ++ val ++ "\n"

private def simple (callFn : Callable) (s : ShState) (loc : Loc) (next : Continue) : Job :=
  let s0 := {s with status := 0}
  let raw := rawWords loc.src
  let (allArgs,fd,dest) := getRedir s raw
  let cmd := allArgs.head?.getD ""
  let args := allArgs.drop 1
  let emit := fun t => writeCmd s0 fd dest t next
  let unexpected := if cmd == "[[" || cmd.startsWith "(" then none else raw.findSome? unexpectedWordParen
  if let some c := unexpected then
    let msg := shError s loc ("syntax error near unexpected token `" ++ toString c ++ "'") ++ shError s loc ("`" ++ loc.original.getD loc.src ++ "'")
    say 2 msg (next {s with status := 2,quit := true})
  else if cmd.startsWith "IFS=" && args.head? == some "read" then takeInput s (args.drop 1) ((cmd.drop 4).toString) next
  else if (raw.head?.getD "").contains '=' && !(raw.head?.getD "").startsWith "-" then
    next (raw.foldl (fun st a => setVar st a) s0)
  else match cmd with
  | "" | ":" | "true" => next s0
  | "false" => next {s with status := 1}
  | "exit" | "return" =>
    let v := (args.head?.bind String.toInt?).map (fun i => code (i % 256).toNat)
    next {s with status := v.getD s.status, quit := cmd == "exit", ret := cmd == "return"}
  | "( set -o posix ; set )" | "(set -o posix; set)" =>
    emit (String.join (((s.vals.map Prod.fst).mergeSort (· ≤ ·)).map (fun k => shellData s k false)))
  | "set" => if args.isEmpty then
      emit (String.join (((s.vals.map Prod.fst).mergeSort (· ≤ ·)).map (fun k => shellData s k false)))
    else if args.head? == some "--" then next {s0 with argv := args.drop 1}
    else next {s0 with errexit := (s.errexit || args.any (fun a => a.startsWith "-" && a.contains 'e')) && !args.contains "+e"}
  | "read" => takeInput s args ((s.get "IFS").head?.getD " \t\n") next
  | "shift" => next {s0 with argv := s.argv.drop ((args.head?.bind String.toNat?).getD 1)}
  | "declare" | "typeset" | "local" | "export" | "readonly" =>
    if args.head? == some "-p" then
      let ks := (args.drop 1).filter (fun v => s.vals.any (fun kv => kv.1 == v))
      emit (String.join (ks.map (fun k => shellData s k true)))
    else
      let parts := (raw.drop 1).filter (!·.startsWith "-")
      let vars := parts.map (fun a => (a.splitOn "=").head?.getD "")
      let state := parts.foldl (fun st a => if !a.contains '=' && cmd == "local" then st.assign a [] else setVar st a) s0
      next {state with
        arrayVars := (if args.contains "-a" then vars else []) ++ state.arrayVars
        locals := (if cmd == "local" || (cmd == "declare" && !s.fnStack.isEmpty) then vars else []) ++ s.locals
        exports := (if cmd == "export" || args.contains "-x" then vars else []) ++ s.exports}
  | "unset" => next {s0 with vals := s.vals.filter (fun kv => !args.contains kv.1)}
  | "echo" =>
    let opts := args.takeWhile (fun p => ["-n","-e","-ne","-en","-E"].contains p)
    let val := String.intercalate " " (args.drop opts.length)
    let val := if opts.any (fun p => p.contains 'e') then String.ofList (unescape val.toList) else val
    emit (val ++ (if opts.any (fun p => p.contains 'n') then "" else "\n"))
  | "printf" => emit (formatPrintf (args.head?.getD "") (args.drop 1))
  | "pwd" => emit (s.cwd ++ "\n")
  | "cd" =>
    let p := normalizePath (joinPath s.cwd (args.head?.getD (varValue s "HOME")))
    .ask (.stat p) (fun | .ok st => if st.kind == .directory then next {s0 with cwd := p} else next {s with status := 1}
                         | _ => next {s with status := 1})
  | "[" | "[[" => testCond s args.dropLast (fun b => next {s with status := if b then 0 else 1})
  | "test" => testCond s args (fun b => next {s with status := if b then 0 else 1})
  | "cat" =>
    let paths := if args.isEmpty then ["-"] else args
    catFiles s paths "" emit
  | "basename" =>
    let base := baseName (args.head?.getD "")
    emit ((if let some suf := (args[1]? : Option String) then (base.dropSuffix suf).toString else base) ++ "\n")
  | "dirname" => emit (dirName (args.head?.getD "") ++ "\n")
  | "printenv" =>
    if args.isEmpty then emit (String.join ((runnerEnv s).map (fun (k,v) => k ++ "=" ++ v ++ "\n")))
    else
      let xs := args.filterMap (fun a => getKV (runnerEnv s) a)
      writeCmd {s0 with status := if xs.length == args.length then 0 else 1} fd dest (String.join (xs.map (· ++ "\n"))) next
  | _ => callFn s loc cmd args next

private def captureOut (job : Job) (revOut : List String) (k : String → UInt32 → Job) : Job :=
  match job with
  | .done rc => k (String.join revOut.reverse) rc
  | .batch branches => .batch branches
  | .ask (.display fd val) next =>
    if fd == 1 then captureOut (next (.ok ())) (val :: revOut) k
    else .ask (.display fd val) fun reply => captureOut (next reply) revOut k
  | .ask e next => .ask e fun reply => captureOut (next reply) revOut k

private def pipeStages (callFn : Callable) (loc : Loc) : List String → ShState → Continue → Job
  | [], s, k => k s
  | [one], s, k => simple callFn s {loc with src := one} k
  | one :: more, s, k =>
    captureOut (simple callFn s {loc with src := one} (fun st => .done st.status)) [] fun data _ =>
      pipeStages callFn loc more {s with inputData := some (bytes data)} k

private def pipeline (callFn : Callable) (s : ShState) (loc : Loc) (k : Continue) :=
  let groups := (rawWords loc.src).splitOn "|"
  if groups.length < 2 then simple callFn s loc k else
    pipeStages callFn loc (groups.map (String.intercalate " ")) s fun result =>
      k {s with status := result.status}

private def commandLine (callFn : Callable) (s : ShState) (loc : Loc) (k : Continue) :=
  if let some (data,subs) := loc.stdinHere then
    pipeline callFn {s with inputData := some (bytes (if subs then hereValue s data else data))} loc
      (fun res => k {res with inputData := s.inputData})
  else pipeline callFn s loc k

private def withoutTemps (s : ShState) (keys : List String) :=
  if keys.isEmpty then s else {s with vals := s.vals.filter (fun kv => !keys.contains kv.1)}

private abbrev PreparedK := ShState → String → List String → Job

private def runAndOr (prep : ShState → Loc → PreparedK → Job) (callFn : Callable) (l : Loc) (rows : List (String × List String)) (s : ShState)
    (allowExit : Bool) (next : Continue) : Job :=
  let chain := rows.zipIdx.foldr (fun ((op,ts),idx) more st =>
    if st.quit || st.ret || (op == "&&" && st.status != 0) || (op == "||" && st.status == 0) then more st else
    let invert := ts.head? == some "!"
    let cmd := if invert then ts.drop 1 else ts
    prep st {l with src := String.intercalate " " cmd} fun a raw keys =>
     commandLine callFn a {l with src := raw} fun res =>
      let res := withoutTemps res keys
      let rc := if invert then (if res.status == 0 then 1 else 0) else res.status
      more {res with status := rc,quit := res.quit || (allowExit && !invert && res.errexit && rc != 0 && idx+1 == rows.length)}) next
  chain s

private def freshVar (s : ShState) (l : Loc) : String :=
  let tmp := fun i => "_argc_subst_" ++ toString i ++ "_"
  let idx := (List.range (s.vals.length+l.src.length+1)).find? (fun i =>
    !(s.vals.any fun kv => kv.1 == tmp i) && !l.src.contains (tmp i))
  tmp (idx.getD (s.vals.length+l.src.length+1))

private def prepare (callFn : Callable) : Nat → ShState → Loc → PreparedK → Job
  | 0, s, l, k => k s l.src []
  | n+1, s, l, k =>
    if !l.src.contains "$(" || (l.src.startsWith "eval " && l.src.contains "--argc-eval") then k s l.src [] else
    let runSub := fun (subState : ShState) (expr : String) =>
      ((commands [{l with src := expr,stdinHere := none}]).foldr (fun ln more st =>
        if st.quit || st.ret then more st else
          runAndOr (prepare callFn n) callFn ln (andOrRows (rawWords ln.src)) st false more)
        (fun fin => Job.done fin.status)) subState
    let go : PreparedK := (substParts l.src).foldr (fun p more a raw keys =>
      match p with
      | .lit str => more a (raw ++ str) keys
      | .sub expr =>
        captureOut (runSub a expr) [] fun out _ =>
          let key := freshVar a l
          let a' := a.assign key [(out.dropEndWhile (· == '\n')).toString]
          more a' (raw ++ "${" ++ key ++ "}") (key :: keys)) k
    go s "" []

private def commandList (callFn : Callable) (l : Loc) (s : ShState) (allowExit : Bool) (k : Continue) : Job :=
  runAndOr (prepare callFn (l.src.length+1)) callFn l (andOrRows (rawWords l.src)) s allowExit k

private def caseBody (s : ShState) (value : String) (body : Body) : Body := Id.run do
  for arm in body.splitOnP (fun l => l.src == ";;") do
    if let some header := arm.head? then
      let parts := header.src.splitOn ")"
      let pats := ((parts.head?.getD "").dropPrefix "(").toString.splitOn "|"
      if parts.length > 1 && pats.any (caseMatch s value) then
        let first := (String.intercalate ")" (parts.drop 1)).trimAscii.toString
        return (if first.isEmpty then [] else [{header with src := first}]) ++ arm.drop 1
  return []

private def sectionOf (lines : Body) (openTag closeTag : String) : Body × Body × Body := Id.run do
  let mut first : Body := []
  let mut second : Body := []
  let mut afterPart : Body := []
  let mut depth := 0
  let mut elifCount := 0
  let mut other := false
  let mut ended := false
  let isIf := openTag == "if"
  let isLoop := closeTag == "done"
  for l in lines do
    if ended then afterPart := l :: afterPart
    else if l.src == closeTag && depth == 0 then
      ended := true
      second := List.replicate elifCount {l with src := "fi"} ++ second
    else if depth == 0 && isIf && l.src.startsWith "elif " then
      if other then second := {l with src := "else"} :: second
      other := true
      elifCount := elifCount+1
      second := {l with src := "if " ++ (l.src.drop 5).toString} :: second
    else
      let mut src := l.src
      if depth == 0 then
        if isIf && (src == "else" || src.startsWith "else ") then
          if elifCount > 0 then second := {l with src := "else"} :: second
          other := true
          src := (src.drop 5).toString
        if isIf && (src == "then" || src.startsWith "then ") then src := (src.drop 5).toString
        if isLoop && (src == "do" || src.startsWith "do ") then src := (src.drop 3).toString
      if !src.isEmpty then
        if other then second := {l with src} :: second else first := {l with src} :: first
      if src.startsWith (openTag ++ " ") || (isLoop && ["while ","for ","until "].any (src.startsWith ·)) then depth := depth+1
      else if src == closeTag then depth := depth-1
  return (first.reverse,second.reverse,afterPart.reverse)

private def runLines (callFn : Callable) : Nat → Body → ShState → Continue → Job
  | 0, _, s, next => next s
  | _+1, [], s, next => next s
  | n+1, l :: ls, s, next =>
    if s.quit || s.ret then next s else
    let tailK := fun st => runLines callFn n ls st next
    if l.src.startsWith "case " then
      let start := rawWords l.src
      let value := expandOne s (start[1]?.getD "")
      let tailText := String.intercalate " " (start.drop 3)
      let (body,_,rest) := sectionOf (if tailText.isEmpty then ls else {l with src := tailText} :: ls) "case" "esac"
      runLines callFn n (caseBody s value body) s (fun st => runLines callFn n rest st next)
    else if l.src.startsWith "if " then
      let (yes,no,rest) := sectionOf ls "if" "fi"
      commandList callFn {l with src := (l.src.drop 3).toString} s false (fun st =>
        runLines callFn n (if st.status == 0 then yes else no) {st with status := 0}
          (fun st' => runLines callFn n rest st' next))
    else if l.src.startsWith "while read " || l.src == "while read" || l.src.startsWith "while IFS=" then
      let (body,_,rest) := sectionOf ls "while" "done"
      let cond := {l with src := (l.src.drop 6).toString}
      let k : Continue := fun st => runLines callFn n rest st next
      readData s fun bs =>
        let loopK : Continue := (List.range ((bs.count 10)+1)).foldr (fun _ more st =>
          if st.quit || st.ret then k st else
          simple callFn st cond (fun a => if a.status == 0 then runLines callFn n body a more else k {a with status := st.status})) k
        loopK {s with inputData := some bs,status := 0}
    else if l.src.startsWith "for " then
      let (body,_,rest) := sectionOf ls "for" "done"
      let parts := words s l.src
      let key := parts[1]?.getD ""
      let vals := if parts[2]? == some "in" then parts.drop 3 else s.argv
      let k : Continue := fun st => runLines callFn n rest st next
      let loopK : Continue := vals.foldr (fun v k' st =>
        if st.quit || st.ret then k' st else runLines callFn n body (st.assign key [v]) k') k
      loopK s
    else commandList callFn l s true tailK

private def execute (callFn : Callable) (body : Body) (s : ShState) (next : Continue) :=
  let inst := commands body
  runLines callFn inst.length inst s next

-- These standard utility invocations originate only in an explicit run, never
-- in annotation parsing, code generation, or completion.
private def utilityNames : List String :=
  ["sleep","ls","stat","sort","uniq","wc","tr","grep","head","tail","cut","tee","touch","mkdir",
   "rmdir","realpath","readlink","seq","date","uname","id","whoami","du","cksum","sha256sum",
   "cmp","diff","findmnt","nproc","tty","which","tac","rev","fold","paste","comm","nl"]

private def execUtility (s : ShState) (loc : Loc) (cmd : String) (args : List String) (k : Continue) : Job :=
  let missing := say 2 (shError s loc (cmd ++ ": command not found")) (k {s with status := 127})
  if !utilityNames.contains (baseName cmd) then missing else
    let env := runnerEnv s
    let paths := if cmd.contains '/' then [joinPath s.cwd cmd] else
      (((getKV env "PATH").getD "/usr/bin:/bin").splitOn ":").map (fun p => joinPath p cmd)
    findIn paths fun
      | none => missing
      | some exe =>
        .ask (.utility {exe,args := cmd :: args,env,cwd := s.cwd,input := s.inputData}) fun res =>
          let (_,fd,dest) := getRedir s (rawWords loc.src)
          let out := writeCmd {s with status := res.status} fd dest (string res.outData) k
          if res.errData.isEmpty then out else say 2 (string res.errData) out

def mkCall (txt : TextScript) (src : String) (found : Bool) (evalFn : EvalScript) : Nat → Callable
  | 0 => fun s l name _ k => say 2 (shError s l (name ++ ": command not found")) (k {s with status := 127})
  | n+1 => fun s l name args k =>
    if name == "eval" && l.src.contains "--argc-eval" then
      if !found then say 2 (shError s l "argc: command not found") (k {s with status := 0})
      else
        let val := evalFn s.path src s.argv (runnerEnv s)
        let parts := val.splitOn "command cat >&2 <<-'EOF' \n"
        if let some suffixText := parts[1]? then
          let err := (suffixText.splitOn "\nEOF\n").head?.getD ""
          say 2 (err ++ "\n") (k {s with status := if val.contains "exit 1" then 1 else 0, quit := true})
        else
          let body := (val.splitOn "\n").map (fun row => {l with src := row})
          execute (mkCall txt src found evalFn n) body s k
    else if let some (_,body) := txt.defs.find? (fun d => d.1 == name) then
      execute (mkCall txt src found evalFn n) body {s with argv := args, status := 0,locals := [],fnStack := name :: s.fnStack}
        (fun st => k {st with argv := s.argv, ret := false,locals := s.locals,fnStack := s.fnStack
                              vals := st.vals.filter (fun kv => !st.locals.contains kv.1) ++ s.vals.filter (fun kv => st.locals.contains kv.1)
                              arrayVars := st.arrayVars.filter (!st.locals.contains ·) ++ s.arrayVars.filter st.locals.contains
                              exports := st.exports.filter (!st.locals.contains ·) ++ s.exports.filter st.locals.contains})
    else execUtility s l name args k

def runText (evalFn : EvalScript) (cfg : Config) (src path : String) (args : List String) (k : UInt32 → Job) : Job :=
  let txt := readText src
  let s : ShState := {path,argv := args,cwd := cfg.cwd,exports := cfg.env.map Prod.fst,vals := cfg.env.map (fun (a,b) => (a,[b]))}
  let paths := ((getKV cfg.env "PATH").getD "").splitOn ":"
  let run := fun found => execute (mkCall txt src found evalFn (txt.defs.length+4)) txt.top s (fun st => k st.status)
  if src.contains "--argc-eval" then findIn (paths.map (fun p => joinPath p "argc")) (fun opt => run opt.isSome)
  else run false

private def shellInvocation (cfg : Config) (sh path : String) (args : List String) (parallelJob : Bool) (native : Job) : Job :=
  let noExec := if parallelJob then Job.done 0 else failure ("Failed to run '" ++ path ++ "', Permission denied (os error 13)")
  .ask (.stat sh) fun
    | .ok st =>
      if st.kind != .regular || (st.mode &&& 0o111) == 0 then noExec else
      match baseName sh with
      | "false" => .done 1
      | "true" => .done 0
      | "echo" => output (String.intercalate " " (path :: args) ++ "\n")
      | "printf" =>
        .ask (.utility {exe := "/usr/bin/printf",args := sh :: path :: args,env := cfg.env,cwd := cfg.cwd}) fun res =>
          say 1 (string res.outData) (say 2 (string res.errData) (.done res.status))
      | _ => native
    | _ => noExec

def runFile (evalFn : EvalScript) (cfg : Config) (p : String) (args : List String) (auto : Bool) : Job :=
  let f := atCwd cfg p
  let cfg := if auto || (runnerNames cfg.env).contains (baseName f) then
    {cfg with cwd := dirName f,env := ("ARGC_PWD",(getKV cfg.env "ARGC_PWD").getD cfg.cwd)::cfg.env}
    else cfg
  shellPath cfg fun sh =>
    shellInvocation cfg sh f args false <|
    .ask (.read f) fun
      | .ok bs => runText evalFn cfg (string bs) f args Job.done
      | .err .EISDIR => failure (f ++ ": " ++ f ++ ": Is a directory") 126
      | _ => failure (sh ++ ": " ++ f ++ ": No such file or directory") 127

def runGroups (evalFn : EvalScript) (cfg : Config) (path src : String) (args : List String) : Job :=
  if !src.contains "--argc-eval" then failure "Parallel only available for argc based scripts." else
  shellPath cfg fun sh =>
    let groups := (args.splitOn ":::").filter (!·.isEmpty)
    .batch (groups.map fun g =>
      let argv := "___parallel___" :: g
      shellInvocation cfg sh path argv true (runText evalFn cfg src path argv Job.done))

end Argc.Runner

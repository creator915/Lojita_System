import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.ExtTypes
import Env.Types
import Env.Config
import Env.Rc
import Env.Dump
import Env.Dotenv
import Env.Words
import Env.Proc
namespace Env.Script
open LojitaCtx.Posix Env.Types
open Env.Config

open Env.Rc Env.Dump

structure Frame where
  env : Vars
  localVars : Vars := []
  ws : List Watch
  dir : String
  strict : Bool := false
  auto : Bool := false
  code : Nat := 0
  stop : Option Nat := none
  returned : Bool := false
  functions : Vars := []
  deriving Inhabited

def bindings (f : Frame) : Vars :=
  [("PWD",f.dir),("?",toString f.code)] ++ f.localVars ++ f.env

def assign (f : Frame) (k v : String) (ex := true) : Frame :=
  if ex || f.auto || (lookup f.env k).isSome then
    {f with env := put f.env k v, localVars := unset f.localVars k}
  else {f with localVars := put f.localVars k v}

def setName (f : Frame) (s : String) (ex : Bool) : Frame :=
  let (k,v) := split1 s "="
  let append := k.endsWith "+"
  let k := if append then (k.dropEnd 1).toString else k
  let cur := getv (bindings f) k
  if k == "" || !k.toList.all Words.isName then f
  else assign f k (if append then cur ++ v else if !s.contains '=' then cur else v) ex

def addPaths (f : Frame) (k : String) (paths : List String) : Frame :=
  let a := paths.map (absPath f.dir)
  let old := getv f.env k
  assign f k (String.intercalate ":" (a ++ if old == "" then [] else [old]))

def matchesPath (s pat : String) : Bool :=
  let parts := pat.splitOn "*"
  if parts.length == 1 then s == pat
  else s.startsWith (parts.headD "") && s.endsWith (parts.getLast?.getD "") && parts.all (s.contains ·)

def watch (f : Frame) (path : String) : Sys Frame := do
  let w ← observe (absPath f.dir path)
  return { f with ws := insertWatch f.ws w }

def condValue (f : Frame) (args : List String) : Sys Bool := do
  let mut xs := args.filter (fun x => !["[","[[","]","]]","test"].contains x)
  let neg := xs.head? == some "!"
  if neg then xs := xs.drop 1
  let r ← match xs with
    | ["-n",x] => pure (x != "")
    | ["-z",x] => pure (x == "")
    | ["-f",p] => regular (absPath f.dir p)
    | ["-e",p] | ["-r",p] => existsPath (absPath f.dir p)
    | ["-d",p] => isDir (absPath f.dir p)
    | ["has",x] => do return (← Proc.resolve f.env f.dir x).isSome || ["true","echo","false","export","direnv","cd"].contains x
    | [x,"=",y] | [x,"==",y] => pure (x == y)
    | [x,"!=",y] => pure (x != y)
    | [x] => pure (x != "" && x != "false")
    | _ => pure false
  return r != neg

def useDotenv (c : Context) (f : Frame) (path : String) (optional : Bool) : Sys Frame := do
  let mut p := absPath f.dir path
  if ← isDir p then p := absPath p ".env"
  let f ← watch f p
  let .ok data ← readText p | do
    if !optional then logMsg c (".env at " ++ path ++ " not found") true
    return {f with code := if optional then 0 else 1}
  match Dotenv.parse f.env data with
  | .ok vs => return {f with env := setVars f.env (changes vs)}
  | .error e =>
    let _ ← fail e
    return {f with code := 1}

def loadPrefix (f : Frame) (path : String) : Frame :=
  [("PATH","bin"),("CPATH","include"),("LD_LIBRARY_PATH","lib"),("LIBRARY_PATH","lib"),
   ("PKG_CONFIG_PATH","lib/pkgconfig"),("MANPATH","man"),("MANPATH","share/man")].foldl
     (fun a (k,dir) => addPaths a k [absPath (absPath f.dir path) dir]) f

def simple (c : Context) (f : Frame) (where_ cmd : String) (xs : List String) : Sys Frame := do
  let x := xs.headD ""
  let join := String.intercalate " "
  match cmd with
  | "export" | "declare" | "typeset" | "readonly" | "local" =>
    return xs.foldl (fun a s => setName a s (cmd == "export" || xs.contains "-x")) f
  | "unset" =>
    return xs.foldl (fun a k => {a with env := unset a.env k, localVars := unset a.localVars k}) f
  | "env_vars_required" =>
    let mut code := 0
    for k in xs do
      if getv (bindings f) k == "" then
        logMsg c ("env var " ++ k ++ " is required but missing/empty") true
        code := 1
    return {f with code}
  | "echo" | "printf" =>
    let msg := if cmd == "printf" then (x.replace "%s" (xs[1]?.getD "")).replace "\\n" "\n"
      else if x == "-n" then join (xs.drop 1) else join xs ++ "\n"
    emit 2 msg
  | "log_status" | "log_error" => logMsg c (join xs) (cmd == "log_error")
  | "direnv_version" =>
    if let some e := versionError x then
      let _ ← fail e
      return {f with code := 1}
  | "set" =>
    let flags := (x.drop 1).toString
    let enable := x.startsWith "-"
    return {f with auto := if flags.contains 'a' then enable else f.auto, strict := if flags.contains 'e' || flags.contains 'u' then enable else f.strict}
  | "strict_env" | "unstrict_env" => return {f with strict := cmd == "strict_env"}
  | "exit" => return {f with stop := some (x.toNat?.getD 0)}
  | "return" => return {f with returned := true, code := x.toNat?.getD 0}
  | "true" | ":" => pure ()
  | "false" => return {f with code := 1}
  | "test" | "[" | "[[" | "has" => return {f with code := if ← condValue f (cmd::xs) then 0 else 1}
  | "cd" =>
    let p := absPath f.dir (nonempty x c.home)
    if ← isDir p then return {f with dir := p}
    emit 2 (where_ ++ "cd: " ++ x ++ ": No such file or directory\n")
    return {f with code := 1}
  | "PATH_add" | "MANPATH_add" =>
    return addPaths f (if cmd == "PATH_add" then "PATH" else "MANPATH") xs
  | "path_add" => return addPaths f x (xs.drop 1)
  | "PATH_rm" =>
    let paths := ((getv f.env "PATH").splitOn ":").filter (fun p => !xs.any (matchesPath p))
    return assign f "PATH" (String.intercalate ":" paths)
  | "layout" =>
    if x == "node" then return addPaths f "PATH" ["node_modules/.bin"]
    let dir := absPath f.dir ".direnv"
    if x == "go" then
      let root := dir ++ "/go"
      let bin := root ++ "/bin"
      return addPaths (assign (assign f "GOPATH" root) "GOBIN" bin) "PATH" [bin]
    if x == "julia" then return assign f "JULIA_PROJECT" f.dir
    if x == "perl" then
      let root := dir ++ "/perl5"
      let opts := [("PERL5LIB", root ++ "/lib/perl5"),("LOCAL_LIB_DIR",root),("PERL_LOCAL_LIB_ROOT",root),
        ("PERL_MB_OPT","--install_base '" ++ root ++ "'"),("PERL_MM_OPT","INSTALL_BASE=" ++ root)]
      let g := {f with env := setVars f.env (changes opts)}
      return addPaths g "PATH" [root ++ "/bin"]
    emit 2 ("environment:780: layout_" ++ x ++ ": command not found\n")
    return {f with code := 127}
  | "use" =>
    logMsg c ("using " ++ join xs)
    emit 2 ("environment:1136: use_" ++ x ++ ": command not found\n")
    return {f with code := 1}
  | "load_prefix" => return loadPrefix f x
  | "dotenv" | "dotenv_if_exists" => return ← useDotenv c f (xs.headD (absPath f.dir ".env")) (cmd.endsWith "_if_exists")
  | "watch_file" =>
    let g ← xs.foldlM watch f
    return assign g "DIRENV_WATCHES" (watches g.ws)
  | "watch_dir" =>
    let ws ← walk (absPath f.dir x) f.ws
    return {f with ws}
  | "require_allowed" =>
    if let some e := xs.findSome? requiredError then
      logMsg c e true
      return {f with stop := some 1}
    logMsg c (requireMessage xs) true
    let watched ← xs.foldlM watch f
    let a := assign watched "DIRENV_REQUIRED" (String.intercalate ":" xs)
    return {a with stop := some 0}
  | "read" =>
    let mut val := ""
    if !c.disableStdin then
      for _ in [:65536] do
        let .ok a ← FreeSys.call (PolyOp.observe (.stream 0 1 none)).toSys hIo | break
        let bs : ByteArray := a
        if bs.size == 0 || bs[0]! == 10 then break
        val := val.push (Char.ofNat bs[0]!.toNat)
    return assign f (xs.getLast?.getD "REPLY") val false
  | _ =>
    if cmd.contains '=' then return (cmd::xs).foldl (fun a s => setName a s false) f
    emit 2 (where_ ++ cmd ++ ": command not found\n")
    return {f with code := 127}
  return f

def evalFile (c : Context) : Nat → Frame → String → String → Sys Frame
  | 0, f, _, _ => pure {f with stop := some 1}
  | depth+1, init, path, data => do
    let mut f := init
    let mut enabled := true
    let mut stack : List Bool := []
    let mut defining := ""
    let mut body := ""
    for (line,s) in Words.statements data do
      if f.stop.isSome || f.returned then break
      if defining != "" then
        if s == "}" then
          f := {f with functions := put f.functions defining body}
          defining := ""
        else body := body ++ s ++ "\n"
        continue
      if s.contains "()" && s.contains "{" then
        let name := trim (split1 s "()").1
        defining := (name.splitOn " ").getLast?.getD ""
        body := (split1 s "{").2 ++ "\n"
        continue
      let mut src := s
      if src == "fi" then
        enabled := stack.headD true
        stack := stack.drop 1
        continue
      if src == "else" || src.startsWith "else " then
        enabled := stack.headD true && !enabled
        src := trim (src.drop 4).toString
      if src == "then" || src.startsWith "then " then src := trim (src.drop 4).toString
      if !enabled then
        if src.startsWith "if " then stack := false :: stack
        continue
      let file := "./" ++ (path.splitOn "/").getLast?.getD ".envrc"
      let loc := file ++ ":" ++ toString line ++ ": "
      let env := ("BASH_SOURCE",path) :: bindings f
      let r ← Words.expand env f.dir src f.strict
      if let .error e := r then
        emit 2 (loc ++ e ++ "\n")
        if e.startsWith "unexpected EOF" then
          emit 2 (file ++ ":" ++ toString (line+1) ++ ": syntax error: unexpected end of file\n")
          return {f with stop := if f.strict then some 2 else none}
        return {f with stop := some 1}
      let .ok (cmd :: args) := r | continue
      if cmd == "if" then
        stack := enabled :: stack
        enabled ← condValue f args
        continue
      let mut cmd := cmd
      let mut xs := args.filter (fun x => !["1>&2",">&2","2>/dev/null"].contains x)
      if xs.contains "&&" || xs.contains "||" then
        let lhs := xs.takeWhile (fun a => a != "&&" && a != "||")
        let op := xs[lhs.length]?.getD "&&"
        if (← condValue f (cmd :: lhs)) != (op == "&&") then continue
        let x :: tail := xs.drop (lhs.length+1) | continue
        cmd := x
        xs := tail
      let x := xs.headD ""
      f := {f with code := 0}
      if ["source_env","source_env_if_exists","source_up","source_up_if_exists",".","source"].contains cmd then
        let optional := cmd.endsWith "_if_exists"
        let up := cmd.startsWith "source_up"
        let mut p := absPath f.dir x
        if up then
          let name := xs.headD ".envrc"
          let start := if name == (path.splitOn "/").getLast?.getD "" then parent f.dir else f.dir
          let some a ← discover start [name] | do
            if !optional then logMsg c ("No ancestor " ++ name ++ " found") true
            continue
          p := a
        let envFile := cmd.startsWith "source_"
        if envFile && (← isDir p) then p := absPath p ".envrc"
        if envFile then f ← watch f p
        if let .ok content ← readText p then
          if envFile then logMsg c ("loading " ++ shorten c.home p)
          let dir := f.dir
          let sub := if envFile then {f with dir := parent p} else f
          f ← evalFile c depth sub p content
          f := {f with dir := dir, returned := false}
        else if !optional then
          if envFile then logMsg c ("referenced " ++ x ++ " does not exist") true
          else emit 2 (loc ++ x ++ ": No such file or directory\n")
          f := {f with code := 1}
      else if let some funBody := lookup f.functions (if cmd == "use" || cmd == "layout" then cmd ++ "_" ++ x else cmd) then
        if cmd == "use" then logMsg c ("using " ++ String.intercalate " " xs)
        if cmd == "use" || cmd == "layout" then xs := xs.drop 1
        let locs := f.localVars
        let pars := (xs.zipIdx 1).map fun (v,i) => (toString i,v)
        f ← evalFile c depth {f with localVars := pars ++ locs} path funBody
        f := {f with localVars := locs, returned := false}
      else
        f ← simple c f loc cmd xs
      if f.strict && f.code != 0 then f := {f with stop := some f.code}
    return f

def runFile (c : Context) (rc : RC) (base : Vars) : Sys Frame := do
  let mut f : Frame := {env := base, ws := rc.watches, strict := c.strict, dir := c.cwd}
  let lib := c.config ++ "/lib"
  if let .ok files ← listDir lib then
    for name in files do
      if name.endsWith ".sh" then
        let path := lib ++ "/" ++ name
        if let .ok data ← readText path then f ← evalFile c 16 f path data
  for path in [c.config ++ "/direnvrc",c.home ++ "/.direnvrc"] do
    if let .ok data ← readText path then
      f ← evalFile c 16 f path data
      break
  if rc.path.endsWith "/.env" then
    match Dotenv.parse f.env rc.content with
    | .ok vs => return {f with env := setVars f.env (changes vs)}
    | .error e =>
      let _ ← fail e
      return {f with code := 1}
  logMsg c ("loading " ++ shorten c.home rc.path)
  evalFile c 32 {f with dir := parent rc.path} rc.path rc.content

end Env.Script

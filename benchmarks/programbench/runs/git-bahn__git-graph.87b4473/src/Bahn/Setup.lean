import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Tty
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import LojitaCtx.Oracle.PosixFunctor
import Bahn.Types
import Bahn.Host
import Bahn.Models
import Bahn.Cli
import Bahn.Strings
namespace Bahn.Setup
open LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle Bahn.Types Bahn.Host

structure Request where
  opts : Opts
  dir : String
  limit : Option Nat
  model : Model
  wrap : Wrap
  colors : Bool
  now : Int
  deriving Inhabited

abbrev Result := Except Output Request

def initDir (dir : String) : FreeSys CoreCaps (Except Output Bool) := do
  match ← stat dir with
  | .ok r => if r.kind = .directory then return .ok false else return .error (failure (osErr .ENOTDIR))
  | .err .ENOENT =>
    if let some e ← mkdirs dir then return .error (failure (osErr e))
    return .ok true
  | .err e => return .error (failure (osErr e))
  | _ => return .error (failure (osErr .EIO))

def presets (dir : String) : PosixMachine CoreCaps (List (String × String) × Option (Fd × WriteProgress)) (Option Output) where
  init := (Bahn.Strings.defaults, none)
  step := fun
    | ([],_) => pure (.inr none)
    | ((name,data)::tail,s) =>
      ((writeFile (join dir (name ++ ".toml")) data).step s).bind fun
        | .inl s' => pure (.inl ((name,data)::tail,s'))
        | .inr (.ok _) => pure (.inl (tail,none))
        | .inr (.err e) => pure (.inr (some (failure (osErr e))))
        | .inr _ => pure (.inr (some (failure (osErr .EIO))))

def installDefaults (dir : String) :=
  (PosixMachine.ofFree (initDir dir)).bind fun s =>
    PosixMachine.doneOr (A := Option Output) <| match s with
      | .error e => .inl (some e)
      | .ok false => .inl none
      | .ok true => .inr <|
        presets dir

def notRepo (path : String) (reason : Option Errno := none) : Output :=
  let why := match reason with
    | none => "could not find repository at '" ++ path ++ "'"
    | some e => "failed to resolve path '" ++ path ++ "': " ++ ((osErr e).splitOn " (").headD ""
  failure ("ERROR: " ++ why ++ "\n       Navigate into a repository before running git-graph, or use option --path")

def absolute (base path : String) : String :=
  let raw := if path.startsWith "/" then path else join base path
  let parts := (raw.splitOn "/").foldl (fun acc x =>
    if x == "" || x == "." then acc else if x == ".." then acc.drop 1 else x::acc) ([] : List String)
  "/" ++ String.intercalate "/" parts.reverse

-- Distinguish a missing repository from a broken gitdir indirection.
def inspectRoot (root : String) : FreeSys CoreCaps (String × Bool × Bool) := do
  let cwd ← FreeSys.call (PolyOp.getAttr .cwd).toSys hFs
  let file := absolute (match cwd with | .ok w => str w | _ => "/") (join root ".git")
  let .ok info ← stat file | return (file,false,false)
  if info.kind = .regular then return (file,true,false)
  if info.kind = .directory then
    let .ok _ ← stat (join file "HEAD") | return (file,false,false)
    let .ok _ ← stat (join file "objects") | return (file,false,false)
    let .ok _ ← stat (join file "refs") | return (file,false,false)
    return (file,false,true)
  return (file,false,false)

def gitDirError (path file : String) (contents : Ret String) : FreeSys CoreCaps (Except Output String) := do
  let .ok data := contents | return .error (notRepo path)
  let s := data.trimAscii.toString
  if !s.startsWith "gitdir:" || (s.drop 7).trimAscii.isEmpty then
    return .error (failure ("ERROR: the `.git` file at '" ++ file ++ "' is malformed\n       Navigate into a repository before running git-graph, or use option --path"))
  let abs := absolute (str (FsLib.parentAndName (b file)).1) (s.drop 7).trimAscii.toString
  match ← stat abs with
  | .err e => return .error (notRepo abs (some e))
  | _ => return .error (notRepo path)

def discover (root : String) (opts : Opts) :=
  (git root opts.skipOwner ["rev-parse","--absolute-git-dir"]).bind fun result =>
    PosixMachine.doneOr (A := Except Output String) <| match result with
    | some path => .inl (.ok (path.dropEnd 1).toString)
    | none => .inr <| (PosixMachine.ofFree (inspectRoot root)).bind fun (file,regular,hasHead) =>
      PosixMachine.doneOr <|
        if regular then .inr <| (loadFile file).bind fun data => PosixMachine.ofFree (gitDirError opts.path file data)
        else if hasHead then .inl (.error (failure "corrupted loose reference file: HEAD"))
        else .inl (.error (notRepo opts.path))

def findRepo (opts : Opts) :=
  (PosixMachine.ofFree (stat opts.path)).bind fun r =>
    PosixMachine.doneOr (A := Except Output String) <| match r with
    | .ok st =>
      let root := if st.kind = .directory then opts.path else str (FsLib.parentAndName (b opts.path)).1
      .inr (discover root opts)
    | .err e => .inl (.error (notRepo opts.path (some e)))
    | _ => .inl (.error (notRepo opts.path))

def diag (row : String) (line col len : Nat) (why : String) : Output :=
  let ns := toString line
  let pad := String.ofList (List.replicate (ns.length+1) ' ')
  failure ("TOML parse error at line " ++ ns ++ ", column " ++ toString (col+1) ++ "\n" ++
    pad ++ "|\n" ++ ns ++ " | " ++ row ++ "\n" ++ pad ++ "| " ++ String.ofList (List.replicate col ' ') ++
    String.ofList (List.replicate (max 1 len) '^') ++ "\n" ++ why ++ "\n")

def valError (row : String) (n offset : Nat) (v expected : String) : Output := Id.run do
  let quoted := v.startsWith "\"" || v.startsWith "'"
  if quoted && (v.length < 2 || !v.endsWith (v.take 1).toString) then
    return diag row n row.length 1 "invalid basic string, expected `\"`"
  let typ := if v.toInt?.isSome then "integer `" ++ v ++ "`"
    else if v == "true" || v == "false" then "boolean `" ++ v ++ "`"
    else if v.startsWith "[" then "sequence"
    else if quoted then "string " ++ v.replace "'" "\""
    else ""
  let why := if typ.isEmpty then "string values must be quoted, expected literal string" else
    "invalid type: " ++ typ ++ ", expected " ++ expected
  return diag row n offset v.length why

def keyError (row : String) (n : Nat) : Output :=
  let chars := row.toList.dropWhile Char.isWhitespace
  let key := chars.takeWhile fun c => c.isAlphanum || c == '_' || c == '-'
  let i := row.length - ((chars.drop key.length).dropWhile Char.isWhitespace).length
  diag row n i 1 "key with no value, expected `=`"

def tomlErr (s err : String) : Output := Id.run do
  let rows := s.splitOn "\n"
  let first := rows.headD ""
  if err == "expected '=' after field name" then return keyError first 1
  if err == "expected ']' after table name" then
    return diag first 1 first.length 1 "unclosed table, expected `]`"
  if err.startsWith "missing field" then
    if err.endsWith "`matches`" || err.endsWith "`unknown`" then
      let mut n := 1
      let sectionName := if s.contains "[svg_colors]" then "[svg_colors]" else "[terminal_colors]"
      for row in rows do
        if row.trimAscii.toString == sectionName then return diag row n 0 row.length err
        n := n+1
    return diag first 1 0 1 err
  if err == "expected array" || err == "expected string" || err.startsWith "string values" then
    let mut n := 0
    for row in rows do
      n := n+1
      if row.startsWith "#" || !row.contains "=" then continue
      let v := (String.intercalate "=" ((row.splitOn "=").drop 1)).trimAsciiStart.toString
      if !v.startsWith "[" then
        return valError row n (row.length - v.length) v.trimAscii.toString "a sequence"
      else if v.endsWith "]" then
        let item := ((v.drop 1).dropEnd 1).trimAscii.toString
        if item.toInt?.isSome then return valError row n (row.length-v.length+1) item "a string"
    return diag (rows.getLast?.getD "") rows.length (rows.getLast?.getD "").length 1 "unclosed array, expected `]`"
  if err.startsWith "duplicate field " then
    let k := ((err.splitOn " ").getLast?.getD "").splitOn "."
    let key := k.getLast?.getD ""
    let mut n := rows.length
    for row in rows.reverse do
      if row.trimAscii.toString.startsWith key then return diag row n 0 key.length "duplicate key"
      n := n-1
  return diag first 1 0 1 err

def repoModel (r : Ret String) : Except Output (Option String) := do
  match r with
  | .err .ENOENT => return none
  | .err e => throw (failure (osErr e))
  | .wouldBlock _ => return none
  | .ok s =>
    let mut n := 0
    let mut chosen := none
    for line in s.splitOn "\n" do
      n := n+1
      let row := line.trimAscii.toString
      if row == "" || row.startsWith "#" then continue
      if row.startsWith "[" then
        if row == "[model]" then throw (diag line n 0 row.length "invalid type: map, expected a string")
        break
      let key::xs := line.splitOn "=" | continue
      if xs.isEmpty then throw (keyError line n)
      if key.trimAscii.toString == "model" then
        if chosen.isSome then throw (diag line n 0 5 "duplicate key")
        let raw := (String.intercalate "=" xs).trimAsciiStart.toString
        let i := line.length-raw.length
        match Bahn.Models.strVal raw.toList with
        | .ok (v,tail) =>
          let rest := (String.ofList tail).trimAsciiStart.toString
          if !rest.isEmpty && !rest.startsWith "#" then
            throw (diag line n (line.length-rest.length) 1 "unexpected key or value, expected newline, `#`")
          chosen := some v
        | _ => throw (valError line n i raw.trimAscii.toString "a string")
    if chosen.isSome then return chosen
    throw (tomlErr s "missing field `model`")

def available (r : Ret (List DirEntry)) : List String :=
  match r with
  | .ok entries => entries.filterMap fun e =>
    let n := str e.name
    if n.endsWith ".toml" && n.length > 5 then some (n.dropEnd 5).toString else none
  | _ => []

def noModel (d key : String) (ns : List String) : Output :=
  failure ("ERROR: No branching model named '" ++ key ++ "' found in " ++ d ++
    "\n       Available models are: " ++ String.intercalate ", " ns)

def readModel (dir : String) (sel : Option String) :=
  PosixMachine.doneOr (A := Ret String) <| match sel with
    | none => .inl (.ok ((Bahn.Strings.defaults.lookup "git-flow").getD ""))
    | some name => .inr (loadFile (join dir (name ++ ".toml")))

def request (st : Startup) (o : Opts) (dir : String) (count : Option Nat) (r : Ret String) : Result := do
  let .ok s := r | throw (failure (osErr .ENOENT))
  let m ← (Bahn.Models.parse s).mapError (tomlErr s)
  for pat in m.persistence ++ m.order ++ m.term.matchesList.map Prod.fst ++ m.svg.matchesList.map Prod.fst do
    if (Bahn.Models.compile #[] (pat.length+1) false false pat.toList Bahn.Models.noMatch id).isNone then
      let cls := pat.contains "["
      let i := ((pat.splitOn (if cls then "[" else "(")).headD "").length
      throw (failure ("regex parse error:\n    " ++ pat ++ "\n    " ++ String.ofList (List.replicate i ' ') ++
        "^\nerror: " ++ (if cls then "unclosed character class" else "unclosed group")))
  let wrap ← Bahn.Cli.wrapping o st.cols
  return {opts := o, dir, limit := count, model := m, wrap, now := st.now, colors := !o.noColor && (o.color == "always" || (o.color == "auto" && st.color))}

def config (st : Startup) (o : Opts) (ns : List String) (dir : String) (count : Option Nat) :=
  let path := join dir "git-graph.toml"
  (PosixMachine.doneOr (A := Except Output (Option String)) <|
    if o.sub && o.setModel.isSome then .inl (.ok o.setModel)
    else if !o.sub && o.model.isSome then .inl (.ok o.model)
    else .inr ((loadFile path).map repoModel)).bind fun result =>
    PosixMachine.doneOr (A := Result) <| match result with
    | .error e => .inl (.error e)
    | .ok sel =>
      let name := sel.getD ""
      if o.sub && o.setModel.isNone then .inl (.error {out := sel.getD "No branching model set"})
      else if sel.isSome && !ns.contains name then .inl (.error (noModel st.dir name ns))
      else .inr <|
        (PosixMachine.doneOr (A := Option Output) <| if !o.sub then .inl none else
          .inr <| (writeFile path ("model = \"" ++ (name.replace "\\" "\\\\").replace "\"" "\\\"" ++ "\"\n")).map fun
            | .ok _ => some {err := "Branching model set to '" ++ name ++ "'"}
            | .err e => some (failure (osErr e))
            | _ => some (failure (osErr .EIO))).bind fun
          | some b => PosixMachine.doneOr (.inl (.error b))
          | none => PosixMachine.doneOr (.inr ((readModel st.dir sel).map (request st o dir count)))

def options (st : Startup) (o : Opts) :=
  (FsLib.readDir hIo hFs (b st.dir)).bind fun r =>
    let ns := available r
    PosixMachine.doneOr (A := Result) <|
      if o.listModels then .inl (.error {out := String.intercalate "\n" ns ++ "\n"})
      else .inr <| (findRepo o).bind fun rr =>
        PosixMachine.doneOr <| match rr with
        | .error e => .inl (.error e)
        | .ok dir => match Bahn.Cli.check o with
          | .error e => .inl (.error e)
          | .ok count => .inr (config st o ns dir count)

def setup :=
  (PosixMachine.ofFree start).bind fun st =>
    (installDefaults st.dir).bind fun err =>
      PosixMachine.doneOr (A := Result) <| match err with
        | some e => .inl (.error e)
        | none => match Bahn.Cli.parse st.args with
          | .error e => .inl (.error e)
          | .ok o => .inr (options st o)

end Bahn.Setup

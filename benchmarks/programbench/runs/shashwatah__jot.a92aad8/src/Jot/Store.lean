import Jot.Types
import Jot.Fs
import LojitaCtx.Posix.Types
namespace Jot.Store
open Jot.Types Jot.Fs

structure Layout where
  configDir : String
  dataDir : String

def layout (es : List (String × String)) : Layout :=
  let home := getEnv es "HOME" "."
  let xdg := fun name leaf =>
    let dir := getEnv es name ""
    joinPath (if dir.startsWith "/" then dir else joinPath home leaf) "jot"
  ⟨xdg "XDG_CONFIG_HOME" ".config", xdg "XDG_DATA_HOME" ".local/share"⟩

def escape (s : String) : String :=
  String.join (s.toList.map fun c =>
    match c with
    | '\\' => "\\\\" | '"' => "\\\"" | '\t' => "\\t"
    | '\n' => "\\n" | '\r' => "\\r" | _ => String.singleton c)

def unescapeAux : List Char → List Char
  | '\\' :: x :: xs =>
    (match x with | 't' => '\t' | 'n' => '\n' | 'r' => '\r' | _ => x) :: unescapeAux xs
  | x :: xs => x :: unescapeAux xs
  | [] => []

def unescape (s : String) : String := String.ofList (unescapeAux s.toList)
def quote (s : String) : String := "\"" ++ escape s ++ "\""

def unquote (s : String) : String :=
  let t := s.trimAscii.toString
  if t.length ≥ 2 && t.startsWith "\"" && t.endsWith "\"" then
    unescape (t.drop 1 |>.dropEnd 1 |>.toString)
  else if t.length ≥ 2 && t.startsWith "'" && t.endsWith "'" then
    (t.drop 1 |>.dropEnd 1 |>.toString)
  else t

def configText (s : JState) : String :=
  "editor = " ++ quote s.editor ++ "\nconflict = " ++ toString s.conflict ++ "\n"

def takeValue : List Char → List Char
  | '"' :: xs => '"' :: go xs
  | '\'' :: xs => '\'' :: xs.takeWhile (· != '\'') ++ ['\'']
  | xs => xs.takeWhile (fun c => c != ',' && c != '}' && c != '\n' && c != '\r')
where
  go : List Char → List Char
    | '\\' :: c :: xs => '\\' :: c :: go xs
    | '"' :: _ => ['"']
    | c :: xs => c :: go xs
    | [] => []

-- Accept straightforward key/value, TOML, or JSON-style scalar fields. The
-- file is intentionally editable with a text editor, including quoted paths.
def field? (key input : String) : Option String := Id.run do
  for line in input.splitOn "\n" do
    let t := line.trimAscii.toString
    for sep in ["=", ":"] do
      let ps := t.splitOn sep
      match ps with
      | name :: rest =>
        if !rest.isEmpty && unquote name == key then
          let value := (String.intercalate sep rest).trimAscii.toString
          return some (unquote (String.ofList (takeValue value.toList)))
      | _ => pure ()
  match (input.splitOn (quote key)) with
  | _ :: right :: _ =>
    let rest := right.trimAscii.toString
    if rest.startsWith ":" then
      return some (unquote (String.ofList (takeValue ((rest.drop 1).trimAscii.toString.toList))))
  | _ => pure ()
  return none

def readConfig (s : JState) (t : String) : JState :=
  let editor := (field? "editor" t).getD s.editor
  let conflict := match field? "conflict" t with
    | some "true" => true | some "false" => false | _ => s.conflict
  {s with editor, conflict}

-- Store escaped records in a single atomically replaced registry. Embedded
-- tabs and newlines in Unix names cannot introduce new records.
def registryText (s : JState) : String :=
  let loc := if s.current.isEmpty then "" else
    "current\t" ++ escape s.current ++ "\t" ++ escape s.rel ++ "\n"
  loc ++ String.join (s.vaults.map fun (k,v) =>
    "vault\t" ++ escape k ++ "\t" ++ escape v ++ "\n")

def readRegistry (s : JState) (input : String) : JState :=
  let acc := (input.splitOn "\n").foldl (init := s) fun st line =>
    match line.splitOn "\t" with
    | ["current", name, path] => {st with current := unescape name, rel := normalRel "" (unescape path)}
    | ["vault", name, root] =>
      let p := unescape root
      if p.startsWith "/" then {st with vaults := (unescape name,p) :: st.vaults} else st
    | _ => st
  {acc with vaults := acc.vaults.reverse}

def loadAt (p : Layout) : Act JState := letI := actMonad; do
  let base : JState := {cfgDir := p.configDir}
  let cfgPath := joinPath p.configDir "config"
  let statePath := joinPath p.dataDir "vaults"
  let cfg ← fileText cfgPath
  let data ← fileText statePath
  if cfg.isNone && !(← existsPath cfgPath) then
    let _ ← mkdirs p.configDir
    let _ ← atomicText cfgPath (configText base)
  if data.isNone && !(← existsPath statePath) then
    let _ ← mkdirs p.dataDir
    let _ ← atomicText statePath ""
  return readRegistry (readConfig base (cfg.getD "")) (data.getD "")

def saveChanges (p : Layout) (old new : JState) : Act Unit := letI := actMonad; do
  if old.editor != new.editor || old.conflict != new.conflict then
    let _ ← atomicText (joinPath p.configDir "config") (configText new)
  if old.vaults != new.vaults || old.current != new.current || old.rel != new.rel then
    let _ ← atomicText (joinPath p.dataDir "vaults") (registryText new)

end Jot.Store

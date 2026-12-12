import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import LojitaCtx.Oracle.PosixFunctor
import Ownership.PosixFunctor
import Ts.Types
import Ts.Host
import Ts.InitRepo
import LojitaCtx.Posix.Tty
namespace Ts.Wizard
open Ts.Types Ts.Host LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle Ownership.PosixFunctor

def labels := ["Parser name","CamelCase name","Title (human-readable name)","Description",
  "Repository URL","Funding URL","TextMate scope","File types (space-separated)","Version",
  "License","Author name","Author email","Author URL","Package namespace","Bindings",
  "Does the config above look correct?"]
def keys := ["name","camelcase","title","description","repository","funding","scope","file_types","version",
  "license","author","email","url","namespace"]
def options := ["c","go","java","node","python","rust","swift","zig"]
def chosen := ["c","go","node","python","rust","swift"]
def reset := "\x1b[0m"
def erase := "\r\x1b[2K"
def dim (x : String) := "\x1b[38;5;8m" ++ x ++ reset
def green (x : String) := "\x1b[32m" ++ x ++ reset
def bold (x : String) := "\x1b[1m" ++ x ++ reset
def clearMenu := "\x1b[9A" ++ String.join (List.replicate 9 (erase ++ "\x1b[1B")) ++ "\x1b[9A"

structure State where
  fields : List String := []
  index : Nat := 0
  input : String := ""
  echo : String := ""
  selected : List String := chosen
  cursor : Nat := 0

def State.val (s : State) (i : Nat) := s.fields[i]?.getD ""
def State.label (s : State) := bold (labels[s.index]?.getD "")
def State.fallback (s : State) :=
  match s.index with
  | 1 => String.join ((InitRepo.words (s.val 0)).map String.capitalize)
  | 2 => s.val 1
  | 3 => s.val 2 ++ " grammar for tree-sitter"
  | 4 => "https://github.com/tree-sitter/tree-sitter-" ++ s.val 0
  | 6 => "source." ++ s.val 0
  | 7 => s.val 0
  | 8 => "0.1.0"
  | 9 => "MIT"
  | 13 => "io.github.tree-sitter"
  | 15 => "y/n"
  | _ => ""

def State.bindings (s : State) := J.obj (options.map fun k => (k, .bool (s.selected.contains k)))
def State.types (s : State) := J.arr ((((s.val 7).splitOn " ").filter (· != "")).map J.str)
def State.summary (s : State) : J :=
  .obj ((keys.zipIdx.map (fun (k,i) => (k,if i == 7 then s.types else .str (s.val i)))) ++ [("bindings",s.bindings)])

def State.manifest (s : State) : J :=
  let author := J.obj [("name",.str (s.val 10)),("email",.str (s.val 11)),("url",.str (s.val 12))]
  let grammar := J.obj [("name",.str (s.val 0)),("camelcase",.str (s.val 1)),("title",.str (s.val 2)),
    ("scope",.str (s.val 6)),("file-types",s.types),("injection-regex",.str ("^" ++ s.val 0 ++ "$")),
    ("class-name",.str ("TreeSitter" ++ s.val 1))]
  .obj [("$schema",.str "https://tree-sitter.github.io/tree-sitter/assets/schemas/config.schema.json"),
    ("grammars",.arr [grammar]),("metadata",.obj [("version",.str (s.val 8)),("license",.str (s.val 9)),
    ("description",.str (s.val 3)),("authors",.arr [author]),
    ("links",.obj [("repository",.str (s.val 4)),("funding",.str (s.val 5))])]),("bindings",s.bindings)]

def State.menu (s : State) :=
  "Bindings:\n" ++ String.join (options.zipIdx.map fun (k,i) =>
    (if s.cursor == i then "> " else "  ") ++ (if s.selected.contains k then "[x] " else "[ ] ") ++ k ++ "\n")

def State.ask (s : State) :=
  let hint := if s.fallback.isEmpty || s.index == 3 || s.index == 4 then "" else dim ("(" ++ s.fallback ++ ")") ++ " "
  if s.index == 14 then "\x1b[?25l" ++ s.menu else
    "\x1b[33m?" ++ reset ++ " " ++ s.label ++ " " ++ hint ++ dim "›" ++
      (if s.index == 15 then "\x1b[?25l" else " ")

def State.doneLine (s : State) (value : String) :=
  let first := if [9,13].contains s.index then "\n" ++ erase ++ "\x1b[1A" ++ erase ++ "\x1b[1B\x1b[1A" else erase
  first ++ green "✔" ++ " " ++ s.label ++ " " ++ dim "·" ++ " " ++ green value ++ "\n"

def advance (c : Ctx) (s : State) (ch : Char) : State ⊕ Out := Id.run do
  if ch.toNat == 3 || ch.toNat == 4 then return .inr {code := 130}
  let enter := ch == '\r' || ch == '\n'
  if s.index == 15 then
    if ch.toLower == 'y' then
      let dir := norm (c.get "grammar-path")
      let cfg := s.manifest
      let o := InitRepo.generate c dir cfg.pretty cfg
      return .inr {o with writes := (join dir "tree-sitter.json",cfg.pretty)::o.writes, stderr := s.doneLine "yes" ++ "\x1b[?25h" ++ o.stderr}
    if ch.toLower == 'n' then
      return .inl {echo := s.doneLine "no" ++ "\x1b[?25h" ++ ({} : State).ask}
    return .inl {s with echo := ""}
  if s.index == 14 then
    if enter then
      let t := {s with index := 15}
      let echo := clearMenu ++ "Bindings: " ++ String.intercalate ", " (options.filter s.selected.contains) ++
        "\n\x1b[?25hYour current configuration:\n" ++ s.summary.pretty ++ "\n" ++ t.ask
      return .inl {t with echo}
    let mut t := s
    if ch == ' ' then
      let opt := options[s.cursor]?.getD ""
      t := {s with selected := if s.selected.contains opt then s.selected.erase opt else opt::s.selected}
    else if ch == 'j' || ch == 'B' then t := {s with cursor := (s.cursor+1)%8}
    else if ch == 'k' || ch == 'A' then t := {s with cursor := (s.cursor+7)%8}
    else return .inl {s with echo := ""}
    return .inl {t with echo := clearMenu ++ t.menu}
  if enter then
    let v := if s.input == "" then s.fallback else s.input
    let retry := fun msg => Sum.inl {s with echo := erase ++ msg ++ s.ask,input := ""}
    if v == "" && (s.index == 0 || s.index == 10) then return retry ""
    if s.index == 0 && v.toList.any (fun x => !(x.isLower || x.isDigit || x == '_')) then
      return retry "\x1b[31m✘\x1b[0m \x1b[31mThe name must be lowercase and contain only letters, digits, and underscores\x1b[0m\n"
    let t := {s with index := s.index+1, fields := s.fields ++ [v], input := ""}
    return .inl {t with echo := s.doneLine v ++ t.ask}
  if ch.toNat == 127 || ch.toNat == 8 then
    return .inl {s with input := (s.input.dropEnd 1).toString,echo := if s.input.isEmpty then "" else "\x08 \x08"}
  return .inl {s with input := s.input.push ch,echo := String.singleton ch}

def dialogue (c : Ctx) :=
  PosixMachine.loop ({echo := ({} : State).ask} : State) fun s =>
    (writeAll hIo {fd := 2,remaining := bytes s.echo}).andThen <|
      PosixMachine.ofFree (A := State ⊕ Out) do
        let .ok data ← FreeSys.call (PolyOp.observe (.stream 0 1 none)).toSys hIo | return .inr {code := 1}
        let some x := (data : ByteArray).data[0]? | return .inr {code := 1}
        return advance c s (Char.ofNat x.toNat)

def set (a : Termios) := FreeSys.call (PolyOp.setAttr (.ttyAttr 0 .now a)).toSys hTty
def start (c : Ctx) :=
  (PosixMachine.ofFree do
    let r ← FreeSys.call (PolyOp.getAttr (.ttyAttr 0)).toSys hTty
    let a := match r with | .ok v => v | _ => canonTermios
    let _ ← set {a with echo := false,icanon := false,isig := false}
    return a).bind fun a =>
    (dialogue c).bind fun o => (PosixMachine.ofFree (set a)).map fun _ => o

end Ts.Wizard

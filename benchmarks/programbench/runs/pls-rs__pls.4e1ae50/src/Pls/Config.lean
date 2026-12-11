import Pls.CfgYaml
import Pls.Types
import LojitaCtx.Posix.Types
namespace Pls.Config
open Pls.Types Pls.CfgYaml

inductive Collapse where
  | name (parent : String)
  | ext (extension : String)
  deriving Repr, Inhabited

structure Rule where
  pattern : String
  icons : List String := []
  importance : Option Int := none
  style : Option String := none
  collapse : Option Collapse := none
  deriving Repr, Inhabited

structure Data where
  icons : List (String × String) := []
  specs : List Rule := []
  resetIcons : Bool := false
  resetSpecs : Bool := false
  deriving Repr, Inhabited

private def lookup {A : Type} (xs : List (String × A)) (k : String) :=
  (xs.find? (fun (n,_) => n == k)).map Prod.snd

private def put {A : Type} (xs : List (String × A)) (k : String) (v : A) :=
  (k,v) :: xs.filter (fun p => p.1 != k)

private def found : Value → String
  | .nil => "unit"
  | .boolean b => s!"bool {b}"
  | .integer i => (if i < 0 then "signed" else "unsigned") ++ " int " ++ "\x60" ++ toString i ++ "\x60"
  | .number n => "float \x60" ++ n ++ "\x60"
  | .string s => "string " ++ reprStr s
  | .obj _ => "map"
  | .seq _ => "sequence"
  | .anchored .. | .alias .. => "alias"

private def whereAt (key file : String) :=
  " for key \"" ++ key ++ "\" in " ++ file ++ " YAML file"

private def wrong (v : Value) (expect key file : String) :=
  "invalid type: found " ++ found v ++ ", expected " ++ expect ++ whereAt key file

private def strAt (v : Value) (key file : String) : Except String String :=
  match v with
  | .string s => .ok s
  | x => .error (wrong x "a string" key file)

private def rootType : Value → String
  | .nil => "unit value"
  | .integer i => "integer \x60" ++ toString i ++ "\x60"
  | .boolean b => "boolean \x60" ++ toString b ++ "\x60"
  | x => found x

/-- Give diagnostics a path relative to the invocation directory when possible. -/
def displayPath (cwd path : String) : String :=
  let parts := path.splitOn "/"
  let cs := parts.filter (fun c => c != "." && !c.isEmpty)
  let normal := (if path.startsWith "/" then "/" else "") ++ "/".intercalate cs
  let pre := if cwd.endsWith "/" then cwd else cwd ++ "/"
  if normal.startsWith pre then String.ofList (normal.toList.drop pre.length) else normal

private def doc (file text : String) : Except String (List (String × Value)) := do
  if text.trimAsciiStart.toString.startsWith "[" then
    throw ("invalid type: sequence, expected a map in " ++ file ++ " YAML file")
  let root ← (parse text).mapError (fun m => m ++ " in " ++ file ++ " YAML file")
  match root with
  | .obj fields => pure fields
  | x => throw ("invalid type: " ++ rootType x ++ ", expected a map in " ++ file ++ " YAML file")

private def collapseValue (v : Value) (key file : String) : Except String Collapse := do
  let variantErr (s atKey : String) := "unknown variant: found \x60" ++ s ++
    "\x60, expected \x60\x60name\x60 or \x60ext\x60\x60" ++ whereAt atKey file
  match v with
  | .string t =>
    if t == "name" || t == "ext" then
      throw ("invalid type: found unit variant, expected newtype variant" ++ whereAt key file)
    else throw (variantErr t key)
  | .obj xs =>
    let some (t,x) := (xs.mergeSort (·.1 ≤ ·.1)).head? | throw (wrong v "enum" key file)
    let k := key ++ "." ++ t
    match t with
    | "ext" => return .ext (←strAt x k file)
    | "name" => return .name (←strAt x k file)
    | _ => throw (variantErr t k)
  | x => throw (wrong x "enum Collapse" key file)

private def readRule (regexError : String → Option String) (v : Value) (idx : Nat) (file : String) :
    Except String Rule := do
  let rootKey := "default.specs." ++ toString idx
  let .obj kv := v | throw (wrong v "struct Spec" rootKey file)
  let mut r : Rule := {pattern := ""}
  let mut pat := false
  for (k,x) in kv.mergeSort (·.1 ≤ ·.1) do
    let key := rootKey ++ "." ++ k
    match k, x with
    | "pattern", _ =>
      let s ← strAt x key file
      if let some err := regexError s then throw (err ++ whereAt key file)
      r := { r with pattern := s }; pat := true
    | _, .nil => pure ()
    | "importance", .integer i =>
      if i < -128 || i > 127 then throw ("invalid value " ++ found x ++ ", expected i8" ++ whereAt key file)
      r := { r with importance := some i }
    | "importance", _ => throw (wrong x "i8" key file)
    | "icons", .seq items =>
      let keys ← items.zipIdx.mapM (fun (y,j) => strAt y (key ++ "." ++ toString j) file)
      r := { r with icons := keys }
    | "icons", _ => throw (wrong x "a sequence" key file)
    | "collapse", _ => r := {r with collapse := some (←collapseValue x key file)}
    | "style", _ => r := {r with style := some (←strAt x key file)}
    | _, _ => pure ()
  if !pat then throw ("missing field \x60pattern\x60" ++ whereAt rootKey file)
  return r

private structure Raw where
  cells : List (String × (String × Value)) := []
  rules : List (String × Value) := []
  badCells : Option (String × Value) := none
  badRules : Option (String × Value) := none
  resetIcons : Bool := false
  baseSpecs : Nat := 24
  deriving Inhabited

def sourceErrors (files : List (String × String)) : List String :=
  files.filterMap fun (f,t) => match doc f t with | .error e => some e | .ok _ => none

private def addFile (r : Raw) (file content : String) : Except String Raw := do
  let fs ← doc file content
  let mut r := r
  match lookup fs.reverse "icons" with
  | none => pure ()
  | some (.obj xs) =>
    let cells := xs.foldl (fun acc p => put acc p.1 (file,p.2)) r.cells
    r := {r with cells, badCells := none}
  | some v => r := {r with cells := [], badCells := some (file,v), resetIcons := true}
  match lookup fs.reverse "specs" with
  | none => pure ()
  | some (.seq xs) => r := {r with rules := r.rules ++ xs.map (file,·), badRules := none}
  | some v => r := {r with rules := [], baseSpecs := 0, badRules := some (file,v)}
  return r

/-- Decode first the global file, then the listing-local file. Each pair is
(display path, YAML text); absent files are omitted. The validator can be the
same one used by --only / --exclude. -/
def decode (files : List (String × String)) (regexError : String → Option String := fun _ => none) :
    Except String Data := do
  let mut r : Raw := {}
  let mut docErrors : List String := []
  for (f,t) in files do
    match addFile r f t with
    | .ok next => r := next
    | .error msg => docErrors := msg :: docErrors
  if !docErrors.isEmpty then throw ("\n".intercalate docErrors.reverse)
  if let some (f,v) := r.badCells then throw (wrong v "a map" "default.icons" f)
  let icons ← (r.cells.mergeSort (·.1 ≤ ·.1)).mapM fun (k,f,v) => do
    return (k, ←strAt v ("default.icons." ++ k) f)
  if let some (f,v) := r.badRules then throw (wrong v "a sequence" "default.specs" f)
  let specs ← r.rules.zipIdx.mapM (fun ((f,v),i) => readRule regexError v (i+r.baseSpecs) f)
  return {icons, specs, resetIcons := r.resetIcons, resetSpecs := r.baseSpecs == 0}

def builtins : List (String × String) := [
  ("dir",""),("file"," "),("audio","󰓃"),("video","󰕧"),("image","󰋩"),("json",""),
  ("config",""),("git","󰊢"),("github",""),("rust",""),("markdown",""),("block_device","󰋊"),
  ("apple",""),("char_device",""),("pls",""),("missing",""),("book",""),("text",""),
  ("law",""),("lock",""),("symlink","󰌹"),("source",""),("fifo","󰟥"),("test","󰙨"),
  ("package",""),("socket","󰟨"),("shell",""),("broom","󰃢"),
  ("container",""),("runner","󰜎"),("env","")]

structure Effects where
  glyph : String
  importance : Option Int := none
  collapse : Option Collapse := none
  styles : List String := []
  deriving Inhabited, Repr

/-- Apply matching rules in source order. Pass the file's basename even for
explicit arguments; the base glyph is Look's undecorated, unpadded value. -/
def resolve (cfg : Data) (regexMatch : String → String → Bool) (basename baseGlyph : String)
    (typeKey : String := "file") : Effects :=
  let key := if baseGlyph.trimAscii.isEmpty then some "file"
    else ((builtins.find? (·.2 == baseGlyph)).map Prod.fst)
  let iconFor (k : String) := (lookup cfg.icons k).orElse (fun _ => if cfg.resetIcons then none else lookup builtins k)
  let glyph := (key.bind iconFor).getD (if cfg.resetIcons then (iconFor typeKey).getD " " else baseGlyph)
  cfg.specs.foldl (init := {glyph}) fun e r =>
    if !(regexMatch r.pattern basename) then e
    else {
      glyph := (r.icons.findSome? iconFor).getD e.glyph
      importance := r.importance.orElse (fun _ => e.importance)
      collapse := r.collapse.orElse (fun _ => e.collapse)
      styles := e.styles ++ r.style.toList
    }

/-- Compute the name of a potential principal; the caller checks sibling
membership and the collapse CLI flag. -/
def principal (basename : String) : Collapse → String
  | .name n => n
  | .ext e =>
    let parts := basename.splitOn "."
    let stem := if parts.length ≤ 1 || (parts.length == 2 && basename.startsWith ".") then basename
      else ".".intercalate parts.dropLast
    if e.isEmpty then stem else stem ++ "." ++ e

end Pls.Config

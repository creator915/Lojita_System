import Argc.Types
namespace Argc.EvalBase
open Argc.Types

/-- Shell word, with a spelling stable between the command, declarations and ARGC_VARS. -/
def quote (s : String) : String :=
  if s.isEmpty || s.toList.any (fun c => " \t\n|&;<>($`\\\"'*?[#~=)%".toList.contains c) then
    "'" ++ s.replace "'" "'\\''" ++ "'"
  else s

def defaultWord (s : String) := if s.startsWith "`" && s.endsWith "`" then s else quote s
def wordsOf (xs : List String) := String.intercalate " " xs
def arrayOf (xs : List String) := "( " ++ wordsOf xs ++ " )"
def varOf (p : Param) := "argc_" ++ sanitize p.id
def optName (p : Param) := if p.longName.isEmpty then p.shortName else p.longName
def notes (p : Param) := if p.notations.isEmpty then [p.id.toUpper.replace "_" "-"] else p.notations
def note (p : Param) := (notes p).headD ""
def dots (b : Bool) := if b then "..." else ""

def optionLabel (p : Param) : String :=
  let repeated := p.multi && (notes p).length == 1
  let ns := if p.kind == .flag then [] else (notes p).map fun n =>
    if repeated && !p.required then "[" ++ n ++ "]" else "<" ++ n ++ ">"
  optName p ++ (if ns.isEmpty then "" else (if p.assigned then "=" else " ") ++ wordsOf ns) ++
    dots (if ns.isEmpty then p.multi else repeated)

def argLabel (p : Param) : String :=
  (if p.required then "<" ++ note p ++ ">" else "[" ++ note p ++ "]") ++ dots (p.multi || p.terminated)

def commandName (s : Script) (c : Cmd) := String.intercalate "-" (s.name :: c.path)
def findChild (s : Script) (c : Cmd) (k : String) :=
  (s.children c).find? (fun x => x.name == k || x.aliases.contains k)
def childNames (s : Script) (c : Cmd) := (s.children c).flatMap fun sub => sub.name :: sub.aliases

private def digit64 (i : Nat) : Char :=
  if i < 26 then Char.ofNat ('A'.toNat + i)
  else if i < 52 then Char.ofNat ('a'.toNat + i - 26)
  else if i < 62 then Char.ofNat ('0'.toNat + i - 52)
  else if i == 62 then '+' else '/'

private def encodeLoop : List UInt8 → String → String
  | a :: b :: c :: xs, acc =>
    let u := a.toNat
    let v := b.toNat
    let w := c.toNat
    encodeLoop xs ((((acc.push (digit64 (u / 4))).push (digit64 (u%4*16 + v/16))).push
      (digit64 (v%16*4 + w/64))).push (digit64 (w%64)))
  | [a, b], acc =>
    let u := a.toNat
    let v := b.toNat
    (((acc.push (digit64 (u/4))).push (digit64 (u%4*16 + v/16))).push (digit64 (v%16*4))).push '='
  | [a], acc =>
    ((acc.push (digit64 (a.toNat/4))).push (digit64 (a.toNat%4*16))) ++ "=="
  | [], acc => acc

def base64 (s : String) : String := encodeLoop s.toUTF8.data.toList ""

/-- Usually EOF; avoid accidentally terminating the diagnostic for multiline quoted input. -/
private def hereTag (msg : String) : String :=
  let ls := (msg.splitOn "\n").map (fun l => String.ofList (l.toList.dropWhile (· == '\t')))
  if ls.contains "EOF" then "EOF" ++ String.ofList (List.replicate (msg.length + 1) '_') else "EOF"

def displayMessage (code : Nat) (msg : String) : String :=
  let tag := hereTag msg
  "command cat >&2 <<-'" ++ tag ++ "' \n" ++ msg ++ "\n" ++ tag ++ "\nexit " ++ toString code ++ "\n"

def errMessage (msg : String) := displayMessage 1 ("error: " ++ msg)
def unexpected (s : String) := "unexpected argument `" ++ s ++ "` found"
def invalidValue (val subject : String) (choices : List String) :=
  "invalid value `" ++ val ++ "` for " ++ subject ++ "\n  [possible values: " ++ String.intercalate ", " choices ++ "]"

def missing (env : Bool) (ls : List String) :=
  "the following required " ++ (if env then "environments" else "arguments") ++
  " were not provided:\n  " ++ String.intercalate "\n  " ls

def splitValues (p : Param) (vs : List String) :=
  if p.delim.isEmpty then vs else vs.flatMap (fun v => v.splitOn p.delim)

def boundName (p : Param) :=
  if p.bindEnv == "$$" then (sanitize p.id).toUpper else (p.bindEnv.dropPrefix "$").toString
def boundValue (p : Param) (env : Env) := if p.bindEnv.isEmpty then none else getKV env (boundName p)

inductive Special where
  | help | version | unknown (key : String)
  deriving Repr, Inhabited

structure Use where
  param : Param
  name : String
  vals : List String
  deriving Repr, Inhabited

structure Frame where
  cmd : Cmd
  uses : List Use := []
  specials : List Special := []
  symbols : List (String × String) := []
  deriving Repr, Inhabited

structure Matched where
  frames : List Frame
  last : Frame
  pos : List String
  separator : Option Nat := none
  cmdIndex : Nat := 0
  lastOpt : Option String := none
  deriving Repr, Inhabited

/-- Generated parts have different scopes: only variable declarations go into ARGC_VARS. -/
structure Bindings where
  vars : List String := []
  positionalWords : List String := []
  deriving Repr, Inhabited

def addVar (b : Bindings) (p : Param) (value : String) :=
  { b with vars := b.vars ++ [varOf p ++ "=" ++ value] }

def dotenvSource := "_argc_load_dotenv() {\n    local env_file=\"$1\" env_vars=\"\"\n    if [[ -f \"$env_file\" ]]; then\n        while IFS='=' read -r key value; do\n            if [[ \"$key\" == $'#'* ]] || [[ -z \"$key\" ]]; then\n                continue\n            fi\n            if [[ -z \"${!key+x}\" ]]; then\n                env_vars=\"$env_vars $key=$value\"\n            fi\n        done < <(cat \"$env_file\"; echo \"\")\n        if [[ -n \"$env_vars\" ]]; then\n            eval \"export $env_vars\"\n        fi\n    fi\n}\n_argc_load_dotenv "
def requireToolsSource := "\n_argc_require_tools() {\n    local tool missing_tools=()\n    for tool in \"$@\"; do\n        if ! command -v \"$tool\" >/dev/null 2>&1; then\n            missing_tools+=(\"$tool\")\n        fi\n    done\n    if [[ \"${#missing_tools[@]}\" -gt 0 ]]; then\n        echo \"error: missing tools: ${missing_tools[*]}\" >&2\n        exit 1\n    fi\n}\n_argc_require_tools "

end Argc.EvalBase

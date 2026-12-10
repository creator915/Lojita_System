import LojitaCtx.Posix.Types
namespace Argc.Types

inductive Kind where
  | flag | option | arg | env
  deriving BEq, Repr, Inhabited

structure Param where
  kind : Kind := .arg
  id : String := ""
  longName : String := ""
  shortName : String := ""
  desc : String := ""
  notations : List String := []
  required : Bool := false
  multi : Bool := false
  delim : String := ""
  terminated : Bool := false
  prefixed : Bool := false
  assigned : Bool := false
  defaultVal : Option String := none
  choices : List String := []
  choiceFn : String := ""
  validateFn : Bool := true
  bindEnv : String := ""
  inherited : Bool := false
  lineNo : Nat := 0
  deriving Repr, Inhabited

structure Cmd where
  path : List String := []
  fn : String := ""
  desc : String := ""
  aliases : List String := []
  params : List Param := []
  version : Option String := none
  metadata : List (String × String) := []
  lineNo : Nat := 0
  deriving Repr, Inhabited

structure Script where
  name : String := ""
  file : String := ""
  source : String := ""
  root : Cmd := {}
  cmds : List Cmd := []
  functions : List String := []
  deriving Repr, Inhabited

abbrev Env := List (String × String)
def getKV (kvs : List (String × String)) (key : String) : Option String :=
  (kvs.find? (fun p => p.1 == key)).map Prod.snd
def Cmd.getMeta (c : Cmd) (key : String) := if key == "version" then c.version.orElse (fun _ => getKV c.metadata key) else getKV c.metadata key
def Cmd.opts (c : Cmd) := c.params.filter (fun p => p.kind == .flag || p.kind == .option)
def Cmd.args (c : Cmd) := c.params.filter (fun p => p.kind == .arg)
def Cmd.envs (c : Cmd) := c.params.filter (fun p => p.kind == .env)
def Cmd.name (c : Cmd) : String := c.path.getLast?.getD ""
def Script.children (s : Script) (c : Cmd) := s.cmds.filter (fun child => child.path.dropLast == c.path)
def Script.fullName (s : Script) (c : Cmd) := String.intercalate " " (s.name :: c.path)
def scriptName (file : String) := (((file.splitOn "/").getLast?.getD "").dropSuffix ".sh").toString
def Param.numArgs (p : Param) : Nat × Nat :=
  if p.kind == .flag then (0,0) else
  let n := max 1 p.notations.length
  let last := p.notations.getLast?.getD ""
  if p.terminated then (n,32767) else if last.endsWith "*" then (n-1,32767) else if last.endsWith "+" then (n,32767)
  else if last.endsWith "?" then (n-1,n) else (n,n)
def Param.isArray (p : Param) : Bool := p.multi || p.terminated || p.delim != "" || p.numArgs.2 > 1
def sanitize (s : String) := s.map (fun c => if c.isAlphanum || c == '_' then c else '_')

def termWidth? (e : Env) : Option Nat := do
  let raw ← getKV e "TERM_WIDTH"
  let n ← (raw.dropPrefix "+").toString.toNat?
  if n ≤ 18446744073709551615 then some n else none

end Argc.Types

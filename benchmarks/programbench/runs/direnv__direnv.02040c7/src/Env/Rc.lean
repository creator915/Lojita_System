import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.ExtTypes
import Env.Types
import Env.Config
import Env.Codec
import Env.Quote
import Env.Dotenv
import Env.Zlib
import Env.Dump
namespace Env.Rc
open LojitaCtx.Posix Env.Types
open Env.Config

open Env.Dump

structure RC where
  path : String
  content : String
  allowPath : String
  denyPath : String
  allowed : Nat
  watches : List Watch
  deriving Inhabited

def mkdirs (cwd p : String) : Sys (Option String) := do
  let mut dir := ""
  for part in (absPath cwd p).splitOn "/" do
    if part == "" then continue
    dir := dir ++ "/" ++ part
    if ← isDir dir then continue
    let r ← FreeSys.call (PolyOp.mutate (.graph (.mkdir none (b dir) 0o755))).toSys hFs
    match r with
    | .err e => return some ("mkdir " ++ dir ++ ": " ++ errMsg e)
    | _ => pure ()
  return none

def unlink (path : String) : Sys Unit := do
  let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none (b path) false))).toSys hFs
  return ()

def writeFile (path : String) (data : ByteArray) (mode := 0o644) : Sys (Option String) := do
  let flags : OpenFlags := {access := .writeOnly, create := true, trunc := true, nofollow := true, cloexec := true}
  match ← FreeSys.call (PolyOp.acquire (.openFile none (b path) flags mode)).toSys hFs with
  | .ok fd =>
    outBytes fd data
    close fd
    return none
  | .err e => return some ("open " ++ path ++ ": " ++ errMsg e)
  | _ => return some ("open " ++ path ++ ": would block")

def regular (p : String) : Sys Bool := do
  let .ok st ← stat p | return false
  return decide (st.kind = .regular)

def discover (dir : String) (names : List String) : Sys (Option String) := do
  let mut d := dir
  for _ in [:dir.length+1] do
    for name in names do
      let path := absPath d name
      if ← regular path then return some path
    if d == "/" then break
    d := parent d
  return none

def findRc (c : Context) (dir : String) :=
  discover dir (if c.dotenv then [".envrc",".env"] else [".envrc"])

def readRc (c : Context) (path : String) : Sys (Option RC) := do
  if !(← regular path) then return none
  let .ok data ← readBytes path | return none
  let tag := (path ++ "\n").toUTF8
  let allowPath := c.dataDir ++ "/allow/" ++ Codec.shaHex (ByteArray.append tag data)
  let denyPath := c.dataDir ++ "/deny/" ++ Codec.shaHex tag
  let trusted := c.exact.contains path || c.prefixes.any (path.startsWith ·)
  let ws ← [path,allowPath,denyPath].mapM (fun p => observe (absPath c.cwd p))
  let allowed := if (ws[2]?.getD default).exists_ then 2 else if trusted || (ws[1]?.getD default).exists_ then 0 else 1
  return some {path, content := (String.fromUTF8? data).getD "", allowPath, denyPath, allowed, watches := ws}

def found (c : Context) (dir : String) : Sys (Option RC) := do
  let some p ← findRc c dir | return none
  readRc c p

def loaded (c : Context) : Sys (Option RC) := do
  let p := getv c.env "DIRENV_FILE"
  if p == "" || getv c.env "DIRENV_WATCHES" == "" then return none
  let .ok ws := getWatches c.env | return none
  let some rc ← readRc c p | return none
  return some {rc with watches := ws}

def updatePermission (c : Context) (rc : RC) (grant : Bool) : Sys UInt32 := do
  let out := if grant then rc.allowPath else rc.denyPath
  let other := if grant then rc.denyPath else rc.allowPath
  if let some e ← mkdirs c.cwd (parent (absPath c.cwd out)) then return ← fail e
  if let some e ← writeFile out (rc.path ++ "\n").toUTF8 then return ← fail e
  unlink other
  let required := getv c.env "DIRENV_REQUIRED"
  if grant && required != "" then
    for rel in required.splitOn ":" do
      let p := absPath (parent rc.path) ("./" ++ rel)
      if !(← existsPath p) then return ← fail ("required file does not exist: " ++ rel)
      emit 1 ("direnv: allowing " ++ rel ++ "\n")
  return 0

def permission (c : Context) (args : List String) (grant : Bool) : Sys UInt32 := do
  let path := absPath c.cwd (args.headD "")
  match ← stat path false with
  | .err e => return ← fail ("lstat " ++ path ++ ": " ++ errMsg e)
  | _ => pure ()
  let some rc ← found c path | fail ((if c.dotenv then ".envrc or .env" else ".envrc") ++ " file not found")
  updatePermission c rc grant

def reload (c : Context) : Sys UInt32 := do
  let some rc ← found c c.cwd | fail ".envrc not found"
  let p := rc.path
  let r ← FreeSys.call (PolyOp.setAttr (.utimes none (some (b p)) .now .now true)).toSys hFs
  match r with
  | .err e => fail ("chtimes " ++ p ++ ": " ++ errMsg e)
  | _ => return 0

def prune (c : Context) : Sys UInt32 := do
  let dir := c.dataDir ++ "/allow"
  match ← listDir dir with
  | .error e => fail e
  | .ok names =>
    for name in names do
      let p := dir ++ "/" ++ name
      if !(← regular p) then continue
      let .ok tag ← readText p | continue
      let path := trim tag
      if path == "" then continue
      let rc ← readRc c path
      if rc.map RC.allowPath != some p then unlink p
    return 0

def requiredError (p : String) : Option String :=
  if p.startsWith "/" then some ("require_allowed: path must be relative: " ++ p)
  else if p.contains ".." then some ("require_allowed: path must not contain '..': " ++ p)
  else none

def requireMessage (ps : List String) : String :=
  String.intercalate " and " ps ++ (if ps.length == 1 then " requires" else " require") ++
    " approval. Run 'direnv allow' to approve."

def checkRequired (args : List String) : Sys UInt32 := do
  let sh :: tail := args | fail "a shell name is required"
  let _ :: ps := tail | fail "an envrc path is required"
  if ps.isEmpty then return ← fail "at least one file path is required"
  if !shells.contains sh then return ← fail (badShell sh)
  if let some err := ps.findSome? requiredError then
    return ← success ("log_error " ++ Quote.bashWord err ++ ";\nexit 1;\n")
  success ((← renderSys sh [("DIRENV_REQUIRED",some (String.intercalate ":" ps))]) ++
    "log_error " ++ Quote.bashWord (requireMessage ps) ++ ";\nexit 0;\n")

def timestamp (t : Nat) : String := Id.run do
  let mut days := t / 86400
  let mut year := 1970 + (days / 146097) * 400
  days := days % 146097
  let leap := fun (y : Nat) => y % 4 == 0 && (y % 100 != 0 || y % 400 == 0)
  for _ in [:400] do
    let n := if leap year then 366 else 365
    if days < n then break
    year := year+1
    days := days-n
  let mut m := 1
  for n in [31, if leap year then 29 else 28,31,30,31,30,31,31,30,31,30,31] do
    if days < n then break
    days := days-n
    m := m+1
  return toString year ++ "-" ++ pad m 2 ++ "-" ++ pad (days+1) 2 ++ "T" ++
    pad (t/3600%24) 2 ++ ":" ++ pad (t/60%60) 2 ++ ":" ++ pad (t%60) 2 ++ "Z"

def relative (cwd path : String) : String := Id.run do
  if !path.startsWith "/" then return path
  let mut d := cwd
  let mut lead := ""
  for _ in [:cwd.length+1] do
    if path == d then return if lead == "" then "." else (lead.dropEnd 1).toString
    if d == "/" then return lead ++ (path.drop 1).toString
    if path.startsWith (d ++ "/") then return lead ++ (path.drop (d.length+1)).toString
    d := parent d
    lead := lead ++ "../"
  return path

def statusRC (cwd label : String) (rc : Option RC) : String :=
  match rc with
  | none => "No .envrc or .env " ++ label.toLower ++ "\n"
  | some rc =>
    let watches := String.join (rc.watches.map fun w =>
      let path := relative (parent (absPath cwd rc.path)) w.path
      label ++ " watch: " ++ quote path ++ " - " ++ timestamp w.time.toNat ++ "\n")
    label ++ " RC path " ++ rc.path ++ "\n" ++ watches ++ label ++ " RC allowed " ++
      toString rc.allowed ++ "\n" ++ label ++ " RC allowPath " ++ rc.allowPath ++ "\n"

def rcJson : Option RC → String
  | none => "null"
  | some r => "{\"allowed\":" ++ toString r.allowed ++ ",\"path\":" ++ quote r.path ++ "}"

def status (c : Context) (args : List String) : Sys UInt32 := do
  let l ← loaded c
  let f ← found c c.cwd
  if args.head? == some "--json" then
    return ← success (pretty 8 0 ("{\"config\":{\"ConfigDir\":" ++ quote c.config ++ ",\"SelfPath\":" ++ quote c.self ++
      "},\"state\":{\"foundRC\":" ++ rcJson f ++ ",\"loadedRC\":" ++ rcJson l ++ "}}") ++ "\n")
  success ("direnv exec path " ++ c.self ++ "\nDIRENV_CONFIG " ++ c.config ++ "\nbash_path " ++ c.bash ++
    "\ndisable_stdin " ++ toString c.disableStdin ++ "\nwarn_timeout " ++ c.timeout ++
    "\nwhitelist.prefix [" ++ String.intercalate " " c.prefixes ++ "]\nwhitelist.exact map[" ++
    String.intercalate " " (c.exact.map (· ++ ":true")) ++ "]\n" ++ statusRC c.cwd "Loaded" l ++ statusRC c.cwd "Found" f)

end Env.Rc

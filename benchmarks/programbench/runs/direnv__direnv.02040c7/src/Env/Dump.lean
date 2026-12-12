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
namespace Env.Dump
open LojitaCtx.Posix Env.Types
open Env.Config

def pack (s : String) : String := Codec.encode (Zlib.compress s.toUTF8) true

def unpack (s : String) : Except String String := do
  let bs ← (Codec.decode s true).mapError ("unmarshal() base64 decoding: " ++ ·)
  if bs.size < 2 then throw "unmarshal() zlib opening: unexpected EOF"
  match Zlib.decompress bs with
  | .ok data => return (String.fromUTF8? data).getD ""
  | .error e =>
    if e == "invalid zlib header" then throw "unmarshal() zlib opening: zlib: invalid header"
    if e == "bad zlib checksum" then throw "unmarshal() zlib decoding: zlib: invalid checksum"
    throw "unmarshal() zlib decoding: unexpected EOF"

-- Separate only top-level tokens, preserving escaped strings and nested JSON.
def pieces (s : String) (sep : Char) : List String := Id.run do
  let mut depth := 0
  let mut quoted := false
  let mut escaped := false
  let mut cur := ""
  let mut acc := []
  for c in s.toList do
    if quoted then
      if escaped then escaped := false
      else if c == '\\' then escaped := true
      else if c == '"' then quoted := false
    else if c == '"' then quoted := true
    else if c == '[' || c == '{' then depth := depth + 1
    else if c == ']' || c == '}' then depth := depth - 1
    else if c == sep && depth == 0 then
      acc := trim cur :: acc
      cur := ""
      continue
    cur := cur.push c
  if trim cur != "" then acc := trim cur :: acc
  return acc.reverse

def items (s : String) := pieces (((trim s).drop 1).dropEnd 1).toString ','

def jsonString (x : String) : String := Id.run do
  if !x.startsWith "\"" then return x
  let mut s := ""
  let mut esc := false
  let mut u := 0
  let mut n := 0
  for c in (unquote x).toList do
    if u > 0 then
      n := n * 16 + (if c.isDigit then c.toNat - 48 else c.toLower.toNat - 87)
      u := u-1
      if u == 0 then s := s.push (Char.ofNat n)
    else if esc then
      esc := false
      if c == 'u' then
        u := 4
        n := 0
      else
        s := s.push (match c with
          | 'n' => '\n' | 'r' => '\r' | 't' => '\t' | 'b' => Char.ofNat 8 | 'f' => Char.ofNat 12 | _ => c)
    else if c == '\\' then esc := true
    else s := s.push c
  return s

def fields (s : String) : Vars :=
  (items s).filterMap fun p =>
    match pieces p ':' with
    | [k,v] => some (jsonString k, v)
    | _ => none

def vars (s : String) : Vars := (fields s).map (fun (k,x) => (k,jsonString x))

def pretty : Nat → Nat → String → String
  | 0, _, s => s
  | d+1, indent, s =>
    let spaces := String.ofList (List.replicate indent ' ')
    let indent' := indent+2
    let p := pretty d indent'
    let nested := fun (xs : List String) =>
      if xs.isEmpty then "" else
      "\n" ++ spaces ++ "  " ++ String.intercalate (",\n" ++ spaces ++ "  ") xs ++ "\n" ++ spaces
    if s.startsWith "[" then "[" ++ nested ((items s).map p) ++ "]"
    else if s.startsWith "{" then
      let fs := (fields s).mergeSort fun x y => decide (x.1 ≤ y.1)
      "{" ++ nested (fs.map fun (k,v) => quote k ++ ": " ++ p v) ++ "}"
    else s

def render (sh : String) (ch : Changes) : String :=
  match sh with
  | "json" => json ch true
  | "elvish" | "murex" => json ch ++ "\n"
  | "gzenv" => pack (json ch)
  | _ => Quote.render sh ch

def renderSys (sh : String) (ch : Changes) : Sys String := do
  if sh != "gha" then return render sh ch
  let mut out := ""
  for (key,v) in ch do
    let some val := v | continue
    let .ok random ← FreeSys.call (PolyOp.observe (.entropy 16)).toSys hClock | continue
    let sep := "ghadelimiter_" ++ String.join ((ByteArray.data random).toList.map (fun x => hexByte x.toNat))
    out := out ++ key ++ "<<" ++ sep ++ "\n" ++ val ++ "\n" ++ sep ++ "\n"
  return out

def difference (old new : Vars) : Changes :=
  let dels := old.filterMap fun (k,_) =>
    if (lookup new k).isSome then none else some (k, none)
  dels ++ (changes (new.filter fun (k,v) => lookup old k != some v))

def delta (old new : Vars) : String :=
  let p := changes (old.filter fun (k,v) => lookup new k != some v)
  let n := changes (new.filter fun (k,v) => lookup old k != some v)
  pack ("{\"p\":" ++ json p ++ ",\"n\":" ++ json n ++ "}")

def restore (env : Vars) : Except String Vars := do
  let s := getv env "DIRENV_DIFF"
  if s == "" then return env
  let v ← unpack s
  if v.startsWith "[" then throw "unmarshal() json parsing: json: cannot unmarshal array into Go value of type cmd.EnvDiff"
  let f := fields v
  let p := vars (getv f "p")
  let n := vars (getv f "n")
  return setVars ((unset env "DIRENV_DIFF").filter (fun (k,_) => (lookup n k).isNone)) (changes p)

def dotenv (c : Context) (args : List String) : Sys UInt32 := do
  let sh := args.headD "bash"
  let path := args[1]?.getD ".env"
  match ← readText path with
  | .error e => fail e
  | .ok t =>
    match Dotenv.parse c.env t with
    | .error e => fail e
    | .ok vs =>
      if !shells.contains sh then return ← fail (badShell sh)
      success ((← renderSys sh (changes vs)) ++ "\n")

def dump (c : Context) (args : List String) : Sys UInt32 := do
  let sh := args.headD "gzenv"
  let mut fd := 1
  if let some path := args[1]? then
    match ← FreeSys.call (PolyOp.acquire (.openFile none (b path) {access := .writeOnly, trunc := true} 0)).toSys hFs with
    | .ok f => fd := f
    | .err e => return ← fail ("open " ++ path ++ ": " ++ errMsg e)
    | _ => return 1
  if !shells.contains sh then
    if fd != 1 then close fd
    return ← fail (badShell sh)
  emit fd ((← renderSys sh (changes c.env)) ++ "\n")
  if fd != 1 then close fd
  return 0

def applyDump (c : Context) (args : List String) : Sys UInt32 := do
  let path :: rest := args | fail "not enough arguments"
  if !rest.isEmpty then return ← fail "too many arguments"
  match ← readText path with
  | .error e => fail e
  | .ok t =>
    match unpack t with
    | .error e => fail e
    | .ok s =>
      if s.startsWith "[" then return ← fail "unmarshal() json parsing: json: cannot unmarshal array into Go value of type cmd.Env"
      success (render "bash" (difference c.env (vars s)) ++ "\n")

def showDump (args : List String) : Sys UInt32 := do
  let dump :: _ := args | fail "missing DUMP argument"
  match unpack dump with
  | .error e => fail e
  | .ok s => success (pretty 32 0 s ++ "\n")

structure Watch where
  path : String
  time : Int := 0
  exists_ : Bool := false
  deriving Inhabited

def encodeWatch (w : Watch) :=
  "{\"path\":" ++ quote w.path ++ ",\"modtime\":" ++ toString w.time ++ ",\"exists\":" ++ toString w.exists_ ++ "}"

def watches (ws : List Watch) : String := pack ("[" ++ String.intercalate "," (ws.map encodeWatch) ++ "]")

def getWatches (env : Vars) : Except String (List Watch) := do
  let x := getv env "DIRENV_WATCHES"
  if x == "" then return []
  let raw ← unpack x
  if !raw.startsWith "[" then throw "unmarshal() json parsing: json: cannot unmarshal object into Go value of type []cmd.FileTime"
  return (items raw).map fun s =>
    let v := vars s
    {path := getv v "path", time := (getv v "modtime").toInt?.getD 0, exists_ := getv v "exists" == "true"}

def observe (p : String) : Sys Watch := do
  match ← stat p with
  | .ok st =>
    let link ← stat p false
    let mtime := match link with
      | .ok other => max st.mtimeNs other.mtimeNs
      | _ => st.mtimeNs
    return ⟨p, Int.ofNat (mtime / 1000000000), true⟩
  | _ => return {path := p}

def insertWatch (ws : List Watch) (w : Watch) :=
  if ws.any (·.path == w.path) then ws.map (fun a => if a.path == w.path then w else a)
  else ws ++ [w]

def changed (w : Watch) : Sys (Option String) := do
  let now ← observe w.path
  if now.exists_ != w.exists_ then return some (if now.exists_ then "newly created" else "is missing (Stat)")
  if now.time != w.time then return some "has changed"
  return none

def stale (ws : List Watch) : Sys Bool := do
  for w in ws do
    if (← changed w).isSome then return true
  return false

def walk (p : String) (ws : List Watch) : Sys (List Watch) := do
  let mut todo := [p]
  let mut out := ws
  for _ in [:65536] do
    let path :: more := todo | break
    todo := more
    out := insertWatch out (← observe path)
    let .ok st ← stat path false | continue
    if st.kind = .directory then
      let .ok names ← listDir path | continue
      todo := names.map (absPath path) ++ todo
  return out

def watchCmd (c : Context) (cmd : String) (args : List String) : Sys UInt32 := do
  if cmd == "current" && args.isEmpty then return ← fail "missing PATH argument"
  if cmd == "watch" && args.isEmpty then return ← fail "a path is required to add to the list of watches"
  if cmd == "watch-dir" && args.length < 2 then return ← fail "a directory is required to add to the list of watches"
  let sh := args.headD "bash"
  if cmd != "watch-print" && cmd != "current" && !shells.contains sh then return ← fail (badShell sh)
  if cmd == "watch-dir" then
    let path := args[1]?.getD ""
    if !(← existsPath path) then return ← fail ("dir '" ++ path ++ "' does not exist")
  let mut ws := []
  match getWatches c.env with
  | .error e => return ← fail e
  | .ok initial => ws := initial
  if cmd == "current" then
    let p := absPath c.cwd sh
    let file := "File \"" ++ p ++ "\" "
    let some w := ws.find? (·.path == p) | return ← fail (file ++ "is unknown")
    if let some e ← changed w then return ← fail (file ++ e)
    return 0
  if cmd == "watch-print" then
    let sep := if sh == "--null" then "\x00" else "\n"
    return ← success (String.join (ws.map (·.path ++ sep)))
  if cmd == "watch-list" then
    let .ok bytes ← readFd 0 | return 1
    let lines := ((String.fromUTF8? bytes).getD "").splitOn "\n"
    for line in lines.dropLast, i in [:lines.length] do
      let err := "line " ++ toString (i+1) ++ ": "
      if !line.contains ' ' then return ← fail (err ++ "expected to contain two elements")
      let (n,path) := split1 line " "
      let some t := (n.dropPrefix "+").toString.toInt? | return ← fail (err ++ "strconv.Atoi: parsing " ++ quote n ++ ": invalid syntax")
      ws := insertWatch ws ⟨absPath c.cwd path, t, true⟩
  else if cmd == "watch-dir" then
    let path := args[1]?.getD ""
    ws ← walk (absPath c.cwd path) ws
  else
    for p in args.drop 1 do
      ws := insertWatch ws (← observe (absPath c.cwd p))
  success (← renderSys sh [("DIRENV_WATCHES", some (watches ws))])

end Env.Dump

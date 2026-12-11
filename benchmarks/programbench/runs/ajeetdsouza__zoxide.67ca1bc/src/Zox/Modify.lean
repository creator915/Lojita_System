import Zox.Types
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
namespace Zox.Modify
open Zox.Types
open LojitaCtx.Posix

private def uintBounded (s : String) (upper : Nat) : Except String Nat := do
  if s.isEmpty then throw "cannot parse integer from empty string"
  let ds := if s.startsWith "+" then s.toList.drop 1 else s.toList
  if ds.isEmpty then throw "invalid digit found in string"
  ds.foldlM (init := 0) fun n c => do
    if !c.isDigit then throw "invalid digit found in string"
    let m := n * 10 + (c.toNat - 48)
    if m > upper then throw "number too large to fit in target type"
    return m

/-- Available to dispatch before opening the database (after validating exclude globs). -/
def maxAge? (ctx : Context) : Except String Nat :=
  let s := ctx.var "_ZO_MAXAGE" "10000"
  (uintBounded s 4294967295).mapError fun why =>
    "unable to parse _ZO_MAXAGE as integer: " ++ s ++ "\n\nCaused by:\n    " ++ why

private def errnoMessage (e : Errno) : String :=
  let m := match e with
    | .ENOENT => "No such file or directory"
    | .ENOTDIR => "Not a directory"
    | .EACCES => "Permission denied"
    | .EPERM => "Operation not permitted"
    | .ELOOP => "Too many levels of symbolic links"
    | .ENAMETOOLONG => "File name too long"
    | .EINVAL => "Invalid argument"
    | .EINTR => "Interrupted system call"
    | .EIO => "Input/output error"
    | _ => "Unknown error " ++ toString e.code
  m ++ " (os error " ++ toString e.code ++ ")"

private def rooted (rev : List String) := "/" ++ String.intercalate "/" rev.reverse
private abbrev Walk := List String → List String → Sys (Except String String)

/-- Ordinary descent consumes components. A symlink restarts descent at its parent
    (or at root), with its target components ahead of the unprocessed suffix. -/
private def descend (jump : Walk) (rev : List String) : List String → Sys (Except String String)
  | [] => pure (.ok (rooted rev))
  | s :: ss => do
    if s.isEmpty || s == "." then return ← descend jump rev ss
    if s == ".." then return ← descend jump (rev.drop 1) ss
    let path := rooted (s :: rev)
    match ← statPath path false with
    | .err e => return .error (errnoMessage e)
    | .wouldBlock _ => return .error (errnoMessage .EAGAIN)
    | .ok st =>
      if st.kind == .symlink then
        match ← FreeSys.call (PolyOp.getAttr (.readlink none (bytes path))).toSys hFs with
        | .err e => return .error (errnoMessage e)
        | .wouldBlock _ => return .error (errnoMessage .EAGAIN)
        | .ok bs =>
          let some dest := String.fromUTF8? bs.toByteArray | return .error "path is not valid UTF-8"
          return ← jump (if dest.startsWith "/" then [] else rev) (dest.splitOn "/" ++ ss)
      if !ss.isEmpty && st.kind != .directory then return .error (errnoMessage .ENOTDIR)
      descend jump (s :: rev) ss

/-- At most 40 symlink expansions, independent of the number of path components. -/
private def walk : Nat → Walk
  | 0 => descend (fun _ _ => pure (.error (errnoMessage .ELOOP)))
  | n+1 => descend (walk n)

private def addPath (ctx : Context) (p : String) : Sys (Except String String) := do
  if ctx.var "_ZO_RESOLVE_SYMLINKS" != "1" then return .ok (absolute ctx p)
  let path := appendPath ctx.cwd p
  let r ← walk 40 [] (path.splitOn "/")
  return r.mapError fun why => "could not resolve path: " ++ p ++ "\n\nCaused by:\n    " ++ why

private def swapRemove (a : Array Entry) (i : Nat) : Array Entry :=
  match a.back? with
  | some last => if i < a.size then (a.setIfInBounds i last).pop else a
  | none => a

/-- Age once per successful nonempty batch. The database compacts from the end,
    moving the last live entry into each vacated slot. -/
private def age (limit : Float) (db : Db) : Db :=
  let total := db.foldl (fun x d => x + d.rank) 0.0
  if total > limit then
    let factor := limit * 0.9 / total
    let aged := (List.range db.length).reverse.foldl (init := db.toArray) fun a i =>
      match a[i]? with
      | some e =>
        let r := e.rank * factor
        if r < 1.0 then swapRemove a i else a.setIfInBounds i {e with rank := r}
      | none => a
    aged.toList
  else db

private def nonnegative (r : Float) : Float := if r > 0.0 then r else 0.0

private def visit (p : String) (r : Float) (t : Nat) : Db → Db
  | [] => [⟨p, nonnegative r, t⟩]
  | e :: es => if e.path == p then {e with rank := nonnegative (e.rank + r), time := t} :: es
               else e :: visit p r t es

private def addAll (ctx : Context) (incr limit : Float) (db : Db) (dirty : Bool) :
    List String → Sys Reply
  | [] => pure {save := if dirty then some (age limit db) else none}
  | x :: xs => do
    match ← addPath ctx x with
    | .error msg => return fail msg
    | .ok p =>
      if p.contains '\n' || p.contains '\r' || ctx.excluded p then
        return ← addAll ctx incr limit db dirty xs
      if !(← isDir p) then return fail ("not a directory: " ++ p)
      addAll ctx incr limit (visit p incr ctx.now db) true xs

private def removeOne (p : String) (db : Db) : Option Db := do
  let i ← db.findIdx? (fun e => e.path == p)
  return (swapRemove db.toArray i).toList

private def removeAll (ctx : Context) (c : Call) (db : Db) : Reply := Id.run do
  if c.args.isEmpty then return {}
  let mut entries := db
  for p in c.args do
    let some es := (removeOne p entries).orElse (fun _ => removeOne (absolute ctx p) entries)
      | return fail ("path not found in database: " ++ p)
    entries := es
  return {save := some entries}

private def floatError (s : String) := if s.isEmpty then "cannot parse float from empty string" else "invalid float literal"

-- Rust's unsigned decimal fragments have no underscores. Do not accept a
-- second exponent sign just because the common converter strips an initial '+'.
private def rank? (s : String) : Option Float := do
  guard (!s.contains '_' && !(s.toLower.contains "e+-"))
  parseFloat? s

private def invalidEntry (line : String) := "import error\n\nCaused by:\n    invalid entry: " ++ line

private def invalidField (key val why : String) :=
  "import error\n\nCaused by:\n    0: invalid " ++ key ++ ": " ++ val ++ "\n    1: " ++ why

private def rankValue (s : String) : Except String Float :=
  match rank? s with
  | some r => .ok r
  | none => .error (invalidField "rank" s (floatError s))

private def parseZ (line : String) : Except String Entry := do
  -- Split from the right so that '|' can occur any number of times in a path.
  let ep :: rest := (line.splitOn "|").reverse | throw (invalidEntry line)
  let t ← (uintBounded ep 18446744073709551615).mapError (invalidField "epoch" ep)
  let r :: pathParts := rest | throw (invalidEntry line)
  let n ← rankValue r
  if pathParts.isEmpty then throw (invalidEntry line)
  return ⟨String.intercalate "|" pathParts.reverse, n, t⟩

private def parseAutojump (line : String) : Except String Entry := do
  let r :: pathParts := line.splitOn "\t" | throw (invalidEntry line)
  if pathParts.isEmpty then throw (invalidEntry line)
  let n ← rankValue r
  return ⟨String.intercalate "\t" pathParts, 1.0 / (1.0 + (-n).exp), 0⟩

/-- The trailing CR is a terminator only in a CRLF pair. -/
private def importLines (parser : String → Except String Entry) (rev : Db) :
    List String → Except String Db
  | [] => .ok rev.reverse
  | s :: ss =>
    let line := if !ss.isEmpty && s.endsWith "\r" then (s.dropEnd 1).toString else s
    if line.isEmpty then importLines parser rev ss else
      match parser line with
      | .error msg => .error msg
      | .ok e => importLines parser (e :: rev) ss

private def mergeImported (all : Db) : Db :=
  let a := (all.mergeSort fun x y => x.path ≤ y.path).toArray
  let merged := (List.range (a.size - 1)).reverse.foldl (init := a) fun rows i =>
    match rows[i]?, rows[i+1]? with
    | some x, some y => if x.path != y.path then rows else
        let m := {x with rank := x.rank + y.rank, time := max x.time y.time}
        swapRemove (rows.setIfInBounds i m) (i+1)
    | _, _ => rows
  merged.toList

private def doImport (ctx : Context) (c : Call) (db : Db) : Reply := Id.run do
  let some input := String.fromUTF8? ctx.input.toByteArray
    | return fail ("could not open database for importing: " ++ c.args.headD "" ++
        "\n\nCaused by:\n    stream did not contain valid UTF-8")
  if !db.isEmpty && !c.has "merge" then
    return fail "current database is not empty, specify --merge to continue anyway"
  let parser := if c.opt "from" == some "autojump" then parseAutojump else parseZ
  match importLines parser [] (input.splitOn "\n") with
  | .error msg => return fail msg
  | .ok [] => return {}
  | .ok es => return {save := some (mergeImported (db ++ es))}

def run (ctx : Context) (c : Call) (db : Db) : Sys Reply := do
  match c.cmd with
  | "add" =>
    let s := (c.opt "score").getD "1"
    let some n := rank? s | return {
      code := 2
      err := "error: invalid value '" ++ s ++ "' for '--score <SCORE>': " ++ floatError s ++
        "\n\nFor more information, try '--help'.\n"}
    match maxAge? ctx with
    | .ok m => addAll ctx n (Float.ofScientific m false 0) db false c.args
    | .error msg => return fail msg
  | "remove" => return removeAll ctx c db
  | "import" => return doImport ctx c db
  | _ => return fail ("unknown command: " ++ c.cmd)

end Zox.Modify

import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Tty
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import Ds.Types
import Ds.Info
import Ds.Host
import Ds.Dates
import Ds.Query
namespace Ds.Context
open LojitaCtx.Posix Ds.Types Ds.Info Ds.Host Ds.Dates Ds.Query

-- Gob stream type declarations for State, Query, []int, []string and Time.
private def header : Bytes :=
  [31,127,3,1,1,5,83,116,97,116,101,1,255,128,0,1,1,1,7,67,111,110,116,101,120] ++
  [116,1,255,130,0,0,0,255,176,255,129,3,1,1,5,81,117,101,114,121,1,255,130,0,1] ++
  [13,1,3,67,109,100,1,12,0,1,3,73,68,115,1,255,132,0,1,4,84,97,103,115,1] ++
  [255,134,0,1,8,65,110,116,105,84,97,103,115,1,255,134,0,1,7,80,114,111,106,101,99] ++
  [116,1,12,0,1,12,65,110,116,105,80,114,111,106,101,99,116,115,1,255,134,0,1,3,68] ++
  [117,101,1,255,136,0,1,10,68,97,116,101,70,105,108,116,101,114,1,12,0,1,8,80,114] ++
  [105,111,114,105,116,121,1,12,0,1,8,84,101,109,112,108,97,116,101,1,4,0,1,4,84] ++
  [101,120,116,1,12,0,1,13,73,103,110,111,114,101,67,111,110,116,101,120,116,1,2,0,1] ++
  [4,78,111,116,101,1,12,0,0,0,19,255,131,2,1,1,5,91,93,105,110,116,1,255,132] ++
  [0,1,4,0,0,22,255,133,2,1,1,8,91,93,115,116,114,105,110,103,1,255,134,0,1] ++
  [12,0,0,16,255,135,5,1,1,4,84,105,109,101,1,255,136,0,0,0]

private def bigEnd (n width : Nat) : Bytes :=
  (List.range width).reverse.map fun i => UInt8.ofNat (n / 256^i)

private def size (n : Nat) : Bytes :=
  if n < 128 then [UInt8.ofNat n]
  else
    let body := (bigEnd n 8).dropWhile (· == 0)
    UInt8.ofNat (256 - body.length) :: body

private def blob (v : Bytes) := size v.length ++ v
private def string (s : String) : Bytes := if s.isEmpty then [] else blob (b s)
private def strings (xs : List String) : Bytes :=
  if xs.isEmpty then [] else size xs.length ++ xs.flatMap (fun s => blob (b s))

def encode (q : Query) : Bytes := Id.run do
  let time := if q.date == "" then [] else
    blob ([1] ++ bigEnd (Dates.absolute q.date) 8 ++ [0,0,0,0,0,0])
  let fields : List Bytes := [string q.cmd, [], strings q.tags, strings q.neg,
    string q.project, strings q.exclude, time, string q.dateFilter,
    string q.priority, if q.template == 0 then [] else size (q.template.toNat * 2),
    string q.summary, if q.ignore then [1] else [], string q.note]
  let mut delta := 1
  let mut body : Bytes := [255,128,1]
  for field in fields do
    if field.isEmpty then delta := delta + 1
    else
      body := body ++ size delta ++ field
      delta := 1
  return header ++ blob (body ++ [0,0])

private def natural (bs : Bytes) := bs.foldl (fun n c => n * 256 + c.toNat) 0
private def readN (bs : Bytes) : Nat × Bytes :=
  match bs with
  | [] => (0,[])
  | x :: xs =>
    if x < 128 then (x.toNat, xs)
    else (natural (xs.take (256 - x.toNat)), xs.drop (256 - x.toNat))

private def readBlob (bs : Bytes) : Bytes × Bytes :=
  let (n,rest) := readN bs
  (rest.take n, rest.drop n)

private def readStrings (bs : Bytes) : List String × Bytes := Id.run do
  let (n,rest) := readN bs
  let mut rest := rest
  let mut items := []
  for _ in [:min n rest.length] do
    let (v,tail) := readBlob rest
    items := str v :: items
    rest := tail
  return (items.reverse, rest)

def decode (bs : Bytes) : Except String Query := do
  if bs.isEmpty then throw "EOF"
  unless bs.take header.length == header do throw "unexpected EOF"
  let (body,_) := readBlob (bs.drop header.length)
  let mut rest := body.drop 3
  let mut idx := 0
  let mut q : Query := {}
  for _ in [:14] do
    let (delta, xs) := readN rest
    if delta == 0 then break
    idx := idx + delta
    if [3,4,6].contains idx then
      let (vs,tail) := readStrings xs
      rest := tail
      q := if idx == 3 then {q with tags := vs} else if idx == 4 then {q with neg := vs}
           else {q with exclude := vs}
    else if idx == 10 || idx == 12 then
      let (v,tail) := readN xs
      rest := tail
      q := if idx == 10 then {q with template := Int.ofNat (v/2)} else {q with ignore := v != 0}
    else
      let (v,tail) := readBlob xs
      rest := tail
      q := match idx with
        | 1 => {q with cmd := str v}
        | 5 => {q with project := str v}
        | 7 => {q with date := Dates.fromAbsolute (natural ((v.drop 1).take 8))}
        | 8 => {q with dateFilter := str v}
        | 9 => {q with priority := str v}
        | 11 => {q with summary := str v}
        | 13 => {q with note := str v}
        | _ => q
  return q

def path (c : Config) := joinPath c.repo ".git/dstask/state.bin"
def overrideCtx (c : Config) := getenv c.env "DSTASK_CONTEXT"

def readState (c : Config) : Job (Except String Query) := letI := jobMonad; do
  let p := path c
  let msg := "Failed to parse state gob: " ++ p ++ ", "
  match ← run (.read p) with
  | .ok bs => return (decode bs).mapError (msg ++ ·)
  | .err .ENOENT => return .ok {}
  | .err .EISDIR => return .error (msg ++ "read " ++ p ++ ": is a directory")
  | _ => return .error ("Failed to open " ++ p ++ " for reading: ")

def contextCmd (c : Config) (q old : Query) : Job Output := letI := jobMonad; do
  if c.args.length == 1 then return { out := old.describe ++ "\n" }
  if overrideCtx c != "" then return fail "setting context not allowed while DSTASK_CONTEXT is set"
  let newQ := if c.args[1]? == some "none" then ({} : Query) else q
  if newQ.ids != [] then return fail "context cannot contain IDs"
  if newQ.summary != "" then return fail "context cannot contain text"
  let .ok _ ← run (.write (path c) (encode newQ)) | return fail "Failed to save state"
  return {}

def contextLine (c : Config) (q : Query) : String :=
  if q.describe == "" then "" else
  "\x1b[33mActive context" ++ (if overrideCtx c == "" then "" else " (set by DSTASK_CONTEXT)") ++
  ": " ++ q.describe ++ "\x1b[0m\n"

end Ds.Context

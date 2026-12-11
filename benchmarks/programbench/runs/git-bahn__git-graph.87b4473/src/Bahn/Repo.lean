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
import Std.Data.HashMap
import Bahn.Host
import Bahn.Setup
namespace Bahn.Repo
open LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle Bahn.Types Bahn.Host

def parseRef (line : String) : Option Ref := do
  let name :: hash :: target :: _ := line.splitOn " " | none
  let h := if target == "" then hash else target
  if name.startsWith "refs/heads/" then
    return { name := (name.drop 11).toString, hash := h }
  if name.startsWith "refs/remotes/" then
    return { name := (name.drop 13).toString, hash := h, remote := true }
  if name.startsWith "refs/tags/" then
    return { name := (name.drop 5).toString, hash := h, tag := true }
  none

def records : List String → Array Commit → Array Commit
  | h :: ps :: an :: ae :: ad :: atime :: cn :: ce :: cd :: ct :: msg :: rest, acc =>
    let c : Commit := {
      hash := h.trimAscii.toString
      parents := if ps == "" then [] else ps.splitOn " "
      author := ⟨an,ae,ad,atime.toInt?.getD 0⟩
      committer := ⟨cn,ce,cd,ct.toInt?.getD 0⟩
      message := msg }
    records rest (acc.push c)
  | _, acc => acc

def pretty := "--format=%H%x00%P%x00%an%x00%ae%x00%ad%x00%at%x00%cn%x00%ce%x00%cd%x00%ct%x00%B%x00"

-- The ready frontier is a max-priority queue. Ties keep the root in
-- place; removing a root promotes the final element before sifting.
def push (q : Array Commit) (c : Commit) : Array Commit := Id.run do
  let mut a := q.push c
  let mut i := q.size
  for _ in [:q.size] do
    if i == 0 then break
    let p := (i-1)/2
    if a[p]!.committer.epoch >= c.committer.epoch then break
    a := (a.set! i a[p]!).set! p c
    i := p
  return a

def pop (q : Array Commit) : Array Commit := Id.run do
  if q.size <= 1 then return #[]
  let c := q.back!
  let mut a := q.pop.set! 0 c
  let mut i := 0
  for _ in [:q.size] do
    let l := 2*i+1
    if l >= a.size then break
    let j := if l+1 < a.size && a[l+1]!.committer.epoch > a[l]!.committer.epoch then l+1 else l
    if a[j]!.committer.epoch <= c.committer.epoch then break
    a := (a.set! i a[j]!).set! j c
    i := j
  return a

def order (cs : Array Commit) (refs : List Ref) (limit : Option Nat) : Array Commit := Id.run do
  let mut table : Std.HashMap String Commit := {}
  let mut count : Std.HashMap String Nat := {}
  for c in cs do
    table := table.insert c.hash c
    for p in c.parents do
      count := count.insert p (count.getD p 0 + 1)
  let mut q := #[]
  for ref in refs.reverse do
    if count.contains ref.hash then continue
    if let some c := table[ref.hash]? then
      q := push q c
      count := count.insert ref.hash 0
  let mut result := #[]
  for _ in [:min cs.size (limit.getD cs.size)] do
    let some c := q[0]? | break
    result := result.push c
    q := pop q
    for p in c.parents do
      let n := count.getD p 0 - 1
      count := count.insert p n
      if n == 0 then
        if let some pc := table[p]? then q := push q pc
  return result

def decode (req : Bahn.Setup.Request) (head rs logs : String) : Except Output History := do
  let refs := (rs.splitOn "\n").filterMap parseRef
  let h := head.trimAscii.toString
  let name := if h.startsWith "ref: refs/heads/" then (h.drop 16).toString else ""
  let hash ← if name == "" then pure h else
    match refs.find? fun r => !r.remote && !r.tag && r.name == name with
    | some ref => pure ref.hash
    | none => throw (failure ("reference 'refs/heads/" ++ name ++ "' not found"))
  let cs := records (logs.splitOn "\x00") #[]
  let sorted := order cs refs req.limit
  return {head := name, headHash := hash, commits := sorted, refs := refs.filter fun r => !req.opts.localOnly || !r.remote}

def missingObject (hash : String) : Output :=
  if hash.toList.all (· == '0') then failure "odb: cannot read object: null OID cannot exist"
  else failure ("object not found - no match for id (" ++ hash ++ ")")

def diagnose (req : Bahn.Setup.Request) (head : String) (result : Except Output History) :=
  let name := (head.trimAscii.toString.drop 5).toString
  let valid := name.startsWith "refs/heads/" && !(name.contains "..") && !(name.contains "\n")
  PosixMachine.doneOr (A := Except Output History) <| match result with
  | .error _ =>
    if !valid then .inl result else
      .inr <| (loadFile (join req.dir name)).map fun
        | .ok data =>
          let v := data.trimAscii.toString
          if v.startsWith "ref: " then result
          else if v.length == 40 && v.toList.all (fun c => c.isDigit || ('a' <= c.toLower && c.toLower <= 'f')) then
            .error (missingObject v)
          else .error (failure ("corrupted loose reference file: " ++ name))
        | _ => result
  | .ok _ => .inl result

def read (req : Bahn.Setup.Request) :=
  let run := git req.dir req.opts.skipOwner
  (loadFile (join req.dir "HEAD")).bind fun h =>
  (run ["for-each-ref","--sort=refname","--format=%(refname) %(objectname) %(*objectname)"]).bind fun rs =>
  (run ["log","--no-color","--no-notes","--no-decorate","--no-patch","--encoding=UTF-8",
        "--date=format:%a %b %e %T %Y %z",pretty,"--branches","--tags","--remotes","--"]).bind fun logs =>
    let head := match h with | .ok x => x | _ => ""
    (PosixMachine.doneOr (A := Option String) <|
      if rs.isSome && logs.isSome then .inl none
      else .inr (run ["for-each-ref","--format=%(refname) %(objectname) "])).bind fun raw =>
      match ((raw.getD "").splitOn "\n").filterMap parseRef with
      | first::_ => diagnose req "" (.error (missingObject first.hash))
      | [] => diagnose req head (decode req head (rs.getD "") (logs.getD ""))

end Bahn.Repo

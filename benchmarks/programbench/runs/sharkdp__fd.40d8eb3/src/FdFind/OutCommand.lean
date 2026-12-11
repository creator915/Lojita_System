import FdFind.Types
import FdFind.OutTemplate
namespace FdFind.OutCommand

open FdFind.Types FdFind.OutTemplate

def invalidBatch : String :=
  "error: Only one placeholder allowed for batch commands\n\nUsage: fd [OPTIONS] [pattern] [path]...\n\nFor more information, try '--help'.\n"

inductive Command where
  | each (ts : List Template)
  | batch (pre : List String) (hole : Template) (post : List String)
  deriving Inhabited, Repr

private def batchPlan (ts : List Template) : Except String Command := do
  let before := ts.takeWhile (fun a => !hasField a)
  match ts.drop before.length with
  | hole :: post =>
    if post.any hasField then throw invalidBatch
    return .batch (before.map (expand default)) hole (post.map (expand default))
  | [] => return .batch (before.map (expand default)) [.field .path] []

def parseCommand (argv : List String) (batch : Bool) : Except String Command :=
  let ts := argv.map parse
  let ts := if ts.any hasField then ts else ts ++ [[.field .path]]
  if batch then batchPlan ts else .ok (.each ts)

/-- Both fixed arguments and the suffix after the repeated argument belong to
    every invocation, even to the last short batch. -/
private def groupArgs (pre post : List String) (maxCount maxBytes : Nat)
    (revJobs : List (List String)) (revArgs : List String) (argCount argBytes : Nat) :
    List String → List (List String)
  | [] =>
    let all := if revArgs.isEmpty then revJobs else (pre ++ revArgs.reverse ++ post) :: revJobs
    all.reverse
  | x :: xs =>
    let cost := x.utf8ByteSize + 9
    if argCount != 0 && ((maxCount != 0 && argCount >= maxCount) || argBytes + cost > maxBytes) then
      groupArgs pre post maxCount maxBytes ((pre ++ revArgs.reverse ++ post) :: revJobs) [x] 1 cost xs
    else groupArgs pre post maxCount maxBytes revJobs (x :: revArgs) (argCount+1) (argBytes+cost) xs

def jobs (cmd : Command) (sep : String) (maxCount : Nat) (rt : RunEnv)
    (entries : List Entry) : List (List String) :=
  match cmd with
  | .each ts => entries.map fun e =>
    let v := views sep e
    ts.map (expand v)
  | .batch pre hole post =>
    let envCost := rt.env.foldl (fun n kv => n + kv.1.utf8ByteSize + kv.2.utf8ByteSize + 10) 0
    let fixedCost := (pre ++ post).foldl (fun n s => n + s.utf8ByteSize + 9) 0
    let maxBytes := 2097152 - envCost - fixedCost - 8192
    groupArgs pre post maxCount maxBytes [] [] 0 0 (entries.map (fun e => expand (views sep e) hole))

def lsCommand (color hyperlink : Bool) : Command :=
  .batch ["ls", "-lhd", if color then "--color=always" else "--color=never",
           if hyperlink then "--hyperlink=always" else "--hyperlink=never", "--"] [.field .path] []

end FdFind.OutCommand

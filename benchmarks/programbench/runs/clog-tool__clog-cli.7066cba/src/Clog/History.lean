import Clog.Types
import Clog.Effects
namespace Clog.History
open Clog.Types Clog.Effects

def isoDate (ns : Nat) : String :=
  let z := ns / 86400000000000 + 719468
  let era := z / 146097
  let doe := z % 146097
  let yoe := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
  let doy := doe - (365 * yoe + yoe / 4 - yoe / 100)
  let mp := (5 * doy + 2) / 153
  let day := doy - (153 * mp + 2) / 5 + 1
  let month := if mp < 10 then mp + 3 else mp - 9
  let year := era * 400 + yoe + (if month ≤ 2 then 1 else 0)
  let pad := fun (n : Nat) => (if n < 10 then "0" else "") ++ toString n
  toString year ++ "-" ++ pad month ++ "-" ++ pad day

def err (msg : String) : Response :=
  let esc := String.singleton (Char.ofNat 27)
  { code := 1, stderr := esc ++ "[1;31merror:" ++ esc ++ "[0m " ++ msg ++ "\n" }

def ioError := err "fatal I/O error with output file"
def badVersion := err "Failed to parse version into valid SemVer. Ensure the version is in the X.Y.Z format."

def parseNatField (s : String) : Option Nat := do
  if s.length > 1 && s.startsWith "0" then none else
    let n ← s.toNat?
    if n ≤ 18446744073709551615 then some n else none

private def identifierOk (pre : Bool) (s : String) : Bool :=
  !s.isEmpty && s.toList.all (fun c => c == '-' || c.isDigit ||
    ('A' ≤ c && c ≤ 'Z') || ('a' ≤ c && c ≤ 'z')) &&
    !(pre && s.length > 1 && s.startsWith "0" && s.toList.all Char.isDigit)

private def stripExtra (s : String) : Option String := do
  let release ← match s.splitOn "+" with
    | [r] => some r
    | [r,m] => if (m.splitOn ".").all (identifierOk false) then some r else none
    | _ => none
  match release.splitOn "-" with
  | [r] => some r
  | r :: pre =>
    if ((String.intercalate "-" pre).splitOn ".").all (identifierOk true) then some r else none
  | [] => none

def bump (tag : String) (major minor : Bool) : Option String := do
  let tag := tag.trimAscii.toString
  let pre := if tag.startsWith "v" then "v" else ""
  let body := (tag.drop pre.length).toString
  let nums ← stripExtra body
  let [maj, min, patch] := nums.splitOn "." | none
  let a ← parseNatField maj
  let b ← parseNatField min
  let c ← parseNatField patch
  let (a,b,c) := if major then (a+1,0,0) else if minor then (a,b+1,0) else (a,b,c+1)
  return pre ++ toString a ++ "." ++ toString b ++ "." ++ toString c

def gitAt (g w : Option String) : List String :=
  ["--git-dir=" ++ g.getD ".git", "--work-tree=" ++ w.getD "."]

def latest (g w : Option String) : Script String :=
  letI := scriptMonad
  do
    let tag ← call (.git (gitAt g w ++ ["rev-list", "--tags", "--max-count=1"]))
    return (tag.getD "").trimAscii.toString

def version (raw : Opts) : Script (Except Response (Option String × Bool)) :=
  letI := scriptMonad
  do
    if raw.setversion.isSome then return .ok (raw.setversion, false)
    if !(raw.major || raw.minor || raw.patch) then return .ok (none,false)
    let rev ← latest none none
    if rev.isEmpty then return .error badVersion
    let label ← call (.git (gitAt none none ++ ["describe", "--tags", "--abbrev=0", rev]))
    match bump (label.getD "") raw.major raw.minor with
    | none => return .error badVersion
    | some v => return .ok (some v, !raw.major && !raw.minor)

def fields : List String → List Commit → List Commit
  | h :: s :: b :: rest, acc => fields rest (⟨h,s,b⟩ :: acc)
  | _, acc => acc.reverse

def commits (raw cfg : Opts) : Script (List Commit) :=
  letI := scriptMonad
  do
    -- The config path supplies the default repository location independently
    -- of relative input/output paths, which are interpreted from the caller.
    let parts := (raw.config.getD ".clog.toml").splitOn "/"
    let parent := String.join (parts.dropLast.map (· ++ "/"))
    let g := raw.gitDir <|> some (if parts.dropLast.getLast? == some ".git" then parent else parent ++ ".git")
    let w := raw.workTree <|> some (if parent.isEmpty then "." else parent)
    let fromRef ← match raw.fromRef with
      | some f => pure (some f)
      | none =>
        if raw.latestTag then some <$> latest g w
        else if cfg.latestTag then some <$> latest cfg.gitDir cfg.workTree
        else pure none
    let rev := match fromRef with
      | none => "HEAD"
      | some f => f ++ ".." ++ raw.toRef.getD "HEAD"
    let argv := gitAt g w ++
      ["-c","log.showSignature=false","log", "--no-color","--no-decorate",
       "--no-notes", "--format=%H%x00%s%x00%b", "-z", "--end-of-options", rev, "--"]
    let log ← call (.git argv)
    return fields ((log.getD "").splitOn (String.singleton (Char.ofNat 0))) []

end Clog.History

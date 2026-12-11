import Trim.Types
import Trim.Repo
import Trim.Glob
namespace Trim.Plan
open Trim.Types Trim.Repo

structure Context where
  opts : Trim.Types.Options
  refs : Refs
  bases : List Base
  merged : List String

def Context.isMerged (ctx : Context) (r : Ref) := ctx.merged.contains r.oid

def Context.tracker (ctx : Context) (r : Ref) := ctx.refs.find? (·.upstream == r.full)

def hasScope (ranges : List String) (kind remote : String) : Bool :=
  ranges.contains (kind ++ ":*") || ranges.contains (kind ++ ":" ++ remote)

def allows (ranges : List String) (kind remote : String) : Bool :=
  match kind with
  | "merged-local" => ranges.contains kind || ranges.any (·.startsWith "merged:")
  | "merged-remote" => hasScope ranges "merged" remote || hasScope ranges kind remote
  | "remote" | "diverged" => hasScope ranges kind remote
  | _ => ranges.contains kind

def scanTracking (ranges : List String) : Bool :=
  ranges.any fun x => x != "local" && !x.startsWith "remote:"

inductive Group where
  | keep | mergedLocal | mergedRemote | stray | diverged
  deriving DecidableEq, Inhabited, Repr

structure Row where
  ref : Ref
  group : Group := .keep
  reason : String := ""
  hint : Nat := 0
  suffix : String := ""
  deriving Inhabited, Repr

abbrev Plan := List Row

def protectedBy (ps : List String) (refs : Refs) : Option String :=
  ps.find? (fun p => refs.any (fun r => Trim.Glob.glob p r.short || Trim.Glob.glob p r.full))

def Context.baseReason (ctx : Context) (r : Ref) : Option String := do
  if ctx.bases.any (fun b => r.full == b.source.full || r.full == b.upstream.full) then
    return "base"
  let b ← ctx.bases.find? (fun b => b.source.isRemote && b.source.full == r.upstream)
  return "tracks base `" ++ b.label ++ "`"

-- Only candidates which survive every protection become deletion rows.
-- Diverged pairs share protection and a delete permission, unlike ordinary
-- merged pairs, for which either half may be retained independently.
def candidate (ctx : Context) (r : Ref) (group : Group) (status range : String)
    (other : Option Ref := none) (suffix : String := "") : Row := Id.run do
  let opts := ctx.opts
  let refs := r :: other.toList
  let annotate := fun why => ({ref := r, reason := status ++ ", but: " ++ why} : Row)
  if let some why := refs.findSome? ctx.baseReason then
    return {ref := r, reason := if status == "merged" then why else status ++ ", but: " ++ why}
  if let some p := protectedBy opts.protectedPatterns refs then
    return annotate ("protected by a pattern `" ++ p ++ "`")
  if let some used := refs.find? (fun ref => ref.isLocal && !ref.current && !ref.worktree.isEmpty) then
    return annotate ("worktree at " ++ used.worktree)
  if !allows opts.ranges range r.remote then
    let name := if range == "merged-remote" || range == "diverged" then range ++ ":" ++ r.remote else range
    return annotate ("delete range `" ++ name ++ "` was not given")
  if opts.noDetach && refs.any (·.current) then return annotate "HEAD"
  return {ref := r, group, suffix}

def trackedLocal (ctx : Context) (r : Ref) : Row := Id.run do
  if r.merge.isEmpty || (!r.direct && r.upstream.isEmpty) then return {ref := r}
  if !scanTracking ctx.opts.ranges then return {ref := r, hint := 1}
  if ctx.bases.isEmpty then return {ref := r}
  if r.direct then
    if let some oid := r.peer then
      if !ctx.isMerged r then return {ref := r}
      if oid == r.oid then return candidate ctx r .mergedLocal "merged" "merged-remote"
      return candidate ctx r .mergedLocal ("diverged with " ++ r.remote ++ ", " ++ r.merge) "diverged"
    if ctx.isMerged r then return candidate ctx r .mergedLocal "merged" "merged-local"
    return candidate ctx r .stray "stray" "stray"
  let upstream := getRef ctx.refs r.upstream
  if ctx.isMerged r then
    if let some up := upstream then
      if !ctx.isMerged up then
        return candidate ctx r .mergedLocal ("diverged with " ++ up.full) "diverged" (some up)
    return candidate ctx r .mergedLocal "merged" "merged-local"
  if upstream.isNone || upstream.any ctx.isMerged then
    return candidate ctx r .stray "stray" "stray"
  return {ref := r}

def remoteRow (ctx : Context) (r : Ref) : Row := Id.run do
  if let some tracker := ctx.tracker r then
    if !scanTracking ctx.opts.ranges then return {ref := r, hint := 1}
    if ctx.isMerged r then return candidate ctx r .mergedRemote "merged" "merged-remote"
    if ctx.isMerged tracker then
      return candidate ctx r .diverged ("diverged with " ++ tracker.full) "diverged" (some tracker)
    return {ref := r}
  if ctx.bases.isEmpty then return {ref := r}
  if !allows ctx.opts.ranges "remote" r.remote then return {ref := r, hint := 3}
  if !ctx.isMerged r then return {ref := r}
  return candidate ctx r .mergedRemote "merged non-upstream" "remote" none " (non-upstream)"

def classify (ctx : Context) (r : Ref) : Row :=
  if r.isRemote then remoteRow ctx r
  else if r.tracks then trackedLocal ctx r
  else if !ctx.opts.ranges.contains "local" then {ref := r, hint := 2}
  else if ctx.isMerged r then candidate ctx r .mergedLocal "merged non-tracking" "local" none " (non-tracking)"
  else {ref := r}

def directPeer (ctx : Context) (row : Row) : Option Row := do
  let r := row.ref
  if !r.isLocal || !r.direct || !ctx.isMerged r || row.hint != 0 then none
  let oid ← r.peer
  let label := r.remote ++ ", " ++ r.merge
  let ref : Ref := {full := label, oid, direct := true, remote := r.remote, merge := r.merge}
  let reason := row.reason.replace ("diverged with " ++ label) ("diverged with " ++ r.short)
  return {ref, reason, group := if row.group == .keep then .keep else .diverged}

def build (ctx : Context) : Plan :=
  let rows := ctx.refs.map (classify ctx)
  rows ++ rows.filterMap (directPeer ctx)

def scanList (ctx : Context) : Refs :=
  let tracked := ctx.refs.filter fun r =>
    r.tracks && !r.merge.isEmpty && (!r.upstream.isEmpty || r.direct) && scanTracking ctx.opts.ranges
  let locals := ctx.refs.filter fun r =>
    r.isLocal && !r.tracks && ctx.opts.ranges.contains "local"
  let nonUpstreams := ctx.refs.filter fun r =>
    r.isRemote && (ctx.tracker r).isNone && allows ctx.opts.ranges "remote" r.remote
  tracked ++ locals ++ nonUpstreams

def invalidCandidate (ctx : Context) (invalid : List String) : Option Result := do
  if invalid.isEmpty then none
  let b ← ctx.bases.head?
  let (r,i) ← (scanList ctx).zipIdx.find? fun (r,_) =>
    invalid.contains r.oid || (getRef ctx.refs r.upstream).any (fun u => invalid.contains u.oid)
  let up := getRef ctx.refs r.upstream
  let broken := if invalid.contains r.oid then r else up.getD r
  let kind := if r.isRemote then "NonUpstream" else if r.tracks then "Tracking" else "NonTracking"
  let which := if r.isRemote then "remote: RemoteTracking" else "local: Local"
  let header := "Failed to classify #" ++ toString i ++ ": " ++ kind ++ "BranchClassificationRequest {\n"
  let base := "    base: RemoteTrackingBranch {\n        refname: \"" ++ b.upstream.full ++ "\",\n    },\n"
  let details := "    " ++ which ++ "Branch {\n        refname: \"" ++ r.full ++ "\",\n    },\n"
  let tracking := if !r.tracks then "" else
    match up with
    | none => "    upstream: None,\n"
    | some u => "    upstream: Some(\n        RemoteTrackingBranch {\n            refname: \"" ++ u.full ++ "\",\n        },\n    ),\n"
  return failure (header ++ base ++ details ++ tracking ++ "}\n\nCaused by:\n    " ++ peelError broken)

def toDelete (plan : Plan) : Refs :=
  plan.filterMap fun row => if row.group != .keep then some row.ref else none

def retained (rows : Plan) (locals : Bool) : String :=
  String.join <| rows.filterMap fun row =>
    if row.ref.isLocal != locals || row.group != .keep then none
    else
      let note := if row.hint != 0 then " *" ++ toString row.hint
        else if row.reason.isEmpty then "" else " [" ++ row.reason ++ "]"
      some ("    " ++ row.ref.short ++ note ++ "\n")

def hints (rows : Plan) : String := Id.run do
  if !rows.any (·.hint != 0) then return ""
  let mut msg := "  Some branches are skipped. Consider following to scan them:\n"
  if rows.any (·.hint == 1) then
    msg := msg ++ "    *1: Add `--delete 'merged:*'` flag.\n"
  if rows.any (·.hint == 2) then
    msg := msg ++ "    *2: Set an upstream to make it a tracking branch or add `--delete 'local'` flag.\n"
  let skipped := rows.filter (·.hint == 3)
  if !skipped.isEmpty then
    let scope := match skipped with
      | [r] => r.ref.remote
      | _ => "*"
    msg := msg ++ "    *3: Make it upstream of a tracking branch or add `--delete 'remote:" ++ scope ++ "'` flag.\n"
  return msg

def groupReport (plan : Plan) (group : Group) (title : String) : String :=
  let items := plan.filterMap fun row =>
    if row.group != group then none
    else
      let r := row.ref
      let label := if r.isLocal then r.short else r.remote ++ ", " ++ r.merge
      some ("  - " ++ label ++ row.suffix ++ "\n")
  if items.isEmpty then "" else "Delete " ++ title ++ ":\n" ++ String.join items

def report (plan : Plan) : String :=
  "Branches that will remain:\n  local branches:\n" ++ retained plan true ++
  "  remote references:\n" ++ retained plan false ++ hints plan ++ "\n" ++
  groupReport plan .mergedLocal "merged local branches" ++
  groupReport plan .mergedRemote "merged remote refs" ++
  groupReport plan .stray "stray local branches" ++
  groupReport plan .diverged "diverged remote refs"

end Trim.Plan

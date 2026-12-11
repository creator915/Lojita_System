import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Tty
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.BufferState
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import Xcp.Types
import Xcp.Platform
import Xcp.Patterns
namespace Xcp.Plan
open LojitaCtx.Posix Xcp.Types Xcp.Platform

structure Root where
  src : String
  dst : String
  isDirectory : Bool
  deriving Inhabited, Repr

abbrev Result := Except Output (List Root)

def validate (c : Context) (srcs : List String) (dst : String) : F Result := do
  if srcs.isEmpty then return .error (failure "Invalid source: No source files found.")
  let target ← stat dst
  if !srcs.tail.isEmpty && !isDir target then
    return .error (failure "Invalid destination: Multiple sources and destination is not a directory.")
  let mut roots := []
  for src in srcs do
    info c ("Copying source " ++ quoted src ++ " to " ++ quoted dst)
    let s ← stat src
    if (asOpt s).isNone then return .error (failure "Invalid source: Source does not exist.")
    if isDir s && (asOpt target).isSome && !isDir target then
      return .error (failure "Invalid destination: Cannot copy a directory to a file.")
    if isDir s && !c.o.recursive then
      return .error (failure "Invalid source: Source is directory and --recursive not specified.")
    if norm src == norm dst then
      return .error (failure "Invalid source: Cannot copy a directory into itself")
    let copyTo := if isDir target && !c.o.noTarget then join dst (baseName src) else dst
    if norm src == norm copyTo then
      return .error (failure "Invalid source: Source is same as destination")
    roots := { src, dst := copyTo, isDirectory := isDir s : Root } :: roots
  return .ok roots.reverse

-- Glob expansion runs before arity and source checks. A final recursive
-- wildcard denotes descendants which are directories, not their contents.
structure Search where
  dir : String
  pat : List String
  needDir : Bool
  ancestors : List (Nat × Nat) := []
  deriving Inhabited

structure Expansion where
  pending : List Search := []
  found : List String := []
  inputs : List String := []
  error : Option String := none
  matchDots : Bool := false
  deriving Inhabited

def startSearch (p : String) : Search :=
  let components := parts p
  let components := if components.head? == some "." && !components.tail.isEmpty then components.tail else components
  { dir := if p.startsWith "/" then "/" else "", pat := components, needDir := p.endsWith "/" }

def step (x : Expansion) : F (Pending Expansion ⊕ Except String (List String)) := do
  if let some msg := x.error then return .inr (.error msg)
  let q :: todo := x.pending | return .inr (.ok (x.inputs ++ x.found.reverse))
  let next := { x with pending := todo }
  let d := if q.dir.isEmpty then "." else q.dir
  match q.pat with
  | [] =>
    let st ← stat d q.needDir
    if !q.dir.isEmpty && (if q.needDir then isDir st else (asOpt st).isSome) then
      return .inl (.run { next with found := d :: x.found })
    else return .inl (.run next)
  | comp :: rest =>
    if !comp.any (fun ch => ch == '*' || ch == '?' || ch == '[') then
      let sub := { q with dir := join q.dir comp, pat := rest }
      return .inl (.run { next with pending := sub :: todo })
    let .ok st ← stat d | return .inl (.run next)
    if st.kind != .directory then return .inl (.run next)
    let recursive := comp == "**"
    let key := (st.dev, st.ino)
    if recursive && q.ancestors.contains key then return .inl (.run next)
    let rem := if recursive then rest.dropWhile (· == "**") else rest
    return .inl (.listing (bytes d) none fun listing =>
      if (asOpt listing).isNone then
        {next with error := some ("attempting to read `" ++ d ++ "` resulted in an error: " ++ osError (fault listing))}
      else
      let names := (value listing []).map (fun e => str e.name)
      let names := (names.filter (!·.isEmpty)).mergeSort
      -- A leading literal dot also admits the special directory entries.
      -- Never inject parent traversals into a recursive tree copy.
      let names := if x.matchDots && comp.startsWith "." then ".." :: "." :: names else names
      let subs := names.flatMap fun name =>
        let sub := join (if name == "." || name == ".." then d else q.dir) name
        if recursive then
          let follow := { q with dir := sub, ancestors := key :: q.ancestors }
          if rem.isEmpty then [{ q with dir := sub, pat := [], needDir := true }, follow]
          else [follow]
        else if Xcp.Patterns.matches comp name then [{ q with dir := sub, pat := rem }]
        else []
      let jobs := if recursive && !rem.isEmpty then { q with pat := rem } :: subs else subs
      { next with pending := jobs ++ todo })

def splitPaths (v : Invocation) : List String × String :=
  match v.opts.target with
  | some target => (v.paths, target)
  | none => (v.paths.dropLast, v.paths.getLast?.getD "")

def prepare (c : Context) (v : Invocation) :=
  let (sources, dst) := splitPaths v
  let pats := if c.o.glob then sources else []
  let err := pats.findSome? Xcp.Patterns.globError
  let initial : Expansion := {
    matchDots := !c.o.recursive
    inputs := if c.o.glob then [] else sources
    pending := if err.isSome then [] else pats.map startSearch }
  (drive initial step).bind fun srcs => PosixMachine.ofFree (A := Result) do
    if let some msg := err then return .error (failure msg)
    match srcs with
    | .ok paths => validate c paths dst
    | .error why => return .error (failure why)

end Xcp.Plan

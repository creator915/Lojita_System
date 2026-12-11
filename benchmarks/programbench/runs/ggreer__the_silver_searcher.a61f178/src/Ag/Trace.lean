import Ag.Types
namespace Ag.Trace
open Ag.Types

private def line (msg : String) : String := "DEBUG: " ++ msg ++ "\n"

private def queryText (o : Options) : String :=
  if o.query.isEmpty && (o.listMatch || o.listWithout || o.listNames) then "."
  else o.query

private def regexQuery (o : Options) : Bool :=
  !o.literal && (queryText o).toList.any (fun c => ".^$*+?()[]{}|\\".contains c)

private def attachedWorkers (arg : String) : Option Nat :=
  match arg.splitOn "=" with
  | ["--workers", n] | ["--w", n] | ["-w", n] => n.toNat?
  | _ => none

private def scanWorkers (n : Nat) : List String → Nat
  | [] | "--" :: _ => n
  | "--workers" :: s :: rest =>
      if s == "--" then n else scanWorkers (s.toNat?.getD n) rest
  | "-g" :: _ :: rest => scanWorkers n rest
  | arg :: rest => scanWorkers ((attachedWorkers arg).getD n) rest

/-- Use the worker setting from argv, or the probe defaults (7 fixed-string, 8 regex).
    This does not inspect the host's CPUs. A bare -w is a word flag, not a count. -/
def numWorkers (args : List String) (o : Options) : Nat :=
  let fallback := if regexQuery o then 8 else 7
  let n := if o.workers != 0 then o.workers else scanWorkers fallback args
  if n == 0 then fallback else n

private def ignoreRead (path : String) (contents : Option String) : String :=
  match contents with
  | none => line s!"Skipping ignore file {path}: not readable"
  | some body => line s!"Loading ignore file {path}." ++ String.join ((body.splitOn "\n").filterMap fun raw =>
    let s := raw.trimAscii.toString
    if s.isEmpty || s.startsWith "#" then none else some (line s!"added ignore pattern {s} to root ignores"))

private def ignoreHeader (o : Options) (home configIgnore : String)
    (files : List (String × Option String)) : String := Id.run do
  let home := if o.unrestricted || o.allTypes || o.allText then "" else home
  let homeMsg := if home.isEmpty then "" else line s!"Found user's home dir: {home}"
  let gitMsg := if configIgnore.isEmpty || o.skipVcs then ""
                else line s!"global core.excludesfile: {configIgnore}"
  -- Preserve read order. Insert the global setting just before its read, or
  -- merely announce the setting if there was no such read.
  let (out, pending) := files.foldl (init := (homeMsg, gitMsg)) fun (acc, ann) (p, contents) =>
    if !configIgnore.isEmpty && p == configIgnore then
      if o.skipVcs then (acc, ann) else (acc ++ ann ++ ignoreRead p contents, "")
    else (acc ++ ignoreRead p contents, ann)
  return out ++ pending

/-- Format startup only. Supply resolved paths and the ignore reads actually
    attempted; an empty home/config path means there is no corresponding setting.
    Like the other formatters, the caller gates this on debug mode. -/
def header (o : Options) (home configIgnore : String) (workers : Nat)
    (files : List (String × Option String)) : String :=
  ignoreHeader o home configIgnore files ++
  line s!"Query is {queryText o}" ++ line "PCRE Version: 8.39 2016-06-14" ++
  line s!"Using {workers} workers"

private def dirPrefix (path : String) : String :=
  if path.isEmpty || path.endsWith "/" then path else path ++ "/"

private def ignoreNames (o : Options) : List String :=
  if o.unrestricted then [] else if o.skipVcs then [".ignore"]
  else [".ignore", ".gitignore", ".git/info/exclude", ".hgignore"]

/-- Start a root search. 'path' is its raw search spelling and 'base' its
    resolved base path, not the process cwd. Key the availability snapshot by
    raw ignore paths (e.g. "./.ignore"); an unlisted file is unavailable. -/
def searchPath (o : Options) (path base : String)
    (available : List (String × Option String)) : String :=
  let beginMsg := line s!"searching path {path} for {queryText o}"
  let parentDir := dirPrefix path
  let out := (ignoreNames o).foldl (init := beginMsg) fun acc name =>
    let file := parentDir ++ name
    let contents := (available.find? (fun f => f.1 == file)).bind (·.2)
    acc ++ ignoreRead file contents
  let baseDir := dirPrefix base
  let pathStart := if !baseDir.isEmpty && path.startsWith baseDir then
                     (path.drop baseDir.length).toString
                   else path
  out ++ line s!"search_dir: path is '{path}', base_path is '{baseDir}', path_start is '{pathStart}'"

/-- Describe this chunk before rendering it. 'spans' are pre-inversion byte
    spans; 'hits' is the selected count *after* inversion. For streams pass
    path = "" and one line's spans per call. -/
def «matches» (o : Options) (path : String) (spans : List Span) (hits : Nat) : String :=
  let kind := if regexQuery o then "Regex match" else "Match"
  let found := if o.query == "." && !o.literal && !o.word then "" else spans.foldl (init := "") fun acc sp =>
    acc ++ line s!"{kind} found. File {path}, offset {sp.start} bytes."
  let out := if o.invert then
    let intro := found ++ line s!"Inverting {spans.length} matches."
    let (_, log) := spans.foldl (init := (0, intro)) fun (i, acc) sp =>
      (i+1, acc ++ line s!"Inverted match {i} start {sp.start} end {sp.stop}.")
    log
  else found
  if hits == 0 then out ++ line s!"No match in {path}" else out

-- One event per call: no assumed affinity, thread scheduling, queue order,
-- file selection, or stdout rendering in these functions.
def threadCpu (worker cpu : Nat) : String := line s!"Thread {worker} set to CPU {cpu}"
def workerStart (worker : Nat) : String := line s!"Worker {worker} started"
def workerEnd (worker : Nat) : String := line s!"Worker {worker} finished."
def notIgnored (name : String) : String := line s!"{name} not ignored"
def queued (path : String) : String := line s!"{path} added to work queue"
def nameMatched (path : String) : String := line s!"match_files: file_search_regex matched for {path}."

end Ag.Trace


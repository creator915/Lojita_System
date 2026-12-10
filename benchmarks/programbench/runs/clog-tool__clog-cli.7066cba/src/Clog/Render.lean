import Clog.Types
import Clog.Subject
import Clog.TextClass
namespace Clog.Render

open Clog.Types Clog.Subject

private abbrev ScopeGroup := String × List Change

-- Stable sort by component: the input is already in git log order. Both
-- output formats consume this same group sequence.
private def scopeGroups (xs : List Change) : List ScopeGroup :=
  let sorted := xs.mergeSort (fun a b => decide (a.scope.getD "" ≤ b.scope.getD ""))
  let revGroups := sorted.foldl (init := ([] : List ScopeGroup)) fun acc x =>
    let k := x.scope.getD ""
    match acc with
    | (prev, ys) :: rest =>
      if k == prev then (prev, x :: ys) :: rest else (k, [x]) :: acc
    | [] => [(k, [x])]
  revGroups.reverse.map fun (k, ys) => (k, ys.reverse)

private structure Section where
  title : String
  groups : List ScopeGroup

-- Partition only the as-yet unassigned changes. The first matching section
-- consumes a tag, and an empty/unconfigured section emits nothing.
private def sectionsFor : List (String × List String) → List Change → List Section
  | [], _ => []
  | (title, aliases) :: rest, available =>
    let (here, remaining) := available.partition (fun c => aliases.contains c.tag)
    if here.isEmpty then sectionsFor rest remaining
    else { title, groups := scopeGroups here } :: sectionsFor rest remaining

private def shortHash (hash : String) : String := (hash.take 8).toString

private def commitPath (style : String) : String :=
  match style with
  | "stash" => "/commits/"
  | "cgit" => "/commit/?id="
  | _ => "/commit/"

private def commitTarget (opts : Opts) (hash : String) : String :=
  match opts.repository with
  | some repo => repo ++ commitPath (opts.linkStyle.getD "github").toLower ++ hash
  | none => shortHash hash

private def issueTarget (opts : Opts) (n : String) : String :=
  let style := (opts.linkStyle.getD "github").toLower
  match opts.repository with
  | some repo => if style == "stash" || style == "cgit" then n else repo ++ "/issues/" ++ n
  | none => n

private def mdLink (label target : String) : String := "[" ++ label ++ "](" ++ target ++ ")"

private def mdIssues (opts : Opts) (keyword : String) (ids : List String) : String :=
  let link := fun (n : String) => mdLink ("#" ++ n) (issueTarget opts n)
  match ids with
  | [] => ""
  | [n] => if (issueTarget opts n).isEmpty then "" else ", " ++ keyword ++ " " ++ link n
  | ns => ", " ++ keyword ++ " " ++ String.intercalate ", " (ns.map link)

private def mdChange (opts : Opts) (c : Change) : String :=
  c.subject ++ " (" ++ mdLink (shortHash c.hash) (commitTarget opts c.hash) ++
    mdIssues opts "closes" c.closes ++ mdIssues opts "breaks" c.breaks ++ ")"

private def mdGroup (opts : Opts) : ScopeGroup → List String
  | ("", xs) => xs.map fun x => "*  " ++ mdChange opts x
  | (scope, [x]) => ["* **" ++ scope ++ ":** " ++ mdChange opts x]
  | (scope, xs) => ("* **" ++ scope ++ ":**") :: xs.map fun x => "  * " ++ mdChange opts x

private def mdSection (opts : Opts) (s : Section) : String :=
  "\n#### " ++ s.title ++ "\n\n" ++ String.intercalate "\n" (s.groups.flatMap (mdGroup opts)) ++ "\n"

private def markdown (opts : Opts) (version date : String) (sections : List Section) : String :=
  let level := if opts.patch then "###" else "##"
  let header := "<a name=\"" ++ version ++ "\"></a>\n" ++ level ++ " " ++ version ++ " " ++
    opts.subtitle.getD "" ++ " (" ++ date ++ ")\n\n"
  header ++ String.join (sections.map (mdSection opts))

private def escapeChar (acc : String) (c : Char) : String :=
  match c with
  | '"' => acc ++ "\\\""
  | '\\' => acc ++ "\\\\"
  | '\n' => acc ++ "\\n"
  | '\r' => acc ++ "\\r"
  | '\t' => acc ++ "\\t"
  | _ =>
    let n := c.toNat
    if n == 0 then acc ++ "\\0"
    else if TextClass.escapeInDebug c then
      acc ++ "\\u{" ++ (String.ofList (Nat.toDigits 16 n)).toLower ++ "}"
    else acc.push c

private def quoted (s : String) : String := (s.toList.foldl escapeChar "\"").push '"'

private def array (values : List String) : String := "[" ++ String.intercalate "," values ++ "]"

private def object (fields : List (String × String)) : String :=
  "{" ++ String.intercalate "," (fields.map fun (k, v) => quoted k ++ ":" ++ v) ++ "}"

private def jsonIssues (opts : Opts) (ids : List String) : String :=
  if ids.isEmpty then "null" else array <| ids.map fun n =>
    object [("issue", n), ("issue_link", quoted (issueTarget opts n))]

private def jsonChange (opts : Opts) (c : Change) : String :=
  let closes := jsonIssues opts c.closes
  -- In the observed format the presence of a breaking footer enables the
  -- breaks field, but the references serialized in it are the closing ones.
  object [("component", (c.scope.map quoted).getD "null"), ("subject", quoted c.subject),
          ("commit_link", quoted (commitTarget opts c.hash)), ("closes", closes),
          ("breaks", if c.breaks.isEmpty then "null" else if c.closes.isEmpty then "[]" else closes)]

private def jsonSection (opts : Opts) (s : Section) : String :=
  object [("title", quoted s.title),
          ("commits", array (s.groups.flatMap fun (_, xs) => xs.map (jsonChange opts)))]

private def json (opts : Opts) (version date : String) (sections : List Section) : String :=
  -- The format uses a debug Option for version and *unquoted* subtitle text.
  let versionRepr := if opts.setversion.isSome || !version.isEmpty then
    "Some(" ++ quoted version ++ ")" else "None"
  let header := object [("version", versionRepr), ("patch_version", toString opts.patch),
                        ("subtitle", opts.subtitle.getD "null"), ("date", quoted date)]
  object [("header", header), ("sections", if sections.isEmpty then "null" else array (sections.map (jsonSection opts)))]

/-- Render the new release only. Commits are in git log order (newest first).
    The caller supplies the effective version and sets patch only for an
    automatic patch bump, not for an explicit version override. -/
def render (opts : Opts) (version date : String) (commits : List Commit) : String :=
  let sections := match opts.sections with
    | [] => []
    | rules => sectionsFor rules (commits.filterMap Subject.parse)
  if (opts.format.getD "markdown").toLower == "json" then json opts version date sections
  else markdown opts version date sections

theorem no_sections (opts : Opts) (version date : String) (commits : List Commit)
    (h : opts.sections = []) : render opts version date commits = render opts version date [] := by
  simp only [render, h]

end Clog.Render

import Argc.Types
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.FsLib
namespace Argc.Compgen
open Argc.Types LojitaCtx.Posix

/-- A candidate's label is separate from the spelling to insert before it.
Path labels, for example, are basenames, and an assignment may replace only
the portion of the current word following '='. -/
structure Candidate where
  value : String := ""
  desc : String := ""
  color : String := "default"
  space : Bool := true
  dirPart : String := ""
  deriving Repr, Inhabited

/-- Decisions made without any filesystem I/O. `valueType` is the metavar
reported by the generic protocol, not a candidate filtered by `needle`.
fnName records a dynamic value source for callers; static completion never
executes the script. -/
structure Plan where
  pre : String := ""
  needle : String := ""
  quoted : Bool := false
  valueType : String := ""
  fnName : String := ""
  delimNoSpace : Bool := false
  candidates : List Candidate := []
  deriving Repr, Inhabited

def shellNames : List String :=
  ["bash", "elvish", "fish", "nushell", "powershell", "xonsh", "zsh", "tcsh"]

private def selfParam (name desc : String) (ns : List String) (rest : Bool := false) : Param :=
  { kind := if ns.isEmpty then .flag else .option, id := "argc-" ++ name,
    longName := "--argc-" ++ name, desc := desc, notations := ns, terminated := rest }

def selfScript : Script := {
  name := "argc", root := { params := [
    selfParam "eval" "Use `eval \"$(argc --argc-eval \"$0\" \"$@\")\"`" ["FILE","ARGS~"] true,
    selfParam "create" "Create a boilerplate argcfile" ["RECIPES~"] true,
    selfParam "run" "Run an argc-based script" ["FILE","ARGS~"] true,
    selfParam "build" "Generate bashscript without argc dependency" ["FILE","OUTPATH?"],
    selfParam "mangen" "Generate man pages" ["FILE","OUTDIR"],
    selfParam "completions" "Generate shell completion scripts" ["SHELL","CMDS"],
    selfParam "compgen" "Generate completion candidates" ["SHELL"],
    selfParam "export" "Export command line definitions as json" ["FILE"],
    selfParam "parallel" "Run functions in parallel" ["FILE","ARGS~"] true,
    selfParam "script-path" "Print current argcfile path" [],
    selfParam "shell-path" "Print current shell path" [],
    selfParam "help" "Print help information" [], selfParam "version" "Print version information" []
  ] } }

private def flagFor (o : List Param) (name short doc : String) : List Param :=
  if o.any (fun p => p.id == name) then [] else
  let d := if o.any (fun p => !p.longName.startsWith "--") then "-" else "--"
  let s := if o.any (fun p => p.longName == short || p.shortName == short) then "" else short
  [{kind := .flag, id := name, longName := d ++ name, shortName := s,
    desc := if o.any (fun p => !p.desc.isEmpty) then doc else ""}]

private def autoOpts (c : Cmd) : List Param :=
  let localOpts := c.opts.filter (!·.inherited)
  flagFor localOpts "help" "-h" "Print help" ++
  (if c.path.isEmpty || (c.getMeta "version").isSome then
    flagFor localOpts "version" "-V" "Print version" else [])

private def names (p : Param) : List String :=
  [p.longName, p.shortName].filter (!·.isEmpty) |>.eraseDups

private def optVal (p : Param) (name : String) : Candidate :=
  {value := name ++ (if p.assigned && name.length > 2 then "=" else ""),
   desc := p.desc, color := if p.kind == .option then "cyan,bold" else "cyan",
   space := !(p.assigned || p.prefixed)}

private def cmdVals (cs : List Cmd) : List Candidate :=
  if cs.isEmpty then [] else
  (cs.flatMap (fun c =>
    (c.name :: (c.aliases.filter (fun a => a.length > 1))).map (fun a =>
      {value := a, desc := c.desc, color := "magenta"}))) ++
  (if cs.any (fun c => c.name == "help" || c.aliases.contains "help") then [] else
    [{value := "help", desc := if cs.any (!·.desc.isEmpty) then "Show help for a command" else "",
      color := "magenta"}])

private def byName (c : Cmd) (name : String) : Option Param :=
  c.opts.find? fun p => (names p).contains name

private def prefOpt (c : Cmd) (w : String) : Option (Param × String) :=
  c.opts.findSome? fun p =>
    if !p.prefixed then none else
    ((names p).find? (fun n => w.startsWith n)).map fun n => (p,n)

private def isSwitch (c : Cmd) (w : String) : Bool :=
  w.startsWith "-" || (w.startsWith "+" && c.opts.any (fun p => (names p).any (·.startsWith "+")))

private def hasMeta (s : Script) (c : Cmd) (key : String) : Bool :=
  (c.getMeta key).isSome || (s.root.getMeta key).isSome

private def combined (s : Script) (c : Cmd) (w : String) : Option (List Param) := do
  if !hasMeta s c "combine-shorts" || !w.startsWith "-" || w.startsWith "--" || w.length < 2 then none else
    (w.toList.drop 1).mapM (fun ch => byName c ("-" ++ String.singleton ch))

private def splitAssign (w : String) : String × Option String :=
  match w.splitOn "=" with
  | head :: second :: rest => (head, some (String.intercalate "=" (second :: rest)))
  | _ => (w, none)

private def symbolOf (s : Script) (c : Cmd) (w : String) : Option String :=
  (c.metadata ++ s.root.metadata).findSome? fun (k,v) =>
    if k == "symbol" && !w.isEmpty && !v.isEmpty && v.toList.head? == w.toList.head? then
      some ((v.drop 1).toString)
    else none

private structure Cursor where
  cmd : Cmd
  seen : List String := []
  pending : Option (Param × Nat) := none
  count : Nat := 0
  firstHelp : Bool := false
  onlyPos : Bool := false
  deriving Inhabited

private def delegated (s : Script) (c : Cmd) : Bool :=
  c.opts.isEmpty && (s.children c).isEmpty && c.args.length == 1 && c.args.any (·.terminated)

private def reachesTerm (st : Cursor) : Bool :=
  st.cmd.args.getLast?.any (·.terminated) && st.count + 2 >= st.cmd.args.length

private def positional (st : Cursor) (w : String) : Cursor :=
  let isTerm := reachesTerm st
  {st with
    count := st.count + 1
    firstHelp := st.firstHelp || (st.count == 0 && w == "help"), onlyPos := st.onlyPos || isTerm}

private def consume (st : Cursor) (p : Param) (assigned : Bool) : Cursor :=
  {st with seen := p.id :: st.seen, pending :=
    if p.kind == .option && !p.assigned && !assigned then some (p,0) else none}

private def childAt (s : Script) (c : Cmd) (w : String) : Option Cmd :=
  (s.children c).find? fun k => k.name == w || k.aliases.contains w

private def defaultChild (s : Script) (c : Cmd) : Option Cmd :=
  (s.children c).find? fun k => (k.getMeta "default-subcommand").isSome

private def handleWord (s : Script) (st : Cursor) (w : String) : Cursor := Id.run do
  let c := st.cmd
  if st.onlyPos || delegated s c || w == "-" then return positional st w
  if w == "--" then return {st with onlyPos := true}
  if isSwitch c w then
    let (name,val?) := splitAssign w
    if let some p := byName c name then return consume st p val?.isSome
    if let some (p,_) := prefOpt c w then return consume st p val?.isSome
    if st.count == 0 then
      if let some child := childAt s c w then return {cmd := child}
    if let some (p :: ps) := combined s c name then
      let used := (p :: ps).map (·.id)
      return consume {st with seen := used ++ st.seen} (ps.getLast?.getD p) val?.isSome
    if w == "+" && (symbolOf s c w).isNone then return positional st w
    if c.opts.isEmpty && (s.children c).isEmpty &&
       !(autoOpts c).any (fun p => (names p).contains name) then
      return positional st w
    return st
  if (!c.opts.isEmpty || !(s.children c).isEmpty) && (symbolOf s c w).isSome then return st
  if st.count == 0 then
    if let some child := childAt s c w then return {cmd := child}
  return positional st w

private def advance (s : Script) (st : Cursor) (w : String) : Cursor := Id.run do
  if let some (p, i) := st.pending then
    if p.terminated || w == "-" || w == "+" || !isSwitch st.cmd w then
      let next := if i + 1 < p.numArgs.2 then some (p,i+1) else none
      return {st with pending := next}
  let st := {st with pending := none}
  if !st.onlyPos && st.count == 0 && w != "--" && (childAt s st.cmd w).isNone then
    if let some d := defaultChild s st.cmd then
      let n := (splitAssign w).1
      if !isSwitch st.cmd w || ((byName st.cmd n).isNone && (prefOpt st.cmd w).isNone &&
          (combined s st.cmd w).isNone && !(autoOpts st.cmd).any (fun p => (names p).contains n)) then
        return handleWord s {cmd := d} w
  return handleWord s st w

private def replaceVal (cs : List Candidate) (v : Candidate) : List Candidate :=
  if cs.any (·.value == v.value) then
    cs.map fun c => if c.value == v.value then v else c
  else cs ++ [v]

private def cleanQuote (q : Plan) (stripEnd : Bool := false) : Plan := Id.run do
  let h := (q.needle.take 1).toString
  if h == "\"" || h == "'" then
    let tail := (q.needle.drop 1).toString
    return {q with
      pre := q.pre ++ h, needle := if stripEnd then (tail.dropSuffix h).toString else tail
      quoted := true}
  return q

private def implicitNotation (p : Param) : String := Id.run do
  let mut beforeLower := false
  let mut acc : List Char := []
  for c in p.id.toList do
    if beforeLower && c.isUpper then acc := '-' :: acc
    acc := (if c == '_' then '-' else c.toUpper) :: acc
    beforeLower := c.isLower
  let notationName := String.ofList acc.reverse
  return notationName ++ (if p.kind == .option && p.terminated then "~" else "")

private def valuePlan (q : Plan) (p : Param) (i : Nat := 0) : Plan := Id.run do
  let parts := if p.delim.isEmpty then [q.needle] else q.needle.splitOn p.delim
  let prev := parts.dropLast
  let pre := q.pre ++ String.join (prev.map (· ++ p.delim))
  let needle := parts.getLast?.getD ""
  let q := {q with pre, needle, delimNoSpace := !p.delim.isEmpty}
  if !p.choices.isEmpty then
    let cs : List Candidate := (p.choices.filter fun v => !prev.contains v && v.startsWith needle).map fun v =>
      {value := v, space := p.delim.isEmpty}
    return {q with candidates := cs.foldl replaceVal q.candidates}
  if !p.choiceFn.isEmpty then return {q with fnName := p.choiceFn}
  let label := p.notations[i]?.orElse (fun _ => p.notations.getLast?) |>.getD (implicitNotation p)
  return {q with valueType := label}

private def posAt (c : Cmd) (i : Nat) : Option Param :=
  (c.args[i]?).orElse fun _ =>
    if c.args.any (fun p => p.multi || p.terminated) then c.args.getLast? else none

private def switches (c : Cmd) (seen : List String) (w : String) : List Candidate :=
  let f := fun (p : Param) => (names p).filterMap fun n =>
    if n.startsWith w && (p.multi || !seen.contains p.id || n == w) then some (optVal p n) else none
  ((c.opts ++ autoOpts c).flatMap f).foldl replaceVal []

private def shortVals (c : Cmd) (seen : List String) (ps : List Param) (w : String) :
    List Candidate :=
  let used := seen ++ ps.map (·.id)
  c.opts.flatMap fun p => (names p).filterMap fun n =>
    if n.length == 2 && n.startsWith "-" && (p.multi || !used.contains p.id) &&
       !(w.length == 2 && w == n) then
      let v := optVal p n
      some {v with value := w ++ (v.value.drop 1).toString}
    else none

private def posPlan (s : Script) (st : Cursor) (q : Plan) : Plan := Id.run do
  let c := st.cmd
  let children := s.children c
  let help := st.firstHelp && st.count == 1
  let cs := if st.count == 0 || help then (cmdVals children).filter (fun v => !v.value.startsWith "-") else []
  let q := {q with candidates := cs.filter (fun v => v.value.startsWith q.needle)}
  if help && !delegated s c then return q
  if let some p := posAt c st.count then return valuePlan q p
  if st.count == 0 then
    if let some d := defaultChild s c then
      if let some p := posAt d 0 then return valuePlan q p
  if c.args.isEmpty && cs.isEmpty then return {q with valueType := "path"}
  return q

private def optionsPlan (s : Script) (st : Cursor) (q : Plan) : Plan := Id.run do
  let w := q.needle
  let (n, v?) := splitAssign w
  let c := st.cmd
  if let some (p,start) := prefOpt c w then
    return valuePlan {q with pre := q.pre ++ start, needle := (w.drop start.length).toString} p
  if let some v := v? then
    if let some p := byName c n then
      if p.kind == .option then
        return valuePlan (cleanQuote {q with pre := q.pre ++ n ++ "=", needle := v} true) p
  if let some ps := combined s c w then
    if ps.getLast?.any (fun p => p.kind == .flag) then
      let cs := shortVals c st.seen ps w
      if cs.isEmpty then return posPlan s st q
      let add := if cs.length == 1 then [{value := w, color := "cyan"}] else []
      return {q with candidates := add ++ cs}
  let dashed := (cmdVals (s.children c)).filter (fun v => v.value.startsWith "-" && v.value.startsWith w)
  return {q with candidates := dashed.foldl replaceVal (switches c st.seen w)}

private def current (s : Script) (st : Cursor) (q : Plan) (firstWord : Bool) : Plan := Id.run do
  let c := st.cmd
  let w := q.needle
  let isSw := isSwitch c w && !st.onlyPos
  if let some (p,i) := st.pending then
    if p.terminated || !isSw then return valuePlan q p i
  if isSw && !delegated s c then
    let n := (splitAssign w).1
    let exactOpt := (byName c n).isSome || (prefOpt c w).isSome || (combined s c w).isSome ||
      (childAt s c w).isSome ||
      (autoOpts c).any (fun p => (names p).contains n)
    let readAsPos := w == "-" || w == "+" ||
      (c.opts.isEmpty && (s.children c).isEmpty && !exactOpt && w != "--")
    if !(readAsPos && reachesTerm st) then
      if st.count == 0 && !exactOpt && w != "-" && (w != "--" || firstWord) then
        if let some d := defaultChild s c then return optionsPlan s {cmd := d} q
      return optionsPlan s st q
  if !st.onlyPos && (!c.opts.isEmpty || !(s.children c).isEmpty) then
    if let some sym := symbolOf s c w then
      let q := {q with pre := q.pre ++ (w.take 1).toString, needle := (w.drop 1).toString}
      if let [_,cb] := sym.splitOn "[`" then return {q with fnName := (cb.dropSuffix "`]").toString}
      if sym.contains "[" then return q
      return {q with valueType := sym}
  return posPlan s st q

/-- Match all the completed words, then generate candidates for the current
word. A final empty word means "after a space"; a lone command is not that. -/
def plan (s : Script) (words : List String) : Plan := Id.run do
  let cmdWord :: first :: rest := words | return {}
  let a := first :: rest
  let w := a.getLast?.getD ""
  let q := cleanQuote {needle := w}
  let auto := s.file.isEmpty && s.root.params.isEmpty && s.cmds.isEmpty && s.name.isEmpty
  if cmdWord == "argc" && (auto || first.startsWith "--argc") then
    if (first == "--argc-completions" || first == "--argc-compgen") && rest.length == 1 then
      return {q with candidates := (shellNames.filter (·.startsWith q.needle)).map (fun v => {value := v})}
    if first == "--argc-compgen" && rest.length > 1 then return {q with valueType := "path"}
    return current selfScript (a.dropLast.foldl (advance selfScript) {cmd := selfScript.root}) q rest.isEmpty
  if auto then return {q with valueType := "path"}
  return current s (a.dropLast.foldl (advance s) {cmd := s.root}) q rest.isEmpty

private def envTrue (env : Env) (key : String) (d : Bool) : Bool :=
  ((getKV env key).map fun v => v == "true" || v == "1").getD d

private def shortDesc (s : String) : String :=
  let d := (((s.splitOn "\n").head?.getD "").replace "\t" " ").trimAscii.toString
  if d.length <= 80 then d else (d.take 83).toString ++ "..."

private def ansi : String → String
  | "cyan" => "36" | "cyan,bold" => "1;36" | "magenta" => "35"
  | "blue,bold" => "1;34" | "green,bold" => "1;32" | "red,bold" => "1;31"
  | _ => "39"

private def commonChars : List Char → List Char → List Char
  | a :: as, b :: bs => if a == b then a :: commonChars as bs else []
  | _, _ => []

private def commonStart : List String → String
  | [] => ""
  | v :: vs => String.ofList (vs.foldl (fun acc s => commonChars acc s.toList) v.toList)

private def slashEsc (s special initial slash : String) : String :=
  String.join <| s.toList.zipIdx.map fun (c,i) =>
    (if special.contains c || (i == 0 && initial.contains c) then slash else "") ++ String.singleton c

private def shellEscape (shell s : String) (quoted : Bool) : String := Id.run do
  if quoted then return s
  if shell == "zsh" then return slashEsc s " !\"$&'()*;<>?[\\`|" "#=" "\\\\"
  if shell == "bash" then return slashEsc s " !\"$&'();<>\\`|" "#" "\\"
  if shell == "tcsh" then return slashEsc s " !\"$&'()*;<>?\\`{|" "" "\\"
  let (chars, first) : String × String := match shell with
    | "powershell" => (" \"$&'(),;`{|}", "#@")
    | "nushell" => (" \"'();[`{|}", "#$")
    | "xonsh" => (" !\"#&'()*;<>[]`{|}", ":=^")
    | _ => ("", "")
  if s.toList.any (fun c => chars.contains c) || s.toList.head?.any (fun c => first.contains c) then return "'" ++ s ++ "'"
  return s

private def fullValue (q : Plan) (c : Candidate) : String := q.pre ++ c.dirPart ++ c.value

private def spaceFor (q : Plan) (c : Candidate) : Bool := c.space && !q.quoted

private def descTab (d : String) := if d.isEmpty then "" else "\t" ++ d
private def descParen (d : String) := if d.isEmpty then "" else " (" ++ d ++ ")"

private def renderOne (shell : String) (q : Plan) (v : Candidate) (n : Nat) (noColor : Bool) : String :=
  let color := if noColor then "default" else v.color
  let space := spaceFor q v
  let ws := if space then " " else ""
  let flag := if space then "1" else "0"
  let full := fullValue q v
  let ins := shellEscape shell full q.quoted
  match shell with
  | "generic" =>
    v.value ++ (if space then "" else String.singleton (Char.ofNat 0)) ++ "\t/color:" ++ v.color ++ descTab v.desc
  | "fish" => ins ++ descTab v.desc
  | "nushell" => ins ++ ws ++ descTab v.desc
  | "tcsh" => (ins ++ (if n == 1 then "" else descParen v.desc)).replace " " "⠀"
  | "powershell" =>
    let cut := if q.quoted then 0 else
      (q.pre ++ q.needle).toList.zipIdx.foldl (fun k (c,i) => if c == ',' then i+1 else k) 0
    let insert := if cut == 0 then ins else shellEscape shell ((full.drop cut).toString) false
    let label := (v.value.drop (cut - (q.pre.length + v.dirPart.length))).toString
    String.intercalate "\t" [insert,flag,label,v.desc,ansi color]
  | "elvish" => String.intercalate "\t" [ins,flag,v.value,v.desc,color.replace "," " "]
  | "xonsh" => String.intercalate "\t" [ins,flag,v.value,v.desc]
  | "zsh" =>
    let t := if q.pre.startsWith "\"" || q.pre.startsWith "'" then (ins.drop 1).toString else ins
    let d := v.value.replace ":" "\\:" ++ (if v.desc.isEmpty then "" else ":" ++ v.desc)
    String.intercalate "\t" [(t.replace ":" "\\:") ++ ws, d, v.value, ansi color]
  | _ => ""

private def bashCut (q : Plan) (env : Env) : Nat :=
  if q.quoted then 0 else
  let breaks := (getKV env "COMP_WORDBREAKS").getD "=:@"
  ((q.pre ++ q.needle).toList.zipIdx.foldl (fun k (c,i) =>
    if breaks.contains c && (c == '=' || c == ':') then i + 1
    else if breaks.contains c && c == '@' then i else k) 0)

private def bashLines (q : Plan) (cs : List Candidate) (env : Env) : List String := Id.run do
  let cut := bashCut q env
  let full := fun c => ((fullValue q c).drop cut).toString
  let esc := fun val => shellEscape "bash" val q.quoted
  let ws := fun c => if spaceFor q c then " " else ""
  match cs with
  | [] => return []
  | [c] => return [esc (full c) ++ ws c]
  | _ =>
    let typed := ((q.pre ++ q.needle).drop cut).toString
    let cm := commonStart (cs.map full)
    if !cm.isEmpty && cm.length > typed.length then return [esc cm]
    let label := fun (c : Candidate) => (c.value.drop (cut - (q.pre.length + c.dirPart.length))).toString
    let base := commonStart (cs.map label)
    let lines := cs.map (fun c => esc (label c) ++
      (if c.desc.isEmpty then ws c else descParen c.desc))
    if !base.isEmpty && base != typed then
      return lines.modify 0 (" " ++ ·)
    return lines

/-- Render candidates after optional path discovery. The generic shell never
expands paths: it emits a value directive for its caller instead. -/
def render (q : Plan) (shell : String) (env : Env) (files : List Candidate := []) : String := Id.run do
  if shell != "generic" && !shellNames.contains shell then return ""
  let descriptions := envTrue env "ARGC_COMPGEN_DESCRIPTION" true
  let cs := (q.candidates ++ (if shell == "generic" then [] else files)).map fun c =>
    {c with desc := if descriptions then shortDesc c.desc else ""}
  let noColor := envTrue env "NO_COLOR" false
  let lines := if shell == "bash" then bashLines q cs env else
    (if shell == "generic" && !q.valueType.isEmpty then ["__argc_value=" ++ q.valueType ++ "\t/color:default"] else []) ++
    (cs.map fun c => renderOne shell q c cs.length noColor)
  return String.join (lines.map (· ++ "\n"))

/-- A single directory query: look in dir but preserve spelling for insertion.
No lookup is necessary for a bare tilde (homeOnly). -/
structure PathRequest where
  dir : String
  spelling : String := ""
  stem : String := ""
  dirsOnly : Bool := false
  suffixes : List String := []
  homeOnly : Bool := false
  deriving Repr, Inhabited

def pathRequest? (q : Plan) (env : Env) : Option PathRequest := Id.run do
  let ty := q.valueType.toLower
  let files := ["file","path","arg","any"].any fun s => ty.contains s
  let dirs := !files && (ty.contains "dir" || ty.contains "folder")
  if !files && !dirs then return none
  let suffs := if ty.startsWith "file:" || ty.startsWith "path:" then
    ((ty.drop 5).toString.splitOn ",").filter (!·.isEmpty) else []
  let v := q.needle
  if v == "~" then return some {dir := "", dirsOnly := dirs, homeOnly := true}
  let uri := v.startsWith "file://"
  let p := if uri then (v.drop 7).toString else v
  let p := if uri && p.isEmpty then "/" else p
  let stem := (p.splitOn "/").getLast?.getD ""
  let sp := (p.dropEnd stem.length).toString
  let dir := if !uri && sp.startsWith "~/" then
    ((getKV env "HOME").getD ".") ++ "/" ++ (sp.drop 2).toString
    else if sp.isEmpty then "." else sp
  return some {dir, spelling := (if uri then "file://" else "") ++ sp, stem, dirsOnly := dirs, suffixes := suffs}

structure PathEntry where
  name : String
  directory : Bool := false
  link : Bool := false
  executable : Bool := false
  deriving Repr, Inhabited

private inductive NatPart where
  | digits (text : String)
  | other (c : Char)
  deriving Inhabited

private def natKey (s : String) : List NatPart := Id.run do
  let mut key : List NatPart := []
  let mut digits : List Char := []
  for c in s.toList do
    if c.isDigit then
      digits := c :: digits
    else
      if !digits.isEmpty then
        key := .digits (String.ofList digits.reverse) :: key
        digits := []
      if !c.isWhitespace then key := .other c.toLower :: key
  if !digits.isEmpty then key := .digits (String.ofList digits.reverse) :: key
  return key.reverse

private def partOrd : NatPart → NatPart → Ordering
  | .digits a, .digits b =>
    if a.startsWith "0" || b.startsWith "0" || a.length == b.length then compare a b
    else compare a.length b.length
  | .other a, .other b => compare a b
  | .digits a, .other b => compare (a.toList.head?.getD '0') b
  | .other a, .digits b => compare a (b.toList.head?.getD '0')

private def keyLE : List NatPart → List NatPart → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => match partOrd a b with
    | .lt => true | .gt => false | .eq => keyLE as bs

private def usableName (req : PathRequest) (name : String) : Bool :=
  !name.isEmpty && name != "." && name != ".." && name.startsWith req.stem &&
  (!name.startsWith "." || req.stem.startsWith ".")

private def usableExt (req : PathRequest) (name : String) : Bool :=
  !req.dirsOnly && (req.suffixes.isEmpty || req.suffixes.any (fun ext => name.toLower.endsWith ext))

/-- Pure transformation of directory entries into naturally sorted, typed
completion candidates. Does not reorder or deduplicate static suggestions. -/
def pathCandidates (q : Plan) (req : PathRequest) (entries : List PathEntry) : List Candidate :=
  if req.homeOnly then [{value := "~/", color := "blue,bold", space := false}] else
  let vals : List (List NatPart × Candidate) := entries.filterMap fun e =>
    if !usableName req e.name || (!e.directory && !usableExt req e.name) then none else
    let name := if e.directory then e.name ++ "/" else e.name
    some (natKey name, {
      value := name, dirPart := req.spelling, space := !e.directory && !q.delimNoSpace
      color := if e.directory then "blue,bold" else if e.link then "cyan,bold"
               else if e.executable then "green,bold" else "default"})
  (vals.mergeSort (fun a b => keyLE a.1 b.1)).map Prod.snd

/-- Render using a caller-supplied snapshot of the requested directory. -/
def genWithEntries (s : Script) (shellName : String) (words : List String) (env : Env)
    (entries : List PathEntry) : String :=
  let q := plan s words
  let files := if !shellNames.contains shellName then [] else
    (pathRequest? q env).map (fun req => pathCandidates q req entries) |>.getD []
  render q shellName env files

/-- Pure compgen entry. genIO supplies the filesystem for shells that need it. -/
def gen (s : Script) (shellName : String) (words : List String) (env : Env) : String :=
  genWithEntries s shellName words env []

private def ioCap : .fdIoCap ∈ CoreCaps := .head _
private def fsCap : .fsPathCap ∈ CoreCaps := .tail _ (.head _)

private def loadEntry (req : PathRequest) (wantMode : Bool) (e : DirEntry) :
    FreeSys CoreCaps (Option PathEntry) := do
  let some name := String.fromUTF8? (e.name.toByteArray) | return none
  if !usableName req name then return none
  let link := e.kind == .symlink
  let dir := e.kind == .directory
  if !dir && !link && !usableExt req name then return none
  if link || (wantMode && !dir) then
    let path := req.dir ++ (if req.dir.endsWith "/" then "" else "/") ++ name
    let r ← FreeSys.call (PolyOp.getAttr (.stat (.atPath none path.toUTF8.data.toList true))).toSys fsCap
    if let .ok st := r then
      return some {name, directory := st.kind == .directory, link, executable := (st.mode &&& 0o111) != 0}
  return some {name, directory := dir, link}

/-- Filesystem-backed entry for the CLI. Only actual path-type queries by real
shells list a directory; the generic protocol and all pure static queries do
no syscalls. Descriptor acquisition, batched reads and closure use FsLib. -/
def renderIO (q : Plan) (shellName : String) (env : Env) :
    PosixMachine CoreCaps (Option (Fd × List DirEntry)) String := Id.run do
  let finish := fun (files : List Candidate) => render q shellName env files
  let done := fun (v : String) => (⟨none, fun _ => pure (.inr v)⟩ :
    PosixMachine CoreCaps (Option (Fd × List DirEntry)) String)
  if !shellNames.contains shellName then return done (finish [])
  let some req := pathRequest? q env | return done (finish [])
  if req.homeOnly then return done (finish (pathCandidates q req []))
  let read := LojitaCtx.Io.FsLib.readDir ioCap fsCap req.dir.toUTF8.data.toList
  let wantMode := ["zsh","elvish","powershell"].contains shellName && !envTrue env "NO_COLOR" false
  return ⟨read.init, fun st => do
    match ← read.step st with
    | .inl st' => return .inl st'
    | .inr (.ok es) =>
      let entries ← es.filterMapM (loadEntry req wantMode)
      return .inr (finish (pathCandidates q req entries))
    | .inr _ => return .inr (finish [])⟩

def genIO (s : Script) (shellName : String) (words : List String) (env : Env) :=
  renderIO (plan s words) shellName env

/-- A lone command word does not request completion of its first argument. -/
theorem plan_lone (s : Script) (program : String) : plan s [program] = {} := rfl

/-- The generic protocol is independent of directory contents: it completes
in one pure round without acquiring a descriptor or statting a path. -/
theorem generic_no_syscalls (s : Script) (ws : List String) (env : Env) (st : Option (Fd × List DirEntry)) :
    (genIO s "generic" ws env).step st = .pure (.inr (gen s "generic" ws env)) := rfl



end Argc.Compgen

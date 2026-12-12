import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import LojitaCtx.Oracle.PosixFunctor
import Tags.Types
import Tags.Registry
import Tags.Config
import Tags.Listings
import LojitaCtx.Io.BufferState
import Tags.Render
import Tags.Pseudo
import Tags.Parse
namespace Tags.Main
open LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle
open Tags.Types Tags.Registry Tags.Config Tags.Listings Tags.Render Tags.Parse

def hIo : .fdIoCap ∈ CoreCaps := .head _
def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
def b (s : String) : Bytes := s.toUTF8.data.toList
def str (bs : Bytes) : String := (String.fromUTF8? bs.toByteArray).getD ""
def getArgs : FreeSys CoreCaps (List String) := do
  let .ok args ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv | return []
  return args.map str

def showResult (res : Result) :=
  let (rc,out,err) := res
  (writeAll hIo { fd := 2, remaining := b err }).bind fun _ =>
    (writeAll hIo { fd := 1, remaining := b out }).map fun _ => rc


inductive ReadAs where
  | input (mt : Nat) (exec : Bool)
  | opt
  | old
  | names (filter : Bool)
  | rules (key : String)

inductive Job where
  | args (values : List String)
  | config (path : String) (optional : Bool)
  | beginFiles
  | visit (path : String) (depth : Nat) (parents : List Nat)
  | dir (path : String) (depth : Nat) (parents : List Nat) (config : Bool)
  | file (path : String) (usage : ReadAs)
  | stdin (filter : Bool)
  | term
  | stream
  | payload (path : String) (size : Nat)
  | send
  | doneRequest

structure State where
  cwd : String
  todo : List Job
  cfg : Cfg := {}
  output : Array String := #[]
  seen : List String := []
  loaded : List String := []
  dirState : Option (Fd × List DirEntry) := none
  fileState : Option (Fd × ReadProgress) := none
  inState : ReadProgress := (readAll hIo {fd := 0}).init
  writing : Option WriteProgress := none
  count : Nat := 0
  lines : Int := 0
  listError : Bool := false
  started : Nat := 0
  elapsed : Nat := 0
  size : Nat := 0
  numTags : Nat := 0

def addInput (st : State) (path txt : String) (mt : Nat) (exec : Bool) : State := Id.run do
  let c := st.cfg
  let lang := detect c path txt exec
  if c.has "print-language" then
    return {st with output := st.output.push (path ++ ": " ++ (if lang.isEmpty then "NONE" else lang) ++ "\n")}
  if lang == "" then return st
  let src := source c path lang txt
  let view := view c (outName c st.cwd path) mt
  let tags := parse c src
  let info := if st.seen.contains lang then [] else Tags.Pseudo.perLang c lang
  let rendered := info ++ linesFor c src view tags
  let ls := if c.on "filter" then sortLines c rendered else rendered
  return {st with seen := st.seen.insert lang, output := st.output ++ ls.toArray, count := st.count+1, lines := st.lines + Int.ofNat src.lines.size - 1, size := st.size + txt.utf8ByteSize, numTags := st.numTags + ls.length}

def cleaned (txt : String) : List String :=
  ((txt.splitOn "\n").map trim).filter (fun l => l != "" && !l.startsWith "#")

def optTokens (txt : String) : List String :=
  (cleaned txt).flatMap fun l =>
    if l.startsWith "-" && !l.startsWith "--" && l.contains " " then [left l " ",trim (right l " ")] else [l]

def optionJobs (st : State) (args : List String) : State := Id.run do
  let mut chunk := #[]
  for a in args, i in [:args.length] do
    let k := left a "="
    let v := right a "="
    let load := ["--options","--options-maybe"].contains k && v != "NONE"
    let rules := (k.startsWith "--regex-" || k == "--exclude") && v.startsWith "@"
    if load || rules then
      let c := parseArgs chunk.toList st.cfg
      let j := if rules then Job.file (drop v 1) (.rules (drop k 2)) else Job.config v (k == "--options-maybe")
      return { st with cfg := c, todo := j :: .args (args.drop (i+1)) :: st.todo }
    chunk := chunk.push a
  return {st with cfg := parseArgs chunk.toList st.cfg}

def listJobs (st : State) (txt : String) (filter : Bool) : State :=
  let ls := cleaned txt
  let c := st.cfg
  let parsed := parseArgs ls {c with files := []}
  let jobs := parsed.files.flatMap fun f => [Job.visit f 0 []] ++ (if filter then [Job.term] else [])
  {st with cfg := parsed, todo := jobs ++ st.todo}

def validTagFile (txt : String) : Bool :=
  let l := left txt "\n"
  let fields := l.splitOn "\t"
  let addr := col fields 2
  txt == "" || txt.startsWith "\x0c" || l.startsWith "!_TAG_" ||
    (fields.length >= 3 && (addr.startsWith "/" || addr.startsWith "?" || (take addr 1).toNat?.isSome))

def completed := "{\"_type\": \"completed\", \"command\": \"generate-tags\"}\n"
def greeting := "{\"_type\": \"program\", \"name\": \"Universal Ctags\", \"version\": \"6.2.0\"}\n"
def jsonError (msg : String) := "{\"_type\": \"error\", \"message\": " ++ quote msg ++ ", \"fatal\": true}\n"

def attrVal (txt key : String) : String :=
  let val := unlead (right (right txt (quote key)) ":")
  if val.startsWith "\"" then left (drop val 1) "\""
  else left (left val ",") "}"

def streamLine (st : State) (line : String) : State := Id.run do
  let c := st.cfg
  let txt := trim line
  let again := {st with todo := Job.stream :: st.todo}
  if txt == "" then return again
  if !c.has "_interactive" then return listJobs again txt true
  let report := fun msg => {again with todo := Job.send :: again.todo, output := #[jsonError msg]}
  if !(txt.startsWith "{" && txt.endsWith "}" || txt.startsWith "[" && txt.endsWith "]") then
    return report "invalid json"
  if !txt.contains (quote "command") then return report "command name not found"
  if attrVal txt "command" != "generate-tags" then return report "unknown command name"
  if !txt.contains (quote "filename") then return report "invalid generate-tags request"
  let path := attrVal txt "filename"
  let some size := (trim (attrVal txt "size")).toNat? | do
    if c.opt "_interactive" == "sandbox" then
      return report "invalid request in sandbox submode: reading file contents from a file is limited"
    return {again with todo := .file path (.input 0 false) :: .doneRequest :: again.todo}
  return {again with todo := .payload path size :: .doneRequest :: again.todo}

def latin1 (s : String) : Bool :=
  ["latin1","latin-1","iso-8859-1","iso8859-1","iso_8859-1","cp1252","windows-1252"].contains s.toLower

def knownEncoding (s : String) : Bool :=
  latin1 s || ["utf8","utf-8","utf-16","utf-16le","utf-16be","us-ascii","ascii"].contains s.toLower

def decode (bs : Bytes) (enc : String) : String :=
  if latin1 enc then String.ofList (bs.map (fun x => Char.ofNat x.toNat))
  else if enc.toLower.startsWith "utf-16" then Id.run do
    let a := bs.toArray
    let big := enc.toLower == "utf-16be" || a[0]? == some 254
    let mut txt := ""
    for i in [:a.size/2] do
      let (x,y) := (a[2*i]!.toNat,a[2*i+1]!.toNat)
      txt := txt.push (Char.ofNat (if big then x*256+y else y*256+x))
    return txt
  else (String.fromUTF8? bs.toByteArray).getD (String.ofList (bs.map (fun x => Char.ofNat x.toNat)))

def receive (st : State) (path : String) (asWhat : ReadAs) (res : Ret Bytes) : State := Id.run do
  let c := st.cfg
  let .ok bs := res | match asWhat with
    | .old => return st
    | .names _ => return {st with listError := true, cfg := c.die ("cannot open list file \"" ++ path ++ "\" : No such file or directory")}
    | .input .. =>
      if c.has "_interactive" then
        let msg := quote ("cannot open input file \"" ++ path ++ "\"")
        let l := "{\"_type\": \"error\", \"message\": " ++ msg ++ ", \"warning\": true, \"errno\": 2, \"perror\": \"No such file or directory\"}\n"
        return {st with output := #[l]}
      return {st with cfg := c.warn ("cannot open input file \"" ++ path ++ "\" : Permission denied")}
    | _ => return {st with cfg := c.die ("cannot open \"" ++ path ++ "\" : No such file or directory")}
  let txt := str bs
  match asWhat with
  | .input mt exec =>
    let lang := detect c path txt exec
    let enc := c.opt ("input-encoding-" ++ lang) (c.opt "input-encoding")
    let txt := if enc == "" && (txt != "" || bs.isEmpty) then txt else decode bs enc
    let content := if txt.startsWith "\uFEFF" then drop txt 1 else txt
    return addInput st path content mt exec
  | .opt => return { st with todo := .args (optTokens txt) :: st.todo }
  | .names filter => return listJobs st txt filter
  | .rules k => return {st with todo := .args ((cleaned txt).map (fun l => "--" ++ k ++ "=" ++ l)) :: st.todo}
  | .old =>
    if (txt == "" && !bs.isEmpty) || (!validTagFile txt && !(txt.startsWith "{\"_type\": \"" && (txt.contains "\"tag\"" || txt.contains "\"ptag\""))) then
      return {st with cfg := c.die ("\"" ++ path ++ "\" doesn't look like a tag file; I refuse to overwrite it.")}
    if !c.on "append" || txt == "" then return st
    let rows := ((txt.splitOn "\n").filter (· != "")).map (· ++ "\n")
    return {st with output := rows.toArray}

def check (c : Cfg) : Cfg := Id.run do
  if c.fmt == "xref" then
    if let .error e := xFormat c (fun _ => "") then return c.die e
  let mut r := c
  if c.has "output-encoding" && !c.has "input-encoding" then r := r.warn "--input-encoding is not specified"
  if c.has "input-encoding" then
    let enc := c.opt "input-encoding"
    let target := c.opt "output-encoding" "UTF-8"
    if !knownEncoding enc || !knownEncoding target then return c.die ("failed opening encoding from '" ++ enc ++ "' to '" ++ target ++ "'")
  if c.fmt.endsWith "ctags" then
    if c.field "z" && !c.field "k" && !c.field "K" then
      r := (r.warn "though z/kind field is enabled, neither k nor K field is not enabled").warn "enable the K field to make the z/kind field printable"
    if c.field "Z" && !c.field "s" then
      r := (r.warn "though Z/scope field is enabled, s field is not enabled").warn "enable the s field to make the Z/scope field printable"
  if c.fmt == "xref" && c.feature "f" && !c.has "_xformat" then
    r := setFlags (r.warn "xref output disables file name tags") "extras" "-f"
  return finish r

def startFiles (st : State) : State := Id.run do
  let c := check st.cfg
  if c.stopped then return {st with cfg := c}
  if c.has "_interactive" then
    let c := {c.record "output" "-" with fmt := "json", sort := 0, pseudo := some false}
    return {st with cfg := c, output := #[greeting], todo := [.send,.stream]}
  let mut jobs := c.files.map (fun p => Job.visit p 0 [])
  if c.has "L" then
    let path := c.opt "L"
    jobs := jobs ++ [if path == "-" then Job.stdin false else Job.file path (.names false)]
  if c.on "filter" then jobs := jobs ++ [.send,.stream]
  if !c.stdout && !c.has "print-language" then jobs := .file c.output .old :: jobs
  let output := if c.has "print-language" then #[] else (Tags.Pseudo.common c st.cwd).toArray
  return {st with cfg := c, output, todo := jobs}

def stat (path : String) (follow : Bool) : FreeSys CoreCaps (Ret StatObs) :=
  FreeSys.call (PolyOp.getAttr (.stat (.atPath none (b path) follow))).toSys hFs

def hClock : .clockCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
def now : FreeSys CoreCaps Nat := do
  let .ok n ← FreeSys.call (PolyOp.getAttr (.clock false)).toSys hClock | return 0
  return n

def tick (st : State) : FreeSys CoreCaps (Sum State State) := do
  let c := st.cfg
  if c.stopped then return .inr st
  let job :: todo := st.todo | do
    if st.started > 0 then
      let n ← now
      return .inr {st with elapsed := n-st.started}
    return .inr st
  let next := {st with todo}
  match job with
  | .beginFiles =>
    let t ← if c.has "totals" then now else pure 0
    return .inl (startFiles {next with started := t})
  | .args vs => return .inl (optionJobs next vs)
  | .config path optional =>
    if st.loaded.contains path || st.loaded.length >= 128 then return .inl next
    let .ok info ← stat path true | return .inl (if optional then next else
      {next with cfg := c.die ("cannot stat \"" ++ path ++ "\" : No such file or directory")})
    let j := if info.kind == .directory then Job.dir path 0 [] true else Job.file path .opt
    return .inl {next with todo := j :: todo, loaded := path :: st.loaded}
  | .visit path depth parents =>
    let skipPath := excluded c path
    if skipPath && c.exceptions.isEmpty then return .inl next
    let .ok info ← stat path (c.on "links" true) | return .inl {next with
      cfg := c.warn ("cannot open input file \"" ++ path ++ "\" : No such file or directory")}
    if info.kind == .directory then
      if !c.on "recurse" || depth >= (c.opt "maxdepth").toNat?.getD 1024 || parents.contains info.ino then return .inl next
      return .inl {next with todo := .dir path depth (info.ino :: parents) false :: todo}
    if skipPath || info.kind != .regular then return .inl next
    let j := Job.file path (.input (info.mtimeNs / 1000000000) (info.mode &&& 0o111 != 0))
    return .inl {next with todo := j :: todo}
  | .dir path depth parents config =>
    match ← (FsLib.readDir hIo hFs (b path)).step st.dirState with
    | .inl sub => return .inl {st with dirState := sub}
    | .inr res =>
      let next := {next with dirState := none}
      let .ok es := res | return .inl next
      let names := es.map (fun e => str e.name)
      let names := if config then (names.filter (fun a => a.endsWith ".ctags" || a.endsWith ".d")).mergeSort (· ≤ ·) else names
      let dir := if path == "." then "" else if path.endsWith "/" then path else path ++ "/"
      let jobs := names.map fun n => if config then Job.config (dir ++ n) true else Job.visit (dir ++ n) (depth+1) parents
      return .inl {next with todo := jobs ++ todo}
  | .file path asWhat =>
    match ← (FsLib.readFileAll hIo hFs (b path)).step st.fileState with
    | .inl sub => return .inl {st with fileState := sub}
    | .inr res => return .inl (receive {next with fileState := none} path asWhat res)
  | .stdin filter =>
    match ← (readAll hIo {fd := 0}).step st.inState with
    | .inl sub => return .inl {st with inState := sub}
    | .inr (res,_) => return .inl (receive next "-" (.names filter) res)
  | .stream =>
    match ← (readLine hIo {fd := 0}).step st.inState with
    | .inl sub => return .inl {st with inState := sub}
    | .inr (.ok (some line),r) => return .inl (streamLine {next with inState := .ready r} (str line))
    | _ => return .inl next
  | .payload path size =>
    match ← (readExact hIo {fd := 0} size).step st.inState with
    | .inl sub => return .inl {st with inState := sub}
    | .inr (res,r) =>
      let bs := match res with | .ok x => x | _ => r.pending
      let r := match res with | .ok _ => r | _ => r.clear
      return .inl (addInput {next with inState := .ready r} path (str bs) 0 false)
  | .term => return .inl {next with todo := .send :: todo, output := st.output.push (c.opt "filter-terminator")}
  | .doneRequest => return .inl {next with todo := .send :: todo, output := st.output.push completed}
  | .send =>
    let writer := writeAll hIo {fd := 1, remaining := []}
    let progress := match st.writing with
      | some w => w
      | none => WriteProgress.ready {fd := 1, remaining := b (String.join st.output.toList)}
    match ← writer.step progress with
    | .inl w => return .inl {st with writing := some w}
    | .inr _ => return .inl {next with output := #[], writing := none}

def drive (args : List String) (cwd : String) : PosixMachine CoreCaps State State :=
  let jobs := [Job.args args, Job.beginFiles]
  let auto := if args.contains "--options=NONE" then [] else [Job.config ".ctags.d" true]
  ⟨{cwd, todo := auto ++ jobs},tick⟩

def stats (st : State) : String := Id.run do
  let c := st.cfg
  if c.on "filter" || (!c.on "totals" && c.opt "totals" != "extra") then return ""
  let count := fun (n : Int) (label : String) => toString n ++ " " ++ label ++ (if n == 1 then "" else "s")
  let elapsed := (st.elapsed + 50000000) / 100000000
  let rate := st.size * 1000000000 / (1024 * max st.elapsed 1)
  let tags := if c.has "print-language" then 0 else st.output.size
  let mut s := count st.count "file" ++ ", " ++ count st.lines "line" ++ " (" ++ toString (st.size/1024) ++ " kB) scanned in "
  s := s ++ toString (elapsed/10) ++ "." ++ toString (elapsed%10) ++ " seconds (" ++ toString rate ++ " kB/s)\n"
  s := s ++ count tags "tag" ++ " added to tag file\n"
  if tags > 0 && c.sort != 0 && c.fmt != "etags" then s := s ++ count tags "tag" ++ " sorted in 0.00 seconds\n"
  return s

def complete (st : State) : Result :=
  let c := st.cfg
  if st.listError && !c.stdout then (1, String.join st.output.toList, c.err) else
  if c.stopped then run c else
  let rows := if c.has "print-language" || c.on "filter" then st.output.toList else sortLines c st.output.toList
  let incl := if c.fmt == "etags" then String.join ((c.values "etags-include").map (fun f => "\x0c\n" ++ f ++ ",include\n")) else ""
  (0, String.join rows ++ incl, c.err ++ stats st)

def emit (st : State) :=
  let c := st.cfg
  let res := complete st
  let out := (c.stopped && !st.listError) || c.stdout || c.has "print-language"
  let data := if out then [] else if latin1 (c.opt "output-encoding") then res.2.1.toList.map (fun ch => UInt8.ofNat ch.toNat) else b res.2.1
  let writer := FsLib.writeFileTrunc hIo hFs (b c.output) data
  let action : PosixMachine CoreCaps (Option (Fd × WriteProgress)) (Ret Unit) :=
    if out then ⟨none, fun _ => .pure (.inr (.ok ()))⟩ else writer
  action.bind fun status =>
    match status with
    | .ok _ => showResult (if out then res else (res.1,"",res.2.2))
    | _ => showResult (1,"",(c.die "cannot open tag file : No such file or directory").err)

def init : FreeSys CoreCaps (List String × String) := do
  let args ← getArgs
  let .ok cwd ← FreeSys.call (PolyOp.getAttr .cwd).toSys hFs | return (args,".")
  return (args,str cwd)

def app :=
  (PosixMachine.ofFree init).bind fun (args,cwd) => (drive args cwd).bind emit

end Tags.Main

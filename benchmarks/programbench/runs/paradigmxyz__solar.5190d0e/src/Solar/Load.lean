import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import Solar.Types
import Solar.Ast
import Solar.Lex
import Solar.Parser
namespace Solar.Load
open Solar.Types Solar.Ast LojitaCtx.Posix LojitaCtx.Io

def hIo : .fdIoCap ∈ CoreCaps := .head _
def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
def bytes (s : String) : Bytes := s.toUTF8.data.toList
def decode (b : Bytes) := (String.fromUTF8? b.toByteArray).getD ""

def norm (s : String) : String := Id.run do
  let mut xs := []
  for part in s.splitOn "/" do
    if part == "." || part.isEmpty then continue
    if part == ".." then xs := xs.drop 1 else xs := part::xs
  return (if s.startsWith "/" then "/" else "") ++ String.intercalate "/" xs.reverse

def join (dir name : String) :=
  if name.startsWith "/" || dir == "" then name else dir ++ "/" ++ name
def parent (path : String) := String.intercalate "/" (path.splitOn "/").dropLast
def display (base file : String) : String :=
  if base.isEmpty then file else
  let base := if base == "/" then "/" else base ++ "/"
  if file.startsWith base then (file.drop base.length).toString else file

structure Remap where
  context : String
  pre : String
  dest : String
def remap (s : String) : Remap :=
  let parts := s.splitOn "="
  let lhs := (parts.headD "").splitOn ":"
  ⟨String.intercalate ":" lhs.dropLast,lhs.getLast?.getD "",String.intercalate "=" (parts.drop 1)⟩

def mapped (maps : List Remap) (ctx path : String) : String := Id.run do
  let mut best := (0,0)
  let mut answer := path
  for m in maps do
    if !ctx.startsWith m.context || !path.startsWith m.pre then continue
    if path != m.pre && !m.pre.endsWith "/" && !(path.drop m.pre.length).toString.startsWith "/" then continue
    if m.context.length < best.1 || (m.context.length == best.1 && m.pre.length < best.2) then continue
    best := (m.context.length,m.pre.length)
    let tail := (path.drop best.2).toString
    answer := join m.dest (if tail.startsWith "/" then (tail.drop 1).toString else tail)
  return answer

structure RequestFile where
  path : String
  span : Option Span := none
  fromFile : String := ""
  deriving Inhabited

structure Project where
  units : List UnitAst := []
  diags : List Diag := []
  yul : Bool := false

structure Queue where
  cwd : String
  base : String
  maps : List Remap
  todo : List RequestFile
  done : List String := []
  proj : Project := {}

def candidates (o : Options) (s : Queue) (r : RequestFile) : List String := Id.run do
  if r.path == "-" && r.span.isNone then return ["<stdin>"]
  let rel := r.path.startsWith "./" || r.path.startsWith "../"
  let file := if rel && r.span.isSome then norm (join (parent r.fromFile) r.path) else norm r.path
  let path := mapped s.maps r.fromFile file
  let root := if s.base != s.cwd && o.basePath.isSome then s.base else s.cwd
  let dir := if s.base == "" then s.cwd else root
  let dirs := if rel then [""] else [""] ++ o.includes
  return (dirs.map fun inc => norm (join (join dir (norm inc)) path)).eraseDups

def existsPath (path : String) : FreeSys CoreCaps Bool := do
  let .ok _ ← FreeSys.call (PolyOp.getAttr (.stat (.atPath none (bytes path) true))).toSys hFs | return false
  return true

def locate (o : Options) (s : Queue) (r : RequestFile) : FreeSys CoreCaps (Except Diag String) := do
  let mut matchesFound := []
  for path in candidates o s r do
    if path == "<stdin>" || (← existsPath path) then
      if r.span.isNone && matchesFound.isEmpty && path == (candidates o s r).headD "" then return .ok path
      matchesFound := path::matchesFound
  match matchesFound.reverse with
  | [] => return .error {msg:="file " ++ r.path ++ " not found",span:=r.span}
  | [path] => return .ok path
  | paths => return .error {msg:="multiple files match " ++ r.path ++ ": " ++ String.intercalate ", " (paths.map (display s.base)),span:=r.span}

def failReq (s : Queue) (r : RequestFile) (d : Diag) : Queue :=
  let errors := if r.span.isNone then [d] else s.proj.diags ++ [d]
  {s with proj:={s.proj with diags:=errors},todo:=if r.span.isNone then [] else s.todo}

def osMsg : Errno → String
  | .EISDIR => "Is a directory (os error 21)"
  | .EACCES => "Permission denied (os error 13)"
  | .ENOTDIR => "Not a directory (os error 20)"
  | .EROFS => "Read-only file system (os error 30)"
  | _ => "No such file or directory (os error 2)"

def fileError (s : Queue) (r : RequestFile) (path err : String) : Queue :=
  failReq s r {msg:="couldn't read " ++ (if path == "<stdin>" then "stdin" else path) ++ ": " ++ err,span:=r.span}

def yulError (src : Source) (t : Tok) (desc : String) (count := 0) : Diag :=
  let msg := "expected " ++ desc
  let label := if count == 0 then msg else "expected one of " ++ toString count ++ " possible tokens"
  {span:=if t.stop == 0 then none else some (t.span src),msg:=msg ++ ", found " ++ Solar.Lex.found t.val,label}

def checkYul (src : Source) (ts : List Tok) : List Diag := Id.run do
  let t := ts.headD default
  if t.val == "object" then
    let n := ts[1]?.getD {t with val:=""}
    if !Solar.Lex.strLit n.val then return [yulError src n "string literal"]
    let b := ts[2]?.getD {n with val:=""}
    if b.val != "{" then return [yulError src b "`{`"]
    let k := ts[3]?.getD {b with val:=""}
    if k.val != "code" then return [yulError src k "`code`"]
  else if t.val != "{" then return [yulError src t "one of `object` or `{`"]
  let mut last := t
  let mut prev := t
  for cur in ts.drop 1 do
    if last.val == ":=" && ["}",",",")"].contains cur.val then
      return [yulError src cur "one of literal or path"]
    if prev.val == "let" && cur.val == "=" then
      return [yulError src cur "one of `,`, `:=`, `break`, `continue`, `for`, `function`, `if`, `leave`, `let`, `switch`, `{`, `}`, or identifier" 13]
    if prev.val == "{" && Solar.Lex.ident last.val && Solar.Lex.ident cur.val &&
        !["let","if","switch","function","object","leave","break","continue"].contains last.val then
      return [yulError src cur "one of `(`, `,`, or `:=`"]
    prev := last
    last := cur
  return []

def yulDiagnostics (o : Options) (src : Source) : List Diag :=
  if !o.unstable.contains "parse-yul" then [{msg:="Yul is not supported yet"}]
  else
    let (ts,ds) := Solar.Lex.lex src
    ds ++ checkYul src ts

def setTarget (q : Queue) (r : RequestFile) (path : String) : Queue :=
  if r.span.isNone then q else
    let units := q.proj.units.map fun u =>
      if u.src.file != r.fromFile then u else
      let imports := u.imports.map fun imp =>
        if imp.path.val == r.path then {imp with target:=display q.base path} else imp
      {u with imports}
    {q with proj:={q.proj with units}}

def addSource (o : Options) (s : Queue) (path data : String) : Queue := Id.run do
  let file := display s.base path
  let src := Source.mk file (data.replace "\r\n" "\n") path
  if s.proj.yul then return {s with proj:={s.proj with diags:=s.proj.diags ++ yulDiagnostics o src,units:={src}::s.proj.units}}
  let (u,ds) := Solar.Parser.parse src
  let imports := if o.unstable.contains "no-resolve-imports" then [] else u.imports
  let more := imports.map fun i => RequestFile.mk i.path.val (some (i.path.span src)) file
  let empty : List Diag := imports.filterMap fun i =>
    if i.path.val == "" then some {msg:="import path cannot be empty",span:=some (i.path.span src)} else none
  return {s with todo:=s.todo ++ more, proj:={units:=u::s.proj.units,diags:=s.proj.diags ++ ds ++ empty}}

def finishRead (o : Options) (s : Queue) (r : RequestFile) (path : String) (read : Ret Bytes) : Queue :=
  match read with
  | .ok bs => match String.fromUTF8? bs.toByteArray with
    | some data => addSource o s path data
    | none => fileError s r path "stream did not contain valid UTF-8"
  | .err e => fileError s r path (osMsg e)
  | _ => fileError s r path "Resource temporarily unavailable (os error 11)"

inductive Loader where
  | init
  | ready (s : Queue)
  | stdin (s : Queue) (r : RequestFile) (p : ReadProgress)
  | file (s : Queue) (r : RequestFile) (path : String) (p : Option (Fd × ReadProgress))

def readProject (o : Options) : PosixMachine CoreCaps Loader Project :=
  ⟨.init,fun
    | .init => do
      let cr ← FreeSys.call (PolyOp.getAttr .cwd).toSys hFs
      let cwd := match cr with | .ok b => decode b | _ => "."
      let root := norm (join cwd (o.basePath.getD ""))
      let base := if ← existsPath root then root else ""
      let files := o.inputs.filter (!·.contains '=')
      let maps := (o.inputs.filter (·.contains '=')).map remap
      if files.isEmpty then return .inr {diags:=[{msg:="no files found",notes:=[{msg:="if you wish to use the standard input, please specify `-` explicitly"}]}]}
      let todo := files.map fun name => RequestFile.mk name none ""
      return .inl (.ready {cwd,base,maps,todo,proj:={yul:=files.all (·.endsWith ".yul")}})
    | .ready s => do
      let r::rs := s.todo | return .inr {s.proj with units:=s.proj.units.reverse}
      let q := {s with todo:=rs}
      match ← locate o s r with
      | .error d =>
        if o.threads != 1 && r.span.isNone then
          let mut errors := [d]
          for other in rs do
            if other.span.isSome then continue
            if let .error e ← locate o q other then errors := errors ++ [e]
          return .inr {diags:=errors}
        return .inl (.ready (failReq q r d))
      | .ok path =>
        let q := setTarget q r path
        if s.done.contains path then return .inl (.ready q)
        let q := {q with done:=path::s.done}
        if path == "<stdin>" then return .inl (.stdin q r (readAll hIo {fd:=0}).init)
        return .inl (.file q r path none)
    | .stdin q r st => do
      match ← (readAll hIo {fd:=0}).step st with
      | .inl p => return .inl (.stdin q r p)
      | .inr (v,_) => return .inl (.ready (finishRead o q r "<stdin>" v))
    | .file q r path st => do
      match ← (FsLib.readFileAll hIo hFs (bytes path)).step st with
      | .inl p => return .inl (.file q r path p)
      | .inr v => return .inl (.ready (finishRead o q r path v))⟩

end Solar.Load

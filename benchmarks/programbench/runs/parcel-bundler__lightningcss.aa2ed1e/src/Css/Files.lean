import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.BufferState
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import Css.Types
import Css.Syntax
import Css.Cli
import Css.At
namespace Css.Files
open Css.Types Css.Syntax LojitaCtx.Posix LojitaCtx.Io

def hIo : .fdIoCap ∈ CoreCaps := .head _
def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
def b (s : String) : Bytes := s.toUTF8.data.toList
def str (s : Bytes) := (String.fromUTF8? s.toByteArray).getD ""

def os (e : Errno) : String :=
  let (num,kind,msg) := match e with
    | .EISDIR => (21,"IsADirectory","Is a directory")
    | .ENOTDIR => (20,"NotADirectory","Not a directory")
    | .EACCES => (13,"PermissionDenied","Permission denied")
    | .EROFS => (30,"ReadOnlyFilesystem","Read-only file system")
    | .EEXIST => (17,"AlreadyExists","File exists")
    | _ => (2,"NotFound","No such file or directory")
  "Os { code: " ++ toString num ++ ", kind: " ++ kind ++ ", message: " ++ json msg ++ " }"

def error (e : Errno) : Response := {status := 1,stderr := "Error: " ++ os e ++ "\n"}
def invalid : Response := {status := 1, stderr := "Error: Error { kind: InvalidData, message: \"stream did not contain valid UTF-8\" }\n"}

def resolver (e : Errno) (l : Option Site) := failAt "180:46" ("ResolverError(" ++ os e ++ ")") l

def runLoop {S A B : Type} (a : A) (body : A → PosixMachine CoreCaps S (A ⊕ B)) :
    PosixMachine CoreCaps (A × S) B :=
  ⟨(a,(body a).init),fun (v,s) => do
    match ← (body v).step s with
    | .inl t => return .inl (v,t)
    | .inr (.inl w) => return .inl (w,(body w).init)
    | .inr (.inr x) => return .inr x⟩

def optional {S A : Type} (act : A ⊕ PosixMachine CoreCaps S A) : PosixMachine CoreCaps (Option S) A :=
  match act with
  | .inl x => ⟨none, fun _ => pure (.inr x)⟩
  | .inr m =>
    ⟨some m.init,fun s => do
      match ← m.step (s.getD m.init) with
      | .inl n => return .inl (some n)
      | .inr x => return .inr x⟩

def fileRead (path : String) : PosixMachine CoreCaps (Option (Fd × ReadProgress)) (Ret Bytes) :=
  if path != "" then FsLib.readFileAll hIo hFs (b path)
  else
    let m := readAll hIo {fd := 0}
    ⟨some (0,m.init),fun s => do
      match ← m.step ((s.map Prod.snd).getD m.init) with
      | .inl n => return .inl (some (0,n))
      | .inr (x,_) => return .inr x⟩

structure Input where
  todo : List (String × Option Site)
  sources : List Source := []

def load (o : Options) (path : String) :=
  runLoop (B := Except Response (List Source)) ({todo := [(path,none)]} : Input) fun state =>
    optional <|
      match state.todo with
      | [] => .inl (.inr (.ok state.sources.reverse))
      | (file,loc) :: rest =>
        if loc.isSome && state.sources.any (·.path == resolve "" file) then
          .inl (.inl {state with todo := rest})
        else .inr <| (fileRead file).map fun r => Id.run do
          let .ok bytes := r
            | let e := match r with | .err e => e | _ => Errno.EIO
              return .inr (.error (if loc.isSome then resolver e loc else error e))
          let some css := String.fromUTF8? bytes.toByteArray | return .inr (.error invalid)
          if file == "" && o.bundle then return .inr (.error (resolver .ENOENT none))
          let name := if loc.isSome then resolve "" file else o.filename
          let parsed := Css.Syntax.parse name css
          let extra := if o.modules && o.bundle then compositionImports 512 parsed.items else []
          let f := {parsed with origin := if loc.isSome then file else name, items := extra ++ parsed.items}
          let deps := if o.bundle then f.items.filterMap (fun r =>
              let h := top r
              if atName h.text != "@import" then none
              else some (joinPath (pathDir f.path) (importParts h.text).1, some {h.loc with file := f.origin}))
            else []
          return .inl {todo := rest ++ deps, sources := f :: state.sources}

def selectEnv (env : Decls) :=
  (env.lookup "BROWSERSLIST_ENV").getD ((env.lookup "NODE_ENV").getD "production")

def rcQuery (env : Decls) (file data : String) : String := Id.run do
  if file == "package.json" then
    let some x := (data.splitOn "\"browserslist\"")[1]? | return ""
    let tail := trim (x.dropWhile (fun c => c.isWhitespace || c == ':')).toString
    let tail := if tail.startsWith "{" then ((tail.splitOn (json (selectEnv env)))[1]?).getD "" else tail
    if tail.contains "[" then
      let val := (((tail.splitOn "[")[1]?).getD "").splitOn "]"
      return (val.headD "").replace "\"" ""
    else return (tail.splitOn "\"")[1]?.getD ""
  let mut on := true
  let mut parts := []
  for s in data.splitOn "\n" do
    let v := trim ((s.splitOn "#").headD "")
    if v.startsWith "[" then on := v.contains (selectEnv env)
    else if on && !v.isEmpty then parts := v :: parts
  return String.intercalate "," parts.reverse

def configure (o : Options) (env : Decls) :=
  let defaultFiles := ["browserslist",".browserslistrc","package.json"]
  let cfg := (env.lookup "BROWSERSLIST_CONFIG").map (fun s => [s])
  let start := if !o.browsers || (env.lookup "BROWSERSLIST").isSome then [] else cfg.getD defaultFiles
  let defaultQuery := if o.browsers then (env.lookup "BROWSERSLIST").getD "defaults" else o.query
  let readCfg := runLoop (B := String) start fun files =>
    optional <| match files with
      | [] => .inl (.inr defaultQuery)
      | file :: rest =>
        .inr <| (fileRead file).map fun r =>
          match r with
          | .ok data =>
            let q := rcQuery env file (str data)
            if q.isEmpty then .inl rest else .inr q
          | _ => .inl rest
  readCfg.map fun query =>
    match Css.At.targets query with
    | .ok targets => Except.ok {o with targets,query}
    | .error s => Except.error ({status := 134, stderr := if o.browsers then s.replace "191:56" "193:39" else s} : Response)

def arguments : FreeSys CoreCaps (Except Response Options × Decls) := do
  let info ← FreeSys.call (PolyOp.getAttr .sysInfo).toSys hEnv
  let pid := match info with | .ok v => v.pid | _ => 1
  let args ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv
  let env ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
  let vars := match env with
    | .ok xs => xs.filterMap fun (k,v) =>
      if ["BROWSERSLIST","BROWSERSLIST_CONFIG","NODE_ENV","BROWSERSLIST_ENV"].contains (str k) then some (str k,str v) else none
    | _ => []
  let parsed := Css.Cli.parse (match args with | .ok xs => xs.map str | _ => [])
  return (parsed.map (fun o => {o with filename := "stdin-" ++ toString pid}),vars)

def parents (path : String) : FreeSys CoreCaps Unit := do
  let mut dir := if path.startsWith "/" then "/" else ""
  for part in (path.splitOn "/").dropLast do
    if !part.isEmpty then
      dir := joinPath dir part
      let _ ← FreeSys.call (PolyOp.mutate (.graph (.mkdir none (b dir) 0o777))).toSys hFs
  return ()

structure Output where
  path : String
  data : String
  mkdir : Bool := false
  deriving Inhabited

def save (files : List Output) (result : Response) :=
  runLoop (B := Response) files fun todo =>
    optional <| match todo with
      | [] => .inl (.inr result)
      | f :: rest =>
        .inr <| (PosixMachine.ofFree (if f.mkdir then parents f.path else pure ())).andThen <|
          (FsLib.writeFileTrunc hIo hFs (b f.path) (b f.data) 0o666).map fun r =>
            match r with
            | .ok () => .inl rest
            | .err e => .inr (error (match e with | .ENOTDIR => if f.mkdir then .EEXIST else e | _ => e))
            | _ => .inr (error .EIO)

def diagnostic (r : Response) : FreeSys CoreCaps Response := do
  if r.status == 134 then
    let .ok v ← FreeSys.call (PolyOp.getAttr .sysInfo).toSys hEnv | return r
    return {r with stderr := r.stderr.replace "thread 'main' (pid)" ("thread 'main' (" ++ toString v.pid ++ ")")}
  return r

def send (r : Response) :=
  (writeAll hIo {fd := 1, remaining := b r.stdout}).andThen <|
    (writeAll hIo {fd := 2, remaining := b r.stderr}).map (fun _ => r.status.toUInt32)

end Css.Files

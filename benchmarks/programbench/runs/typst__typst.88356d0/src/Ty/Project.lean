import Ty.Types
import Ty.Runtime
import Ty.Meta
import Ty.Formats
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.FsLib
namespace Ty.Project
open Ty.Types
open Ty.Runtime
open Ty.Meta

open LojitaCtx.Posix LojitaCtx.Io

def dirStatus (path : String) : FreeSys CoreCaps (Option FileKind) := do
  let .ok st ← FreeSys.call (PolyOp.getAttr (.stat (.atPath none (b path) false))).toSys hFs | return none
  return some st.kind

def mkdir (path : String) : FreeSys CoreCaps Bool := do
  let r ← FreeSys.call (PolyOp.mutate (.graph (.mkdir none (b path) 0o755))).toSys hFs
  match r with
  | .ok _ => return true
  | _ => return false

def copyOne (src dst : String) :=
  (readPath src).bind fun r =>
    let data := match r with | .ok bs => bs | _ => []
    (FsLib.writeFileTrunc hIo hFs (b dst) data).map fun r =>
      match r with | .ok _ => true | _ => false

def copyTree (src dst : String) :=
  loopM ([(src,dst,true)] : List (String × String × Bool)) fun queue =>
    let (x,y,dir) := queue.headD ("","",false)
    let file := (copyOne x y).map fun ok =>
      if ok then Sum.inl queue.tail else Sum.inr false
    let children := (PosixMachine.ofFree (mkdir y)).bind fun ok =>
      (FsLib.readDir hIo hFs (b x)).map fun r => Id.run do
        if !ok then return Sum.inr false
        let .ok entries := r | return Sum.inr false
        let tasks := entries.filterMap fun (e : DirEntry) =>
          if e.kind == FileKind.directory || e.kind == .regular then
            let suffix := "/" ++ decode e.name
            some (x ++ suffix,y ++ suffix,e.kind == FileKind.directory)
          else none
        return Sum.inl (tasks ++ queue.tail)
    selectM queue.isEmpty (pureM (Sum.inr true)) (selectM dir children file)

def newer (v w : String) : Bool :=
  let key := fun (s : String) => (s.splitOn ".").map (fun n => n.toNat?.getD 0)
  decide (key v > key w)

def parseManifest (name version spec s : String) : Except Output (String × String) := do
  let .ok m := Ty.Formats.parseToml s | throw (err "package manifest is malformed")
  let pkg := m.get "package"
  if pkg.kind == "none" then throw (err "package manifest is malformed (missing field \x60package\x60)")
  let n := (pkg.get "name").string
  let v := (pkg.get "version").string
  if n != name then throw (err ("package manifest contains mismatched name \x60" ++ n ++ "\x60"))
  if v != version then throw (err ("package manifest contains mismatched version " ++ v))
  let tmpl := m.get "template"
  if tmpl.kind == "none" then throw (err ("package " ++ spec ++ " is not a template"))
  let dir := (tmpl.get "path").string
  let entry := (tmpl.get "entrypoint").string
  if dir.startsWith "/" || (dir.splitOn "/").contains ".." || dir.isEmpty || entry.isEmpty then
    throw (err "package manifest is malformed")
  return (dir,entry)

def initProject (c : Config) :=
  let request := c.pos.headD ""
  let fallback := err (initError request)
  let parts := (request.drop 1).toString.splitOn "/"
  let ns := parts.headD ""
  let nameVer := (parts[1]?.getD "").splitOn ":"
  let name := nameVer.headD ""
  let dst := c.pos[1]?.getD name
  let data := (c.env.lookup "XDG_DATA_HOME").getD "/work/.local/share"
  let root := c.get "package-path" (data ++ "/typst/packages") ++ "/" ++ ns ++ "/" ++ name
  let invalid := !request.startsWith "@" || parts.length != 2 || ns.isEmpty || name.isEmpty ||
    !((ns++name).toList.all fun x => x.isAlphanum || x == '-' || x == '_')
  let action := (FsLib.readDir hIo hFs (b root)).bind fun res =>
    let versions := match res with
      | .ok entries => entries.filterMap fun (e : DirEntry) =>
        let v := decode e.name
        let vs := v.splitOn "."
        if vs.length == 3 && vs.all (·.toNat?.isSome) && e.kind == FileKind.directory then some v else none
      | _ => []
    let version := nameVer[1]?.getD ((versions.mergeSort newer).headD "")
    let path := root ++ "/" ++ version
    let spec := "@" ++ ns ++ "/" ++ name ++ ":" ++ version
    let manifest := path ++ "/typst.toml"
    selectM (!versions.contains version) (pureM fallback)
      ((readPath manifest).bind fun data =>
        let parsed := match data with
          | .ok bs => parseManifest name version spec (decode bs)
          | _ => .error (err ("failed to read package manifest (file not found (searched at " ++ manifest ++ "))"))
        let (dir,entry) := parsed.toOption.getD ("","")
        let src := path ++ "/" ++ dir
        let attempt := (PosixMachine.ofFree (dirStatus src)).bind fun st =>
          (PosixMachine.ofFree (dirStatus dst)).bind fun existing =>
            let problem := match parsed with
              | .error o => some o
              | .ok _ =>
                if st != some FileKind.directory then some (err ("template directory does not exist (at " ++ src ++ ")"))
                else if existing.isSome then some (err ("project directory already exists (at " ++ dst ++ ")"))
                else none
            selectM problem.isSome (pureM (problem.getD fallback))
              ((copyTree src dst).map fun ok =>
                if ok then {err := "Successfully created new project from " ++ spec ++ " 🎉\nTo start writing, run:\n> cd " ++ dst ++ "\n> typst watch " ++ entry ++ "\n\n"}
                else err ("failed to create project directory (at " ++ dst ++ ")"))
        attempt)
  selectM invalid (pureM fallback) action

end Ty.Project

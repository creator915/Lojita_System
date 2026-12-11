import Rg.Types
import Rg.Log
import Rg.WalkCatalog
import Rg.WalkFilters
import Rg.WalkIgnore
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.FsLib
namespace Rg.Walk
open Rg.Types Rg.WalkFilters LojitaCtx.Posix LojitaCtx.Io

private def limitsOK (o : Opts) : Except String Unit := do
  if let some value := o.get? "max-filesize" then
    if (sizeValue? value).isNone then throw ("rg: error parsing flag --max-filesize: invalid size: '" ++ value ++ "'\n")

def validate (o : Opts) : Except String Unit := do
  limitsOK o
  discard <| prepare o

def typeList (o : Opts) : Except String String := do
  limitsOK o
  let tbl ← Rg.WalkCatalog.table o
  discard <| build o tbl
  return Rg.WalkCatalog.render tbl

inductive Order where
  | asFound | path | accessed | modified | changed
  deriving Inhabited

structure Policy where
  ignore : Rg.WalkIgnore.Settings
  plan : Plan
  logging : Bool
  hidden : Bool
  follow : Bool
  oneFS : Bool
  serial : Bool
  stripDot : Bool
  depth : Option Nat
  sizeLimit : Option Nat
  order : Order
  descending : Bool

private def policy (o : Opts) (p : Plan) (implicitDot : Bool) : Policy := Id.run do
  let (key,v) := (o.pick ["sort","sortr","sort-files","no-sort-files"]).getD ("","")
  let order := if key == "sort-files" || v == "path" then Order.path
               else if v == "accessed" then .accessed else if v == "modified" then .modified
               else if v == "created" then .changed else .asFound
  return {
    ignore := Rg.WalkIgnore.settings o, plan := p, logging := Rg.Log.enabled o, hidden := o.on "hidden", follow := o.on "follow"
    serial := o.num "threads" == 1, oneFS := o.on "one-file-system", stripDot := implicitDot, depth := o.num? "max-depth"
    sizeLimit := (o.get? "max-filesize").bind sizeValue?, order, descending := key == "sortr"
  }

structure Ancestor where
  dev : Nat
  ino : Nat
  path : String

structure Directory where
  path : String
  abs : String
  depth : Nat
  rootDev : Nat
  ancestry : List Ancestor

structure Slot where
  name : String
  path : String
  abs : String
  info : Ret StatObs

inductive Item where
  | root (path : String)
  | child (dir : Directory) (book : Book) (entry : Slot)

structure Progress where
  cwd : String
  todo : List Item
  seed : Book := {}
  filesRev : List FoundFile := []
  errorsRev : List String := []
  sawDir : Bool := false

inductive State where
  | boot
  | next (w : Progress)
  | rules (w : Progress) (dir : Option Directory) (s : Rg.WalkIgnore.State)
  | listing (w : Progress) (d : Directory) (bk : Book) (s : Option (Fd × List DirEntry))
  | gathering (w : Progress) (d : Directory) (bk : Book) (es : List DirEntry) (rev : List Slot)

private def failPath (w : Progress) (path : String) (e : Errno) : State :=
  let msg := "rg: " ++ path ++ ": IO error for operation on " ++ path ++ ": " ++ errText e ++ "\n"
  .next {w with errorsRev := msg :: w.errorsRev}

private def emit (w : Progress) (path : String) (direct : Bool) : State :=
  .next {w with filesRev := ⟨path,direct⟩ :: w.filesRev}

private def enter (c : Policy) (w : Progress) (d : Directory) (bk : Book) : State := Id.run do
  let w := {w with sawDir := true}
  if c.depth.any (d.depth ≥ ·) then return .next w
  let ig := c.ignore
  if !ig.dot && !ig.vcs && !ig.globalGit && !ig.exclude then return .listing w d bk none
  let above := if d.depth != 0 then [] else
    (Rg.WalkIgnore.parents d.abs).map fun a => Rg.WalkIgnore.Job.visit a a ig.parentFiles
  let jobs := above ++ [.visit d.path d.abs true]
  return .rules w (some d) (.next ⟨bk,jobs,[]⟩)

private def rootStep (c : Policy) (w : Progress) (path : String) : FreeSys CoreCaps State := do
  if path == "-" then return emit w path true
  match ← Rg.WalkIgnore.statPath path true with
  | .ok st =>
    if st.kind != .directory then return emit w path true
    let dir := Directory.mk path (Rg.WalkIgnore.absolute w.cwd path) 0 st.dev [⟨st.dev,st.ino,path⟩]
    return enter c w dir w.seed
  | .err .EINTR => return .next {w with todo := .root path :: w.todo}
  | .err e => return failPath w path e
  | .wouldBlock _ => return failPath w path .EAGAIN

private def visitChild (c : Policy) (w : Progress) (d : Directory) (bk : Book) (x : Slot) : State := Id.run do
  match x.info with
  | .err e => return failPath w x.path e
  | .wouldBlock _ => return failPath w x.path .EAGAIN
  | .ok st =>
    let dir := st.kind == .directory
    if !dir && st.kind != .regular then return .next w
    if !keep c.plan bk w.cwd x.abs x.name dir c.hidden c.ignore.requireGit then return .next w
    if !dir then
      if c.sizeLimit.any (st.size > ·) then return .next w
      return emit w x.path false
    if c.oneFS && st.dev != d.rootDev then return .next w
    if let some a := d.ancestry.find? (fun a => a.dev == st.dev && a.ino == st.ino) then
      let msg := "rg: File system loop found: " ++ x.path ++ " points to an ancestor " ++ a.path ++ "\n"
      return .next {w with errorsRev := msg :: w.errorsRev}
    let anc := ⟨st.dev,st.ino,x.path⟩ :: d.ancestry
    return enter c w ⟨x.path,x.abs,d.depth+1,d.rootDev,anc⟩ bk

private def fileTime (o : Order) (x : Slot) : Nat :=
  match x.info with
  | .ok st => match o with
    | .modified => st.mtimeNs
    | .accessed => st.atimeNs
    -- StatObs has no birth-time field. Use status-change time as the
    -- available timestamp for a requested creation-time sort.
    | .changed => st.ctimeNs
    | _ => 0
  | _ => 0

private def ordered (c : Policy) (xs : List Slot) : List Slot :=
  let byTime := fun (a b : Slot) =>
    let t := fileTime c.order a
    let u := fileTime c.order b
    if t == u then decide (a.name ≤ b.name) else t < u
  match c.order with
  | .asFound => if c.serial then xs else xs.reverse
  | .path => xs.mergeSort (fun a b => if c.descending then b.name ≤ a.name else a.name ≤ b.name)
  | _ => xs.mergeSort (fun a b => if c.descending then byTime b a else byTime a b)

private def gather (c : Policy) (w : Progress) (d : Directory) (bk : Book)
    (es : List DirEntry) (rev : List Slot) : FreeSys CoreCaps State := do
  match es with
  | [] =>
    let batch := (ordered c rev.reverse).map (Item.child d bk)
    return .next {w with todo := batch ++ w.todo}
  | e :: more =>
    let name := str e.name
    let abs := Rg.WalkIgnore.joinPath d.abs name
    let path := if c.stripDot && d.depth == 0 && d.path == "." then name else Rg.WalkIgnore.joinPath d.path name
    let allowed := fun dir => keep c.plan bk w.cwd abs name dir c.hidden c.ignore.requireGit
    let relevant := match e.kind with
      | .directory => allowed true
      | .symlink => c.follow && (allowed true || allowed false)
      | .regular => allowed false
      | _ => false
    let disp := if c.stripDot && !path.startsWith "./" then "./" ++ path else path
    let w := if c.logging && (e.kind == .directory || e.kind == .regular) then
      match reason c.plan bk w.cwd abs name (e.kind == .directory) c.hidden c.ignore.requireGit with
      | some why => {w with errorsRev := why.log disp :: w.errorsRev}
      | none => w
      else w
    if !relevant then return .gathering w d bk more rev
    let status ← Rg.WalkIgnore.statPath path c.follow
    match status with
    | .err .EINTR => return .gathering w d bk es rev
    | _ => return .gathering w d bk more (⟨name,path,abs,status⟩ :: rev)

private def advance (c : Policy) (roots : List String) : State → FreeSys CoreCaps (State ⊕ Walked)
  | .boot => do
    let raw ← FreeSys.call (PolyOp.getAttr .cwd).toSys hFs
    if let .err .EINTR := raw then return .inl .boot
    let cwd := match raw with | .ok bs => str bs | _ => "."
    let js ← Rg.WalkIgnore.initialJobs c.ignore cwd
    let w : Progress := { cwd, todo := roots.map Item.root }
    return .inl (.rules w none (.next ⟨{},js,[]⟩))
  | .rules w dir s => do
    match ← Rg.WalkIgnore.step c.ignore s with
    | .inl t => return .inl (.rules w dir t)
    | .inr (bk,err) =>
      let w := {w with errorsRev := err ++ w.errorsRev}
      match dir with
      | some d => return .inl (.listing w d bk none)
      | none => return .inl (.next {w with seed := bk})
  | .next w => do
    match w.todo with
    | [] => return .inr ⟨w.filesRev.reverse,w.errorsRev.reverse,w.sawDir⟩
    | item :: rest =>
      let next := {w with todo := rest}
      match item with
      | .root path => return .inl (← rootStep c next path)
      | .child d bk x => return .inl (visitChild c next d bk x)
  | .listing w d bk s => do
    match ← (FsLib.readDir hIo hFs (b d.path)).step s with
    | .inl t => return .inl (.listing w d bk t)
    | .inr (.ok es) =>
      let es := if c.logging then match c.order with
        | .path => es.mergeSort (fun a b => if c.descending then str b.name ≤ str a.name else str a.name ≤ str b.name)
        | _ => es
        else es
      return .inl (.gathering w d bk es [])
    | .inr (.err .EINTR) => return .inl (.listing w d bk none)
    | .inr (.err e) => return .inl (failPath w d.path e)
    | .inr (.wouldBlock _) => return .inl (failPath w d.path .EAGAIN)
  | .gathering w d bk es rev => return .inl (← gather c w d bk es rev)

def collect (o : Opts) (roots : List String) (implicitDot : Bool) : PosixMachine CoreCaps State Walked :=
  let checked := do limitsOK o; prepare o
  match checked with
  | .error msg => ⟨.boot, fun _ => pure (.inr {errors := [msg]})⟩
  | .ok p =>
    let paths := if roots.isEmpty && implicitDot then ["."] else roots
    ⟨.boot, advance (policy o p implicitDot) paths⟩

end Rg.Walk

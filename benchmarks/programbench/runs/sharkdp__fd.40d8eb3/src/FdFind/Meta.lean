import FdFind.Types
import FdFind.MetaFilter
import FdFind.MetaTime
import FdFind.MetaZone
import LojitaCtx.Io.BufferState
import LojitaCtx.Io.FsLib
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.Types
namespace FdFind.Meta
open FdFind.Types FdFind.MetaFilter FdFind.MetaTime
open LojitaCtx.Posix LojitaCtx.Io

abbrev Predicate := Entry → Bool → Bool
private abbrev ReadState := Option (Fd × ReadProgress)

private def ready {A S : Type} [Inhabited S] (a : A) : PosixMachine CoreCaps S A :=
  { init := default, step := fun _ => .pure (.inr a) }

private inductive Account where
  | any
  | numeric (n : Nat) (neg : Bool)
  | named (name : String) (neg : Bool)

private def uid? (s : String) : Option Nat := do
  let digits := if s.startsWith "+" then String.ofList (s.toList.drop 1) else s
  let n ← digits.toNat?
  guard (n < 2^32)
  return n

private def account (s : String) : Account := Id.run do
  if s.isEmpty then return .any
  let neg := s.startsWith "!"
  let name := if neg then String.ofList (s.toList.drop 1) else s
  if let some n := uid? name then return .numeric n neg
  return .named name neg

private def ownerParts (s : String) : Except String (Account × Account) :=
  match s.splitOn ":" with
  | [u]   => .ok (account u, .any)
  | [u,g] => .ok (account u, account g)
  | _ => .error (invalidValue s "--owner <user:group>"
                  ("more than one ':' present in owner string '" ++ s ++ "'. See 'fd --help'."))

/-- Read just the login name and numeric id fields of passwd(5) / group(5)
    lines. Neither unrelated records nor the comment field need to be UTF-8. -/
def lookupId? (name : String) (bs : Bytes) : Option Nat :=
  let key := bytes name
  (bs.splitOn 10).findSome? fun line =>
    match line.splitOn 58 with
    | who :: _ :: raw :: _ =>
      if who == key && !who.isEmpty then (String.fromUTF8? raw.toByteArray).bind uid? else none
    | _ => none

private abbrev IdTest := Option (Nat × Bool)
private abbrev OwnerTest := IdTest × IdTest

private def idMatches (t : IdTest) (actual : Nat) : Bool := match t with
  | none => true
  | some (n,neg) => (n == actual) != neg

private def resolveAccount (arg : String) (isGroup : Bool) (req : Account) :
    PosixMachine CoreCaps ReadState (Except String IdTest) :=
  match req with
  | .any             => ready (.ok none)
  | .numeric n neg   => ready (.ok (some (n,neg)))
  | .named name neg  =>
    let kind := if isGroup then "group" else "user"
    let path := if isGroup then "/etc/group" else "/etc/passwd"
    (FsLib.readFileAll hIo hFs (bytes path)).map fun reply =>
      let id := match reply with | .ok data => lookupId? name data | _ => none
      match id with
      | some n => .ok (some (n,neg))
      | none => .error (invalidValue arg "--owner <user:group>"
                         ("'" ++ name ++ "' is not a recognized " ++ kind ++ " name"))

private def resolveOwner (arg : String) (user group : Account) :=
  (resolveAccount arg false user).bind fun
    | .ok u => (resolveAccount arg true group).map fun gr => gr.map (fun g => (u,g))
    | .error err => ready (.error err : Except String OwnerTest)

private def optionalTime (nowNs : Nat) (arg : Option String) : Except String (Option (String × Stamp)) :=
  arg.mapM fun s => (parseTime nowNs s).map (fun stamp => (s,stamp))

private def isLocal : Option (String × Stamp) → Bool
  | some (_, .localCivil _) => true
  | _ => false

private def readZone (rt : RunEnv) (required : Bool) :
    PosixMachine CoreCaps ReadState FdFind.MetaZone.Zone :=
  if !required then ready (FdFind.MetaZone.fixed 0) else
    match FdFind.MetaZone.source rt with
    | .offset east => ready (FdFind.MetaZone.fixed east)
    | .file path =>
      (FsLib.readFileAll hIo hFs (bytes path)).map fun
        | .ok bs => (FdFind.MetaZone.decode? bs).getD (FdFind.MetaZone.fixed 0)
        | _      => FdFind.MetaZone.fixed 0

private def resolveTime (z : FdFind.MetaZone.Zone) (t : Option (String × Stamp)) :
    Except String (Option Int) :=
  t.mapM fun (s,v) => match FdFind.MetaZone.resolve? z v with
    | some ns => .ok ns
    | none    => .error ("[fd error]: '" ++ s ++ "' is not a valid date or duration. See 'fd --help'.\n")

private abbrev Bounds := Option Int × Option Int

private def timeBounds (cfg : Config) (rt : RunEnv) :
    PosixMachine CoreCaps ReadState (Except String Bounds) :=
  match optionalTime rt.nowNs cfg.newer, optionalTime rt.nowNs cfg.older with
  | .ok lo, .ok hi =>
    (readZone rt (isLocal lo || isLocal hi)).map fun z => do
      return (← resolveTime z lo, ← resolveTime z hi)
  | .error err, _ | _, .error err => ready (.error err)

private def predicate (k : KindTest) (suffixes : List String) (follow : Bool)
    (sizes : List SizeTest) (owner : OwnerTest) (bounds : Bounds) : Predicate :=
  fun e emptyDir =>
    let st := effectiveStat follow e
    let mtime := Int.ofNat st.mtimeNs
    k.matches st emptyDir && matchExts suffixes e && (sizes.isEmpty || (e.target.any (fun t => t.kind == .regular) && sizes.all (·.matches st.size))) &&
    idMatches owner.1 st.uid && idMatches owner.2 st.gid &&
    bounds.1.all (fun lo => lo < mtime) && bounds.2.all (fun hi => mtime < hi)

private def validatedKinds (ts : List String) : Except String KindTest :=
  match ts.find? (fun s => !(["f","d","l","x","e","s","p","b","c"] : List String).contains s) with
  | none => .ok (parseKinds ts)
  | some bad => .error ("error: invalid value '" ++ bad ++ "' for '--type <filetype>'\n" ++
      "  [possible values: file, directory, symlink, block-device, char-device, executable, empty, socket, pipe]\n\n" ++
      "For more information, try '--help'.\n")

/-- Prepare reusable metadata tests. Account databases are only opened for named
    constraints; relative durations, epoch seconds and offset timestamps require
    no clock or timezone syscalls. The Boolean input is the result of inspecting
    a directory for emptiness, not the emptiness of its stat buffer. -/
def prepare (cfg : Config) (rt : RunEnv) :=
  let raw := cfg.owner.getD ""
  let staticTests := do
    let sizes ← cfg.sizes.mapM parseSize
    let k ← validatedKinds cfg.types
    let (u,g) ← ownerParts raw
    return (k,sizes,u,g)
  match staticTests with
  | .ok (k,sizes,u,g) =>
    let suf := cfg.extensions.map extSuffix
    (resolveOwner raw u g).bind fun
      | .ok o => (timeBounds cfg rt).map fun times => times.map (predicate k suf cfg.follow sizes o)
      | .error err => ready (.error err : Except String Predicate)
  | .error err =>
    ⟨.inl (.inl none), fun _ => .pure (.inr (.error err : Except String Predicate))⟩

end FdFind.Meta

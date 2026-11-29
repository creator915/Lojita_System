import LojitaCtx.Posix.Vfs
import LojitaCtx.Posix.ExtTypes

namespace LojitaCtx.Posix

def vfsGetdents (t : InodeTable) (dirId : InodeId) (offset maxEntries : Nat) :
    Except Errno (List DirEntry × Nat) := do
  let (parent, es) ← t.directory dirId
  let base : List (Bytes × InodeId) := [([46], dirId), ([46, 46], parent)] ++ es.toList
  let slice := (base.drop offset).take maxEntries
  let out ← slice.mapM fun (name, ino) => do
    let n ← t.node ino
    return { ino, kind := n.payload.kind, name }
  return (out, offset + out.length)

def vfsFchmod (t : InodeTable) (id : InodeId) (mode : FileMode) : Except Errno InodeTable := do
  let n ← t.node id
  t.commit [.put id { n with mode := mode &&& 4095 }]

def vfsFchmodat (t : InodeTable) (root start : InodeId) (p : Bytes) (mode : FileMode) :
    Except Errno InodeTable := do
  let id ← resolveAt t root start 40 p true
  vfsFchmod t id mode

def vfsFaccessat (t : InodeTable) (root start : InodeId) (p : Bytes) (amode : Nat) :
    Except Errno Unit := do
  let id ← resolveAt t root start 40 p true
  let n ← t.node id
  let rOk := (amode &&& 4) == 0 || (n.mode &&& 292) != 0
  let wOk := (amode &&& 2) == 0 || (!n.roLayer && (n.mode &&& 146) != 0)
  let xOk := (amode &&& 1) == 0 || (n.mode &&& 73) != 0
  if rOk && wOk && xOk then return () else throw .EACCES

def vfsFtruncate (t : InodeTable) (id : InodeId) (size : Nat) : Except Errno InodeTable := do
  let n ← t.node id
  let .reg b := n.payload | throw .EINVAL
  let xs := b.data.toList
  let nextList : Bytes :=
    if size ≤ xs.length then xs.take size
    else xs ++ List.replicate (size - xs.length) (0 : UInt8)
  t.commit [.put id { n with payload := .reg nextList.toByteArray }]

private def applyTimeSpec (cur nowNs : Nat) : TimeSpec → Nat
  | .omit => cur
  | .now => nowNs
  | .ns v => v

def vfsUtimens (t : InodeTable) (id nowNs : Nat) (atSpec mtSpec : TimeSpec) :
    Except Errno InodeTable := do
  let n ← t.node id
  t.commit [.put id { n with
    atimeNs := applyTimeSpec n.atimeNs nowNs atSpec,
    mtimeNs := applyTimeSpec n.mtimeNs nowNs mtSpec,
    ctimeNs := nowNs }]

def vfsLinkat (t : InodeTable) (root oldStart : InodeId) (oldP : Bytes)
    (newStart : InodeId) (newP : Bytes) (follow : Bool) : Except Errno InodeTable := do
  let targetId ← resolveAt t root oldStart 40 oldP (follow || oldP.getLast? == some 47)
  let n ← t.node targetId
  let dst ← resolveParentAt t root newStart 40 newP false false
  if dst.target.isSome || !validSeg dst.name then throw .EEXIST
  if n.payload.kind == .directory then throw .EPERM
  let par ← t.node dst.parent
  let .dir gp es := par.payload | throw .ENOTDIR
  t.commit [
    .put dst.parent { par with payload := .dir gp (es.insert dst.name targetId) },
    .put targetId { n with nlink := n.nlink + 1 }
  ]

def vfsRenameat2 (t : InodeTable) (root fromDir : InodeId) (fromP : Bytes)
    (toDir : InodeId) (toP : Bytes) (noreplace exchange : Bool) : Except Errno InodeTable := do
  if noreplace && exchange then throw .EINVAL
  if !noreplace && !exchange then return ← vfsRenameat t root fromDir fromP toDir toP
  let src ← resolveParentAt t root fromDir 40 fromP false
  let dst ← resolveParentAt t root toDir 40 toP false
  if !validSeg src.name then throw (.other 16)
  if !validSeg dst.name then throw (if noreplace then .EEXIST else .other 16)
  let some srcId := src.target | throw .ENOENT
  if noreplace then
    if dst.target.isSome then throw .EEXIST
    return ← vfsRenameat t root fromDir fromP toDir toP
  let some dstId := dst.target | throw .ENOENT
  if srcId == dstId then return t
  let sPar ← t.node src.parent
  let .dir sgp ses := sPar.payload | throw .ENOTDIR
  if src.parent == dst.parent then
    let es' := (ses.insert src.name dstId).insert dst.name srcId
    t.commit [.claim srcId, .claim dstId, .put src.parent { sPar with payload := .dir sgp es' }]
  else
    let dPar ← t.node dst.parent
    let .dir dgp des := dPar.payload | throw .ENOTDIR
    t.commit [
      .claim srcId, .claim dstId,
      .put src.parent { sPar with payload := .dir sgp (ses.insert src.name dstId) },
      .put dst.parent { dPar with payload := .dir dgp (des.insert dst.name srcId) }
    ]

def vfsMkfifoat (t : InodeTable) (root start : InodeId) (p : Bytes)
    (mode : FileMode) (pipeId : PipeId) : Except Errno InodeTable := do
  let dst ← resolveParentAt t root start 40 p false false
  if dst.target.isSome || !validSeg dst.name then throw .EEXIST
  let par ← t.node dst.parent
  let .dir gp es := par.payload | throw .ENOTDIR
  let id := t.nextId
  t.commit [
    .put dst.parent { par with payload := .dir gp (es.insert dst.name id) },
    .put id { payload := .pipe pipeId, mode := mode &&& 4095 }
  ]

def vfsGetxattr (t : InodeTable) (id : InodeId) (name : Bytes) : Except Errno ByteArray := do
  if name.isEmpty || name.contains 0 then throw .EINVAL
  let n ← t.node id
  let some v := n.xattrs[name]? | throw (.other 61)
  return v

def vfsSetxattr (t : InodeTable) (id : InodeId) (name : Bytes)
    (val : Option ByteArray) (flags : Nat) : Except Errno InodeTable := do
  if name.isEmpty || name.contains 0 then throw .EINVAL
  let n ← t.node id
  match val with
  | none =>
    if !n.xattrs.contains name then throw (.other 61)
    t.commit [.put id { n with xattrs := n.xattrs.erase name }]
  | some bs =>
    if flags == 1 && n.xattrs.contains name then throw .EEXIST
    if flags == 2 && !n.xattrs.contains name then throw (.other 61)
    t.commit [.put id { n with xattrs := n.xattrs.insert name bs }]

def vfsListxattr (t : InodeTable) (id : InodeId) : Except Errno ByteArray := do
  let n ← t.node id
  return (n.xattrs.toList.flatMap fun (k, _) => k ++ [0]).toByteArray

end LojitaCtx.Posix

import LojitaCtx.Posix.Types
import Seven.Types
import Seven.CabMeta
import Seven.CabBlocks
import Seven.CabLzx
import Seven.Inflate
namespace Seven.Cab
open LojitaCtx.Posix Seven.Types Seven.CabMeta Seven.CabBlocks

private def expand (a : Array UInt8) (c : Cabinet) : Array Expanded := Id.run do
  let mut needs := Array.replicate c.folders.size 0
  let mut fromPrev := false
  for f in c.files do
    if f.folder == 0xfffd || f.folder == 0xffff then fromPrev := true
    if f.folder < 0xfffd then
      needs := needs.set! f.folder (max needs[f.folder]! (f.offset + f.size))
  let ends := folderEnds c
  let mut output := #[]
  for i in [0:c.folders.size] do
    let f := c.folders[i]!
    let stream := if i == 0 && fromPrev then ⟨#[], unavailable⟩ else
      match f.compression &&& 15 with
      | 0 => runFolder () stored a c f ends[i]! needs[i]!
      | 1 => runFolder #[] (zipFrame (fun xs lim wide => Seven.Inflate.runArray xs lim wide)) a c f ends[i]! needs[i]!
      | 3 =>
        match CabLzx.init ((f.compression >>> 8) &&& 31) with
        | .error e => ⟨#[], e⟩
        | .ok initial => runFolder initial CabLzx.frame a c f ends[i]! needs[i]!
      | _ => ⟨#[], unsupported⟩
    output := output.push stream
  return output

private def extractEntry (streams : Array Expanded) (c : Cabinet) (f : FileRec) : Entry := Id.run do
  let e := fileEntry c f
  if f.folder ≥ 0xfffd then return { e with error := unavailable }
  let some s := streams[f.folder]? | return { e with error := headersError }
  if s.bytes.isEmpty && !s.problem.isEmpty then return { e with error := s.problem }
  if f.offset + f.size > s.bytes.size then
    return { e with error := if s.problem.isEmpty then dataError else s.problem }
  return { e with data := (s.bytes.extract f.offset (f.offset + f.size)).toList }

def decode (name : String) (bs : Bytes) (o : Options) : Except String Archive := do
  let _ := name
  let a := bs.toArray
  let c ← parse a
  let entries := if o.cmd.toLower == "l" then c.files.map (fileEntry c) else
    let streams := expand a c
    c.files.map (extractEntry streams c)
  return { format := "Cab", size := c.size, props := archiveProps c, entries := entries.toList }

end Seven.Cab

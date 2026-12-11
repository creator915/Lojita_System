import Std.Data.HashMap.Basic
import Std.Data.HashSet.Basic
import Hush.Types
import Hush.CmdWords
import Hush.CmdPlan
import Hush.Command
namespace Hush.CmdWire
open Hush.Types Hush.CmdWords Hush.CmdPlan Hush.Command

-- HQ01 and HR01. Integers are unsigned, big-endian u32; text is a byte
-- length followed by strict UTF-8 (not NUL-terminated). Lists carry counts.
def maxFrame : Nat := 16 * 1024 * 1024
private def maxList : Nat := 262144
private def maxDepth : Nat := 64
private def reqMagic : Nat := 0x48513031
private def resMagic : Nat := 0x48523031

abbrev Value := Except String (List String)
abbrev Vars := Std.HashMap String Value

structure Request where
  cmd : Node
  file : String
  vars : Vars

def Request.resolve (req : Request) : Resolver := fun name =>
  (req.vars.get? name).getD (.error ("missing async variable: " ++ name))

private structure Writer where
  buf : ByteArray := ByteArray.empty
  seen : Std.HashSet String := {}

private abbrev Put := StateT Writer (Except String) Unit

private def putN (n : Nat) : Put := fun w =>
  if n >= 0x100000000 then .error "integer exceeds async wire format"
  else if w.buf.size + 4 > maxFrame then .error "async frame too large"
  else
    let b := w.buf.push (n / 0x1000000).toUInt8
    let b := (b.push (n / 0x10000).toUInt8).push (n / 0x100).toUInt8
    .ok ((), {w with buf := b.push n.toUInt8})

private def putText (s : String) : Put := do
  putN s.utf8ByteSize
  fun w =>
    if w.buf.size + s.utf8ByteSize > maxFrame then .error "async frame too large"
    else .ok ((), {w with buf := w.buf ++ s.toUTF8})

private def putList {α : Type} (p : α → Put) (xs : List α) : Put := do
  let n := xs.length
  if n > maxList then throw "async list too long"
  putN n
  for x in xs do p x

private def putPos (p : Pos) : Put := do putN p.line; putN p.col

private def putValue : Value → Put
  | .error e => do putN 0; putText e
  | .ok xs => do putN 1; putList putText xs

-- The first occurrence of each variable carries its snapshot, keyed by the
-- same normalized name as CmdWords. Subsequent references need no payload.
-- Errors are *values* here: only reaching that fragment in runChecked raises one.
private def putNode (resolve : Resolver) : Nat → Node → Put
  | 0, _ => throw "async command tree too deep"
  | d+1, .mk tag val pos kids => do
    putText tag; putText val; putPos pos
    if tag == "var" then
      let key := varName val
      if !(← get).seen.contains key then
        modify fun w => {w with seen := w.seen.insert key}
        putValue (resolve key)
    putList (putNode resolve d) kids

private def putProblem (p : Problem) : Put := do
  putN p.status; putText p.message; putPos p.pos; putN (if p.isPanic then 1 else 0)

private def encode (p : Put) : Except String ByteArray := do
  let (_, w) ← p.run {}
  return w.buf

def encodeRequest (cmd : Node) (resolve : Resolver) (file : String) : Except String ByteArray :=
  encode do putN reqMagic; putText file; putNode resolve maxDepth cmd

def encodeResult (r : CmdResult) : Except String ByteArray :=
  encode do
    putN resMagic; putText r.out; putText r.err; putN r.status
    putText r.panic; putText r.message; putPos r.pos; putList putProblem r.failures

private structure Cursor where
  buf : ByteArray
  off : Nat := 0
  vars : Vars := {}

private abbrev Get := StateT Cursor Option
private def invalid {α : Type} : Get α := fun _ => none

private def getN : Get Nat := fun s => do
  let a ← s.buf[s.off]?
  let b ← s.buf[s.off + 1]?
  let c ← s.buf[s.off + 2]?
  let d ← s.buf[s.off + 3]?
  return ((((a.toNat * 256 + b.toNat) * 256 + c.toNat) * 256 + d.toNat), {s with off := s.off + 4})

private def getText : Get String := do
  let n ← getN
  fun s => do
    let stop := s.off + n
    if stop > s.buf.size then none else
      let str ← String.fromUTF8? (s.buf.extract s.off stop)
      return (str, {s with off := stop})

private def items {α : Type} (g : Get α) (rev : List α) : Nat → Get (List α)
  | 0 => pure rev.reverse
  | n+1 => do
    let x ← g
    items g (x :: rev) n

private def getList {α : Type} (g : Get α) : Get (List α) := do
  let n ← getN
  let s ← get
  -- Every item codec starts with at least four bytes. Don't allocate from
  -- an unchecked count, and don't rescan the remaining tail per item.
  if n > maxList || s.buf.size - s.off < 4*n then invalid else items g [] n

private def getPos : Get Pos := do return ⟨← getN, ← getN⟩

private def getValue : Get Value := do
  match ← getN with
  | 0 => return .error (← getText)
  | 1 => return .ok (← getList getText)
  | _ => invalid

private def getNode : Nat → Get Node
  | 0 => invalid
  | d+1 => do
    let tag ← getText
    let val ← getText
    let pos ← getPos
    if tag == "var" then
      let key := varName val
      if !(← get).vars.contains key then
        let value ← getValue
        modify fun s => {s with vars := s.vars.insert key value}
    return .mk tag val pos (← getList (getNode d))

private def getProblem : Get Problem := do
  let code ← getN
  let msg ← getText
  let pos ← getPos
  match ← getN with
  | 0 => return ⟨code, msg, pos, false⟩
  | 1 => return ⟨code, msg, pos, true⟩
  | _ => invalid

private def decodeFrame {α : Type} (buf : ByteArray) (magic : Nat) (g : Get α) : Option α := do
  if buf.size > maxFrame then none else
    let (tag, s) ← getN.run {buf}
    if tag != magic then none else
      let (x, t) ← g.run s
      if t.off == buf.size then some x else none

def decodeRequest (buf : ByteArray) : Option Request :=
  decodeFrame buf reqMagic do
    let file ← getText
    let cmd ← getNode maxDepth
    return ⟨cmd, file, (← get).vars⟩

def decodeResult (buf : ByteArray) : Option CmdResult :=
  decodeFrame buf resMagic do
    let out ← getText
    let err ← getText
    let status ← getN
    let panic ← getText
    let message ← getText
    let pos ← getPos
    let failures ← getList getProblem
    return {out, err, status, panic, message, pos, failures}

end Hush.CmdWire

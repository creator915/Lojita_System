import LojitaCtx.Posix.Tty
import Ag.Types
import Ag.Render
import Ag.RenderValue
import Ag.RenderFormat
namespace Ag.Terminal
open LojitaCtx.Posix Ag.Types Ag.Render Ag.RenderValue

private def padTo (w : Nat) (s : String) :=
  s ++ String.ofList (List.replicate (w-s.length) ' ')

private def used (st : StreamState) :=
  st.widths.foldl (fun n (k,w) => n+k.utf8ByteSize+3+w) 0

def record (cols : Option Nat) (st : StreamState) (row : Row) : StreamState × String :=
  let (nxt,line) := renderRow st row
  match cols, st.mode with
  | some cap, .legacy =>
    if used nxt ≤ cap then (nxt,line)
    else
      let clean := {st with widths := []}
      let (newSt,line2) := renderRow clean row
      if used newSt ≤ cap then (newSt,line2) else
        let kv := sortedPairs (entries .text row.fields)
        let text := if kv.isEmpty then trimRight row.raw else
          String.join (kv.map fun (k,v) => "[" ++ k ++ "=" ++ v ++ "]")
        (clean,text ++ "\n")
  | _, _ => (nxt,line)

private def capWidths : Nat → List Nat → List Nat
  | _, [] => []
  | room, w::ws =>
    let n := min w (room/(ws.length+1))
    n :: capWidths (room-n) ws

private def clip (s : String) (w : Nat) : String :=
  if s.length ≤ w then s else (s.take (w-2)).toString ++ "…"

def table (sz : Winsize) (cols : List String) (rs : List Row) : String := Id.run do
  if rs.isEmpty then return "No data\n"
  let ss := rs.map fun r => entries .text r.fields
  let desired := cols.map fun k =>
    let measured := ss.foldl (init := (none : Option Nat)) fun prev fs =>
      match fs.lookup k with
      | none => prev
      | some x =>
        let n := max x.utf8ByteSize k.utf8ByteSize
        some (match prev with | none => n+8 | some w => if w ≤ n then n+8 else w)
    measured.getD (k.utf8ByteSize+8)
  let widths := if desired.sum > sz.cols then capWidths sz.cols desired else desired
  let cw := cols.zip widths
  let header := String.join (cw.map fun (k,w) => padTo w k)
  let dashes := String.ofList (List.replicate header.length '-')
  let rows := (ss.take (sz.rows-3)).map fun fs =>
    let line := String.join (cw.map fun (k,w) => padTo w (clip ((fs.lookup k).getD "None") w))
    trim line ++ "\n"
  return header.trimAsciiEnd.toString ++ "\n" ++ dashes ++ "\n" ++ String.join rows

end Ag.Terminal

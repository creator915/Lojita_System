import Br.Types
import Br.FastTokens
import Br.FastPrefix
import Br.FastBlock
namespace Br.Fast

open Br.Types Br.FastTokens Br.FastPrefix Br.FastBlock

-- Fixed-point log, used only for the cost comparisons in block selection.
def logScale : Nat := 65536

def scaledLog (n : Nat) : Nat := Id.run do
  if n < 2 then return 0
  let e := n.log2
  let mut f := (n <<< 28) >>> e
  let mut frac := 0
  for _ in [0:16] do
    f := (f*f) >>> 28
    frac := frac*2
    if f >= 2^29 then
      frac := frac+1
      f := f/2
  return e*logScale+frac

def entropy (h : Array Nat) (count : Nat) : Nat :=
  count*scaledLog count - h.foldl (fun s w => s+w*scaledLog w) 0

def canMerge (src : Octets) (lo hi : Nat) (code : Code) : Bool := Id.run do
  let h := sampleHist src lo hi 43
  let n := (hi-lo+42)/43
  let mut cost := 0
  for i in [0:256] do cost := cost+h[i]!*code.depth[i]!
  return cost*logScale <= entropy h n + (200*logScale) + n*(logScale/2)

def economical (src : Octets) (lo hi : Nat) (cmds : Array Cmd) : Bool := Id.run do
  let size := hi-lo
  let count := cmds.foldl (fun n c => n+c.nLit) 0
  if count*100 < size*98 then return true
  let h := sampleHist src lo hi 43
  let n := (size+42)/43
  let cost := max (entropy h n) (n*logScale)
  return cost*43*100 <= size*8*98*logScale

structure Stream where
  sink : Sink
  model : Model

def frame (st : Stream) (q : Nat) (src : Octets) (base stop : Nat) : Stream := Id.run do
  let lg := tableLog q (stop-base)
  let mut table := Array.replicate (1 <<< lg) base
  let mut sink := st.sink
  let mut model := st.model
  let mut pos := base
  for _ in [base:stop] do
    if pos >= stop then break
    let mut limit := min stop (pos + (if q == 0 then 98304 else 131072))
    if q == 0 then
      let h := predictedHist src pos limit
      let lt := mkCode (depths h 14 true)
      let mut weighted := 0
      for j in [0:256] do weighted := weighted+h[j]!*lt.depth[j]!
      let costly := weighted*125 >= 981*h.foldl (·+·) 0
      let block := scan src q pos limit stop lg table pos pos costly
      table := block.table
      let mut cut := block.cut
      let mut cmds := block.cmds
      let mut lastCmds := cmds
      for _ in [limit:stop] do
        if cut != 0 || limit >= stop then break
        let next := min stop (limit+65536)
        if !canMerge src limit next lt then break
        let mut litStart := limit
        if let some c := cmds.back? then
          if c.nLit > 0 && c.ds == 64 then
            litStart := c.insAt
            cmds := cmds.pop
        let add := scan src q limit next stop lg table litStart pos costly
        table := add.table
        lastCmds := add.cmds
        cmds := cmds ++ add.cmds
        cut := add.cut
        limit := next
      if costly && cut == 0 then
        if let some c := lastCmds.back? then
          if c.ds == 64 && c.nLit >= 6210 && c.nLit >= (c.insAt-pos)*50 then
            cut := limit
            lastCmds := lastCmds.pop
      if cut != 0 then
        limit := cut
        sink := verbatim sink src pos limit
      else
        sink := coded sink src (limit-pos) h lt model cmds
      model := nextModel 0 lastCmds
    else
      let block := scan src q pos limit stop lg table pos pos
      table := block.table
      if economical src pos limit block.cmds then
        let h := literalHist src block.cmds
        sink := coded sink src (limit-pos) h (mkCode (depths h 14 true)) (nextModel 1 block.cmds) block.cmds
      else
        sink := verbatim sink src pos limit
    pos := limit
  if sink.sizeBits - st.sink.sizeBits > (stop-base)*8+31 then
    sink := verbatim st.sink src base stop
  return ⟨sink,model⟩

def window (opt : Opt) (size : Nat) (known : Bool) : Nat :=
  let w := opt.window.getD 0
  if w == 0 then (if known then max 10 (min 24 ((size+15).log2+1)) else 24)
  else min 24 (max 10 w)

def initial (w : Nat) (comment : Octets) : Sink := Id.run do
  let s : Sink := {}
  let s := s.put 4 ((max 18 w - 17)*2+1)
  if comment.isEmpty then return s
  let k := if comment.size <= 256 then 1 else if comment.size <= 65536 then 2 else 3
  let s := (((s.put 4 6).put 2 k).put (k*8) (comment.size-1)).aligned
  return { s with bytes := s.bytes ++ comment }

def encodeData (opt : Opt) (src : Octets) (knownSize : Bool) : Octets := Id.run do
  let w := window opt src.size knownSize
  let chunk := min (1 <<< w) 524288
  let pre := initial w opt.comment
  let mut result := pre.bytes
  let mut st : Stream := ⟨{ pre with bytes := #[] }, firstModel⟩
  -- Keep only this fragment's bytes in the rewindable writer; the already
  -- committed prefix need not be copied to test the raw-block fallback.
  for i in [0:(src.size+chunk-1)/chunk] do
    let next := frame st opt.quality src (i*chunk) (min src.size ((i+1)*chunk))
    result := result ++ next.sink.bytes
    st := { next with sink := { next.sink with bytes := #[] } }
  let tail := (st.sink.put 2 3).aligned
  return result ++ tail.bytes

-- Qualities 0 and 1 use a history-only parser. A supplied raw dictionary
-- does not seed that parser. knownSize controls the CLI's automatic window.
def encode? (opt : Opt) (dictionary src : Octets) (knownSize : Bool) : Option Octets :=
  let _ := dictionary
  if opt.quality <= 1 then some (encodeData opt src knownSize) else none

end Br.Fast


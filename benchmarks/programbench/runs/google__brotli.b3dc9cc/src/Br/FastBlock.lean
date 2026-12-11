import Br.Types
import Br.FastPrefix
import Br.FastTokens
namespace Br.FastBlock

open Br.Types Br.FastPrefix Br.FastTokens

def initialDepth (n : Nat) (pairs : List (Nat × Nat)) : Array Nat :=
  pairs.foldl (fun a (i,l) => a.set! i l) (Array.replicate n 0)

-- Canonical code lengths of the one-pass profile's initial model. Only
-- the small subset of RFC command symbols emitted by the parser is live.
def firstCommand := initialDepth 704 [(1,4),(2,4),(3,5),(4,6),(5,6),(6,7),(7,7),(64,7),(65,7),(66,7),(67,8),(68,8),(69,8),(70,8),(71,8),(131,4),(132,4),(133,4),(134,4),(135,4),(136,4),(144,4),(152,5),(160,5),(168,5),(176,6),(184,6),(192,5),(193,5),(194,6),(195,6),(196,6),(197,6),(198,7),(199,7),(256,7),(264,8),(272,8),(280,9),(288,10),(296,10),(304,10),(312,10),(384,7),(385,7),(386,10),(387,10),(388,10),(389,10),(390,10),(391,10),(448,10),(456,10),(464,10),(472,10),(480,10),(488,10),(496,10),(504,10)]
def firstDistance := initialDepth 64 [(0,5),(16,6),(17,6),(18,6),(19,6),(20,6),(21,6),(22,5),(23,5),(24,5),(25,5),(26,5),(27,5),(28,4),(29,4),(30,4),(31,4),(32,4),(33,4),(34,4),(35,5),(36,5),(37,5),(38,5),(39,5),(40,5),(41,6),(42,6),(43,7),(44,7),(45,7),(46,8),(47,10),(48,12),(49,12),(50,12),(51,12),(52,12),(53,12),(54,12),(55,12),(56,12),(57,12),(58,12),(59,12)]

structure Model where
  cmd : Code
  dist : Code

def firstModel : Model := ⟨mkCode firstCommand, mkCode firstDistance⟩

def cmdOrder (q : Nat) : Array Nat := Id.run do
  let mut ins := #[]
  for i in [0:24] do ins := ins.push ((#[2,4,7] : Array Nat)[i/8]! * 64 + i%8*8)
  let mut imp := #[]
  for c in [0:16] do imp := imp.push (c/8*64 + c%8)
  let mut exp := #[]
  for c in [1:24] do exp := exp.push ((#[2,3,6] : Array Nat)[c/8]! * 64 + c%8)
  if q == 0 then return imp ++ exp ++ ins
  return ins ++ imp ++ exp

def nextModel (q : Nat) (cmds : Array Cmd) : Model := Id.run do
  let mut hc := if q == 0 then firstCommand.map (min 1) else initialDepth 704 [(136,1),(144,1)]
  let mut hd := if q == 0 then firstDistance.map (min 1) else initialDepth 64 [(0,1),(20,1)]
  for v in cmds do
    hc := bumps hc v.symbol
    if v.ds < 64 then hd := bumps hd v.ds
  let order := cmdOrder q
  let short := depths (order.map (fun i => hc[i]!)) 15 false
  let mut full := Array.replicate 704 0
  for j in [0:order.size] do full := full.set! order[j]! short[j]!
  return ⟨mkCode full, mkCode (depths hd 14 false)⟩

def sampleHist (src : Octets) (lo hi stride : Nat) : Array Nat := Id.run do
  let mut h := Array.replicate 256 0
  for j in [0:(hi-lo+stride-1)/stride] do h := bumps h src[lo+j*stride]!.toNat
  return h

def predictedHist (src : Octets) (lo hi : Nat) : Array Nat :=
  let sparse := hi-lo >= 32768
  let h := sampleHist src lo hi (if sparse then 29 else 1)
  h.map fun w => w + 2*min w 11 + (if sparse then 1 else 0)

def literalHist (src : Octets) (cmds : Array Cmd) : Array Nat := Id.run do
  let mut h := Array.replicate 256 0
  for c in cmds do
    for i in [c.insAt:c.insAt+c.nLit] do h := bumps h src[i]!.toNat
  return h

def header (s : Sink) (len : Nat) (raw : Bool) : Sink :=
  let nx := if len <= 65536 then 0 else if len <= 1048576 then 1 else 2
  (((s.put 1 0).put 2 nx).put (16+4*nx) (len-1)).put 1 (if raw then 1 else 0)

def verbatim (s : Sink) (src : Octets) (lo hi : Nat) : Sink :=
  let h := (header s (hi-lo) true).aligned
  { h with bytes := h.bytes ++ src.extract lo hi }

def coded (s : Sink) (src : Octets) (len : Nat) (h : Array Nat) (lt : Code)
    (model : Model) (cmds : Array Cmd) : Sink := Id.run do
  let s := (header s len false).put 13 0
  let s := literalTree s h lt
  let s := metaTree s model.cmd.depth (repeatProfitable model.cmd.depth false)
  let mut s := metaTree s model.dist.depth (repeatProfitable model.dist.depth false)
  for v in cmds do
    s := (s.sym model.cmd v.symbol).put v.width v.extra
    for i in [v.insAt:v.insAt+v.nLit] do s := s.sym lt src[i]!.toNat
    if v.ds < 64 then s := (s.sym model.dist v.ds).put v.dw v.dx
  return s

end Br.FastBlock


import Xz.Types
namespace Xz.Frame
open Xz.Types

structure Codec where
  enc1 : Config → Data → Data
  enc2 : Config → Data → Data
  dec1 : Config → Data → Option Nat → Except (String × Data) (Data × Nat)
  dec2 : Config → Data → Nat → Except (String × Data) (Data × Nat)
  check : Nat → Data → Data
  transform : Bool → Filter → Data → Data
  inversePrefix : Data → Filter → Data

def magic : Data := (ByteArray.mk #[0xfd, 0x37, 0x7a, 0x58, 0x5a, 0])
def asByte (n : Nat) : UInt8 := UInt8.ofNat n
def vl (n : Nat) : Data := Id.run do
  let mut k := n
  let mut bs := ByteArray.empty
  for _ in [:9] do
    if k < 128 then return bs.push (asByte k)
    bs := bs.push (asByte (128 + k % 128))
    k := k / 128
  return bs
def vget (d : Data) (p lim : Nat) : Except String (Nat × Nat) := do
  let mut n := 0
  for i in [:9] do
    if p+i >= lim then throw failure
    let v := atN d (p+i)
    if i != 0 && v == 0 then throw failure
    n := n ||| ((v % 128) <<< (i*7))
    if v < 128 then return (n,p+i+1)
  throw failure

def align4 (n : Nat) := (n+3)/4*4
def zeroes (n : Nat) : Data := ⟨Array.replicate n 0⟩
def pad (d : Data) : Data := d ++ zeroes (align4 d.size - d.size)
def withCRC (cc : Codec) (d : Data) := d ++ cc.check 1 d
def dictForProp (x : Nat) := if x == 40 then 0xffffffff else (2 + x % 2) <<< (x/2+11)
def dictProp (n : Nat) := ((List.range 41).find? fun i => dictForProp i >= n).getD 40
def props1 (c : Config) : UInt8 := asByte ((c.pb*5+c.lp)*9+c.lc)
def fsFor (c : Config) : List Filter := if c.filters.isEmpty then
  [⟨if c.format == "lzma" then "lzma1" else "lzma2",""⟩] else c.filters
def scanNum (s : String) : Nat :=
  let chars := s.toList.takeWhile Char.isDigit
  let n := (String.ofList chars).toNat?.getD 0
  let rest := (s.drop chars.length).toString.toLower
  n * (if rest.startsWith "k" then 1024 else if rest.startsWith "m" then 1048576 else if rest.startsWith "g" then 1073741824 else 1)
def optNat (f : Filter) (key : String) (v : Nat) : Nat :=
  match (f.options.splitOn ",").reverse.find? (fun s => s.startsWith (key ++ "=")) with
  | none => v
  | some s => scanNum (s.drop (key.length+1)).toString

def ids : List (String × Nat) := [("delta",3),("x86",4),("powerpc",5),("ia64",6),("arm",7),("armthumb",8),("sparc",9),("arm64",10),("riscv",11),("lzma2",33)]
def filterProps (c : Config) (f : Filter) : Data :=
  if f.name == "lzma2" then (ByteArray.mk #[asByte (dictProp (dictionary c))])
  else if f.name == "delta" then (ByteArray.mk #[asByte (optNat f "dist" 1 - 1)])
  else let o := optNat f "start" 0
       if o == 0 then ByteArray.empty else little o 4
def misaligned (f : Filter) : Bool :=
  let boundary := match f.name with
    | "ia64" => 16
    | "powerpc" | "arm" | "arm64" | "sparc" => 4
    | "riscv" | "armthumb" => 2
    | _ => 1
  boundary > 1 && optNat f "start" 0 % boundary != 0

def filterDesc (c : Config) (f : Filter) : Data :=
  let p := filterProps c f
  let fid := (ids.lookup f.name).getD 33
  vl fid ++ vl p.size ++ p

def rawEnc (cc : Codec) (c : Config) (inp : Data) :=
  let fs := fsFor c
  let data := fs.dropLast.foldl (fun d f => cc.transform true f d) inp
  if (fs.getLast?.map Filter.name) == some "lzma1" then cc.enc1 c data else cc.enc2 c data

def mkBlock (cc : Codec) (c : Config) (d : Data) (bs : Nat) : Data × Data :=
  let fs := fsFor c
  let body := rawEnc cc c d
  let chain := fs.foldl (fun a f => a ++ filterDesc c f) (ByteArray.empty : Data)
  let sizes := if c.forceSingle then ByteArray.empty else vl body.size ++ vl d.size
  let hdrsize := align4 (2 + chain.size + 4 + (if c.forceSingle then 0 else (vl bs).size + (vl (bs+bs/65536*3+4)).size))
  let head := (ByteArray.mk #[asByte (hdrsize/4-1), asByte ((if c.forceSingle then 0 else 0xc0)+fs.length-1)]) ++ sizes ++ chain
  let header := withCRC cc (head ++ zeroes (hdrsize-4-head.size))
  let chk := cc.check c.checkId d
  (header ++ pad body ++ chk, vl (header.size+body.size+chk.size) ++ vl d.size)

private def configureOption (c : Config) (s : String) : Config :=
  match s.splitOn "=" with
  | [k,v] =>
    let n := scanNum v
    match k with
    | "preset" => { c with preset := n, extreme := v.endsWith "e", dictSize := 0, lc := 3, lp := 0, pb := 2 }
    | "dict" => { c with dictSize := if v == "max" then 1610612736 else n }
    | "lc" => { c with lc := if v == "max" then 4 else n }
    | "lp" => { c with lp := if v == "max" then 4 else n }
    | "pb" => { c with pb := if v == "max" then 4 else n }
    | _ => c
  | _ => c

def configured (c : Config) (chainNo : Nat) : Config :=
  if chainNo == 0 then c else
  let fs := (c.chains.lookup chainNo).getD c.filters
  let f := fs.getLast?.getD ⟨"lzma2",""⟩
  (f.options.splitOn ",").foldl configureOption
    { c with filters := fs, preset := 6, extreme := false, dictSize := 0, lc := 3, lp := 0, pb := 2 }

def blockMax (c : Config) : Nat :=
  if c.blockSize != 0 then c.blockSize else
  let largest := if c.blockList.isEmpty then dictionary c else
    c.blockList.foldl (fun z e => max z (dictionary (configured c e.1))) 0
  let normal := max 1048576 (3*largest)
  if c.blockList.isEmpty || c.blockList.any (·.2 == 0) then normal
  else min normal (c.blockList.foldl (fun z e => max z e.2) 1)

def blocks (cc : Codec) (c : Config) (d : Data) : Nat → Nat → List (Nat × Nat) → Nat → Nat → Data → Data → Nat → Data × Data × Nat
  | 0, _, _, _, _, acc, recs, count => (acc,recs,count)
  | k+1, pos, lst, groupLeft, chainNo, acc, recs, count =>
    if pos >= d.size then (acc,recs,count) else
    let (ix,group,rest) := if groupLeft > 0 then (chainNo,groupLeft,lst) else match lst with
      | [] => (0,d.size-pos,[])
      | (j,n)::tail => (j, if n == 0 then d.size-pos else n, if tail.isEmpty then lst else tail)
    let cfg := configured c ix
    let bs := blockMax c
    let size := min (d.size-pos) (min group (if c.forceSingle && c.blockSize == 0 then d.size else bs))
    let block := mkBlock cc cfg (if size == d.size then d else d.extract pos (pos+size)) bs
    blocks cc c d k (pos+size) rest (group-size) ix (acc ++ block.1) (recs ++ block.2) (count+1)

def streamHead (cc : Codec) (c : Config) : Data :=
  magic ++ withCRC cc ⟨#[0,asByte c.checkId]⟩

def pack (cc : Codec) (c : Config) (d : Data) : Data :=
  if c.format == "raw" then rawEnc cc c d
  else if c.format == "lzma" then
    (ByteArray.mk #[props1 c]) ++ little (dictForProp (dictProp (dictionary c))) 4 ++ ByteArray.mk (Array.replicate 8 255) ++ cc.enc1 c d
  else
    let flags : Data := (ByteArray.mk #[0,asByte c.checkId])
    let head := streamHead cc c
    let c := if d.size > planLimit then { c with online := true } else c
    let (body,recs,count) := blocks cc c d (d.size+1) 0 c.blockList 0 0 ByteArray.empty ByteArray.empty 0
    let idx := withCRC cc (pad ((ByteArray.mk #[0]) ++ vl count ++ recs))
    let foot := little (idx.size/4-1) 4 ++ flags
    head ++ body ++ idx ++ cc.check 1 foot ++ foot ++ (ByteArray.mk #[0x59,0x5a])

end Xz.Frame

import LojitaCtx.Posix.Types
import Tiny.Types
import Tiny.Options
import Tiny.Object
namespace Tiny.Executable
open LojitaCtx.Posix Tiny.Types Tiny.Options
open Tiny.Object (Image)

def le (n v : Nat) : Bytes := (List.range n).map (fun j => UInt8.ofNat (v >>> (8*j)))
def w := le 4
def q := le 8
def zero (n : Nat) : Bytes := List.replicate n 0
def cstr (s : String) := bytes s ++ [0]
def align (n : Nat) := (n+7)/8*8
def page := 2097152

def arg (o : Opt) (ks : List String) (fallback : String := "") : String := Id.run do
  for flag in o.flags.reverse do
    if flag.startsWith "-soname" && ks.contains "soname" then return (flag.drop 7).toString
    if flag.startsWith "-Wl," then
      let words := ((flag.drop 4).toString.replace "=" ",").splitOn ","
      for (s,i) in words.zipIdx do
        if ks.contains (s.dropWhile (· == '-')).toString then return words[i+1]?.getD fallback
  return fallback

structure Symbol where
  name : String
  sect : String
  info : Nat := 16
  pos : Nat := 0
  size : Nat := 0
  index : Nat := 0
  deriving Inhabited

def ghash (s : String) := s.toList.foldl (fun n c => (33*n+c.toNat)%4294967296) 5381
def shash (s : String) := s.toList.foldl (fun n c =>
  let k := n*16+c.toNat
  (k%268435456) ^^^ ((k >>> 28) <<< 4)) 0

def symbols (im : Image) (unwind : Bool) : List Symbol := Id.run do
  let mut xs : List Symbol := []
  for (name,info,sec,pos,size) in im.symbols do
    let part := ["",".text",".data",".data.ro",".bss"][sec]?.getD ".bss"
    xs := xs ++ [{name,info,sect := part,pos,size}]
  xs := xs ++ [{name := "_etext",sect := ".text",pos := im.text.length},
     {name := "_edata", sect := ".data",pos := im.data.length}, {name := "_end",sect := ".bss",pos := im.bss}]
  for array in ["preinit","init","fini"] do
    for edge in ["start","end"] do
      xs := xs ++ [{name := "__" ++ array ++ "_array_" ++ edge,sect := ".text"}]
  for (n,size) in [("text",im.text.length),("data",im.data.length),("bss",im.bss),("eh_frame",im.frames.length)] do
    if n != "eh_frame" || unwind then
      xs := xs ++ [{name := "__start_" ++ n,sect := "." ++ n}, {name := "__stop_" ++ n,sect := "." ++ n,pos := size}]
  xs := xs ++ [{name := "_GLOBAL_OFFSET_TABLE_",sect := ".got",info := 17,size := 24}]
  let mut idx := 1
  let mut syms := []
  for x in xs do
    syms := {x with index := idx} :: syms
    idx := idx+x.name.utf8ByteSize+1
  return syms.reverse

def sysvTable (syms : List Symbol) : Bytes := Id.run do
  let sz := 2^(syms.length+1).log2
  let mut buckets := List.replicate sz 0
  let mut chains := [0]
  for (x,i) in syms.zipIdx do
    let j := shash x.name % sz
    chains := buckets[j]?.getD 0 :: chains
    buckets := buckets.set j (i+1)
  return (sz :: (syms.length+1) :: (buckets ++ chains.reverse)).flatMap w

def gnuTable (syms : List Symbol) (nb : Nat) : Bytes := Id.run do
  let count := 2^((syms.length+1)/4).log2
  let mut bloom := List.replicate count (0 : Nat)
  let mut buckets := List.replicate nb (0 : Nat)
  let mut chains := []
  for (x,i) in syms.zipIdx do
    let hash := ghash x.name
    let k := (hash >>> 6)%count
    let bits := (1 <<< (hash%64)) ||| (1 <<< ((hash >>> 6)%64))
    bloom := bloom.set k ((bloom[k]?.getD 0) ||| bits)
    let j := hash%nb
    if buckets[j]? == some 0 then buckets := buckets.set j (i+1)
    let last := !syms[i+1]?.any (fun s => ghash s.name % nb == j)
    chains := (hash/2*2 + last.toNat) :: chains
  return [nb,1,count,6].flatMap w ++ bloom.flatMap q ++ (buckets ++ chains.reverse).flatMap w

structure Sec where
  name : String
  ty : Nat := 1
  flags : Nat := 2
  alignBy : Nat := 8
  width : Nat := 0
  link : String := ""
  info : Nat := 0
  data : Bytes := []
  mem : Nat := 0
  off : Nat := 0
  addr : Nat := 0
  deriving Inhabited

def Sec.size (s : Sec) := s.data.length+s.mem
def indexOf (ss : List Sec) (name : String) :=
  if name == "" then 0 else ss.findIdx (·.name == name) + 1
def find (ss : List Sec) (name : String) := (ss.find? (·.name == name)).getD default
def addr (ss : List Sec) (name : String) := (find ss name).addr

def shdr (ss : List Sec) (names : List String) (s : Sec) : Bytes :=
  let idx := 1 + ((names.takeWhile (· != s.name)).flatMap cstr).length
  w idx ++ w s.ty ++ q s.flags ++ q s.addr ++ q s.off ++ q s.size ++
    w (indexOf ss s.link) ++ w s.info ++ q s.alignBy ++ q s.width

def phdr (ty flags off va filesz memsz alignment : Nat) : Bytes :=
  w ty ++ w flags ++ q off ++ q va ++ q va ++ q filesz ++ q memsz ++ q alignment

def segment (s : Sec) (ty flags alignment : Nat) :=
  phdr ty flags s.off s.addr s.size s.size alignment

def fixFrames (im : Image) (ss : List Sec) : Bytes × Bytes := Id.run do
  let text := addr ss ".text"
  let eh := addr ss ".eh_frame"
  let hdr := addr ss ".eh_frame_hdr"
  let mut frame := im.frames
  let mut table := w 990059265 ++ w (4294967296 + eh - hdr - 4) ++ w im.fdes.length
  for pos in im.fdes do
    let pc := text + (((frame.drop pos).take 4).foldr (fun x n => 256*n+x.toNat) 0)
    frame := frame.take pos ++ w (4294967296 + pc - (eh+pos)) ++ frame.drop (pos+4)
    table := table ++ w (4294967296 + pc - hdr) ++ w (4294967296 + eh + pos - 8 - hdr)
  return (frame,table)

def dynsym (ss : List Sec) (xs : List Symbol) : Bytes :=
  zero 24 ++ xs.flatMap fun x =>
    w x.index ++ le 2 x.info ++ le 2 (indexOf ss x.sect) ++ q (addr ss x.sect + x.pos) ++ q x.size

def dynamic (ss : List Sec) (soname : Nat) : Bytes :=
  let pre := if soname == 0 then [] else [14,soname]
  (pre ++ [30,8,1879048187,1,4,addr ss ".hash",1879047925,addr ss ".gnu.hash",
    5,addr ss ".dynstr",6,addr ss ".dynsym",10,(find ss ".dynstr").size,11,24,7,0,8,0,9,24,1879048185,0,0,0]).flatMap q

def layout (base : Nat) (groups : List (Nat × List Sec)) (start : Nat) : List Sec × Bytes := Id.run do
  let mut va := base
  let mut off := start
  let mut acc : List Sec := []
  let mut ph := []
  for (flags,sections) in groups do
    if sections.isEmpty then continue
    let beginOff := if ph.isEmpty then 0 else align off
    let mut mem := 0
    for sec in sections do
      off := align off
      acc := {sec with addr := va+off, off} :: acc
      off := off+sec.data.length
      mem := mem + sec.mem
    let n := off-beginOff
    ph := ph ++ phdr 1 flags beginOff (va+beginOff) n (n+mem) page
    va := va+page
  return (acc.reverse,ph)

def build (o : Opt) (im : Image) (entry : Nat) : Bytes := Id.run do
  let shared := o.mode == "-shared"
  let dyn := !o.has "-static"
  let unwind := !(o.has "-fno-asynchronous-unwind-tables")
  let interp := dyn && !shared
  let soname := arg o ["soname"]
  let base := if shared then 0 else 4194304
  let exports := if shared || o.has "-rdynamic" then symbols im unwind else []
  let buckets := (exports.length+4)/4
  let ordered := exports.mergeSort (fun a b => ghash a.name % buckets <= ghash b.name % buckets)
  let names := [0] ++ exports.flatMap (fun s => cstr s.name)
  let sn := if soname == "" then 0 else names.length
  let strings := names ++ if soname == "" then [] else cstr soname
  let mut namesOf := [".text",".data",".data.ro",".bss"]
  if unwind then namesOf := namesOf ++ [".eh_frame"]
  let mut pre : List Sec := []
  if interp then
    namesOf := namesOf ++ [".interp"]
    pre := [{name := ".interp", alignBy := 1,data := cstr (arg o ["dynamic-linker"] "/lib64/ld-linux-x86-64.so.2")}]
  if dyn then
    namesOf := namesOf ++ [".dynsym",".dynstr",".hash",".dynamic",".got"] ++
      (if unwind then [".eh_frame_hdr"] else []) ++ [".gnu.hash"]
    pre := pre ++ [
      {name := ".dynsym",ty := 11,link := ".dynstr",info := 1,width := 24,data := zero (24*(ordered.length+1))},
      {name := ".dynstr",ty := 3,alignBy := 1,data := strings},
      {name := ".hash",ty := 5,width := 4,link := ".dynsym",data := sysvTable ordered},
      {name := ".gnu.hash",ty := 1879048182,link := ".dynsym",data := gnuTable ordered buckets}]
  namesOf := namesOf ++ [".shstrtab"]
  let mut code : List Sec := [{name := ".text",flags := 6,data := im.text}]
  let mut ro : List Sec := [{name := ".data.ro",data := im.ro}]
  if unwind then
    ro := ro ++ [{name := ".eh_frame",data := im.frames}]
    if dyn then ro := ro ++ [{name := ".eh_frame_hdr",data := zero (12+8*im.fdes.length)}]
  let mut rel : List Sec := if dyn then
    [{name := ".dynamic",ty := 6,flags := 3,link := ".dynstr",width := 16,data := dynamic [] sn},
     {name := ".got",flags := 3,width := 4,data := zero 24}]
    else []
  let mut rw : List Sec := [{name := ".data",flags := 3,data := im.data},
    {name := ".bss",ty := 8,flags := 3,mem := im.bss}]
  if im.ro.isEmpty then
    code := code ++ ro.take 1
    ro := ro.drop 1
  if im.text.isEmpty && dyn then
    pre := pre ++ code ++ ro
    code := []
    ro := []
  if im.data.isEmpty then
    let empty := rw.take (if im.bss == 0 then 2 else 1)
    rw := rw.drop empty.length
    if dyn then rel := rel ++ empty
    else if !ro.isEmpty then ro := ro ++ empty
    else code := code ++ empty
  let groups := [(4,pre),(5,code),(4,ro),(6,rel),(6,rw)]
  let phnum := (groups.filter (!·.2.isEmpty)).length + 1 + dyn.toNat + (dyn && unwind).toNat + 2*interp.toNat
  let shoff := 64+phnum*56
  let start := shoff + (1+namesOf.length)*64
  let (ss,loads) := layout base groups start
  let last := ss.getLast?.getD default
  let strsec : Sec := {name := ".shstrtab", ty := 3, flags := 0,alignBy := 1, data := 0 :: namesOf.flatMap cstr, off := last.off + last.data.length}
  let (frames,hdr) := fixFrames im ss
  let ss := ss.map (fun sec => {sec with data := match sec.name with
      | ".dynsym" => dynsym ss ordered
      | ".dynamic" => dynamic ss sn
      | ".got" => q (addr ss ".dynamic") ++ zero 16
      | ".eh_frame" => frames
      | ".eh_frame_hdr" => hdr
      | _ => sec.data}) ++ [strsec]
  let h : Bytes := [127,69,76,70,2,1,1] ++ zero 9 ++ [if shared then 3 else 2,0,62,0] ++
    w 1 ++ q (addr ss ".text" + entry) ++ q 64 ++ q shoff ++ w 0 ++ [64,0,56,0] ++
    le 2 phnum ++ [64,0] ++ le 2 (ss.length+1) ++ le 2 ss.length
  let mut ph := if interp then
      phdr 6 4 64 (base+64) (phnum*56) (phnum*56) 4 ++ segment (find ss ".interp") 3 4 1 ++ loads
    else loads
  let d := find ss ".dynamic"
  if dyn then ph := ph ++ segment d 2 6 8
  if dyn && unwind then ph := ph ++ segment (find ss ".eh_frame_hdr") 1685382480 4 8
  ph := ph ++ phdr 1685382482 6 d.off d.addr (if dyn then d.size+24 else 0) (if dyn then d.size+24 else 0) dyn.toNat
  let mut output := h ++ ph ++ zero 64 ++ ss.flatMap (shdr ss namesOf)
  for sec in ss do output := output ++ zero (sec.off-output.length) ++ sec.data
  return output

end Tiny.Executable

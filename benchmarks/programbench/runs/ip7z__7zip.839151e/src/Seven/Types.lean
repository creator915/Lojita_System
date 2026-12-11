import LojitaCtx.Posix.Types
namespace Seven.Types
open LojitaCtx.Posix

def b (s : String) : Bytes := s.toUTF8.data.toList
def str (xs : Bytes) : String := (String.fromUTF8? xs.toByteArray).getD (String.ofList (xs.map (fun x => Char.ofNat x.toNat)))
def le (width n : Nat) : Bytes := (List.range width).map fun i => UInt8.ofNat (n >>> (i*8))
def getLE (xs : Array UInt8) (pos width : Nat) : Nat :=
  (List.range width).foldl (fun n i => n ||| ((xs[pos+i]?.getD 0).toNat <<< (i*8))) 0
def crc32 (xs : Bytes) : Nat :=
  ((xs.foldl (fun (c : UInt32) x =>
    (List.range 8).foldl (fun a _ => (a >>> 1) ^^^ (if a &&& 1 != 0 then 0xedb88320 else 0)) (c ^^^ x.toUInt32)) 0xffffffff) ^^^ 0xffffffff).toNat
def hexN (width n : Nat) : String :=
  String.ofList ((List.range width).reverse.map fun i => "0123456789ABCDEF".toList[(n >>> (4*i)) % 16]!)

structure Preserved where
  number : Nat
  sizes : List Nat
  stages : List (Nat × Bytes × Nat)
  payload : Bytes
  deriving Inhabited

structure Entry where
  name : String := ""
  data : Bytes := []
  size : Nat := 0
  isDir : Bool := false
  mtimeNs : Nat := 0
  mode : Nat := 0
  packed : Option Nat := none
  crc : Option Nat := none
  method : String := ""
  props : List (String × String) := []
  error : String := ""
  preserved : Option Preserved := none
  memberIndex : Nat := 0
  deriving Inhabited

structure Archive where
  format : String := ""
  size : Nat := 0
  props : List (String × String) := []
  entries : List Entry := []
  deriving Inhabited

structure Options where
  cmd : String := ""
  switches : List String := []
  arc : String := ""
  names : List String := []
  deriving Inhabited

def Options.has (o : Options) (key : String) := o.switches.any (fun s => s.toLower == key.toLower)
def Options.val? (o : Options) (key : String) : Option String :=
  ((o.switches.filter fun s => s.toLower.startsWith key.toLower).getLast?).map fun s => (s.drop key.length).toString

def plural (n : Nat) (one many : String) := toString n ++ " " ++ (if n == 1 then one else many)
def nbytes (n : Nat) := toString n ++ " bytes"
def humanSize (n : Nat) := if n == 0 then "0 bytes" else nbytes n ++ " (" ++ toString ((n+1023)/1024) ++ " KiB)"
def totalSize (es : List Entry) : Nat := es.foldl (fun n e => n+e.size) 0
def dirs (es : List Entry) := (es.filter (·.isDir)).length
def tally (es : List Entry) : String := Id.run do
  let nd := dirs es
  let nf := es.length - nd
  let ds := if nd > 0 then plural nd "folder" "folders" ++ ", " else ""
  return ds ++ plural nf "file" "files" ++ ", " ++ humanSize (totalSize es)

end Seven.Types

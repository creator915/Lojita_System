import LojitaCtx.Posix.Types
namespace Eye.Types

-- The compact-protocol tree is shared by the footer and all page headers.
inductive Value where
  | none
  | num (x : Int)
  | bin (bs : ByteArray)
  | seq (xs : List Value)
  | obj (fields : List (Nat × Value))
  deriving Inhabited

def Value.get (v : Value) (id : Nat) : Value :=
  match v with
  | .obj xs => (xs.find? (·.1 == id)).map Prod.snd |>.getD .none
  | _ => .none

def Value.absent (v : Value) : Bool :=
  match v with | .none => true | _ => false

def Value.int (v : Value) (d : Int := 0) : Int :=
  match v with | .num i => i | _ => d

def Value.nat (v : Value) (d : Nat := 0) : Nat :=
  match v with | .num i => i.toNat | _ => d

def Value.bytes (v : Value) : ByteArray :=
  match v with | .bin bs => bs | _ => ByteArray.empty

def Value.str (v : Value) (d : String := "") : String :=
  match v with | .bin bs => (String.fromUTF8? bs).getD d | _ => d

def Value.items (v : Value) : List Value :=
  match v with | .seq xs => xs | _ => []

def byte (bs : ByteArray) (i : Nat) : Nat :=
  (bs[i]?.getD 0).toNat

def le (bs : ByteArray) (i n : Nat) : Nat :=
  (List.range n).foldl (fun x j => x + ((byte bs (i+j)) <<< (8*j))) 0

def signed (x bits : Nat) : Int :=
  if x ≥ (1 <<< (bits-1)) then (x : Int) - ((1 : Nat) <<< bits) else x

structure Field where
  name : String
  typ : Nat                    -- physical enum; 8 for groups
  rep : Nat := 0               -- REQUIRED / OPTIONAL / REPEATED
  conv : Nat := 99             -- converted type; 99 for none
  len : Nat := 0               -- fixed byte array length
  scale : Nat := 0
  maxDef : Nat := 0
  maxRep : Nat := 0
  logical : Value := .none
  depth : Nat := 0
  kids : Nat := 0
  deriving Inhabited

structure Chunk where
  codec : Nat
  encodings : List Nat
  offset : Nat
  count : Nat
  raw : Nat
  size : Nat
  stats : Value
  fileOffset : Nat := 0
  description : Value := .none
  deriving Inhabited

structure Group where
  count : Nat
  raw : Nat
  size : Nat
  cols : Array Chunk
  deriving Inhabited

structure Table where
  version : Nat
  creator : String
  count : Nat
  fields : Array Field
  groups : Array Group
  data : Array (Array String) := #[]   -- column-major
  deriving Inhabited

end Eye.Types

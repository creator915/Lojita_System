import LojitaCtx.Posix.Types
namespace Xsv.Types
open LojitaCtx.Posix

abbrev Field := Bytes
abbrev Row := List Field
abbrev Rows := List Row

def b (s : String) : Bytes := s.toUTF8.data.toList
def str (x : Bytes) : String := String.fromUTF8! x.toByteArray
def txt (x : Bytes) : String := (String.fromUTF8? x.toByteArray).getD ""
structure Args where
  cmd : String := ""
  pos : List String := []
  opts : List (String × String) := []
  deriving Inhabited

def Args.has (a : Args) (k : String) := a.opts.any (fun p => p.1 == k)
def Args.val (a : Args) (k : String) (dflt : String := "") : String :=
  (a.opts.lookup k).getD dflt
def Args.num (a : Args) (k : String) (dflt : Nat := 0) : Nat :=
  ((a.val k).toNat?).getD dflt
def Args.noHead (a : Args) := a.has "no-headers"

structure Data where
  path : String := "-"
  rows : Rows := []
  offsets : List Nat := []
  err : String := ""
  indexed : Bool := false
  deriving Inhabited

def Data.header (d : Data) : Row := d.rows.headD []
def Data.body (d : Data) (a : Args) : Rows := if a.noHead then d.rows else d.rows.drop 1
def Data.pre (d : Data) (a : Args) : Rows := if a.noHead then [] else d.rows.take 1

abbrev Selector := String → Row → Bool → Except String (List Nat)
def project (indices : List Nat) (r : Row) : Row := indices.map (fun i => r[i]?.getD [])

structure Output where
  out : Bytes := []
  err : String := ""
  code : UInt32 := 0
  files : List (String × Bytes) := []
  dirs : List String := []
  deriving Inhabited

def fail (s : String) (out : Bytes := []) : Output := {out, err := s ++ "\n", code := 1}
def finish (bs : Bytes) (err : String) : Output := if err.isEmpty then {out := bs} else fail err bs

structure Writer where
  delim : UInt8 := 44
  quote : UInt8 := 34
  escape : Option UInt8 := none
  term : Bytes := [10]
  always : Bool := false
  deriving Inhabited

def Writer.field (w : Writer) (f : Field) (force : Bool) : Bytes :=
  if force || w.always || f.any (fun x => x == w.delim || x == w.quote || w.escape == some x || ((x == 10 || x == 13) && w.term.contains 10) || w.term.contains x) then
    [w.quote] ++ f.flatMap (fun x => if x == w.quote then [w.escape.getD w.quote, x] else [x]) ++ [w.quote]
  else f
def Writer.row (w : Writer) (r : Row) : Bytes :=
  match r with
  | [] => [w.quote,w.quote] ++ w.term
  | [f] => w.field f f.isEmpty ++ w.term
  | _ => List.intercalate [w.delim] (r.map (fun f => w.field f false)) ++ w.term

def csv (rs : Rows) (w : Writer := {}) : Bytes := rs.flatMap w.row

end Xsv.Types

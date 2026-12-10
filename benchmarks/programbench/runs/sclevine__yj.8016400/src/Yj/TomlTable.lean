import Std.Data.TreeMap.Basic
import Yj.Types
import Yj.TomlText
namespace Yj.TomlTable

open Yj.Types Yj.TomlText

inductive Origin
  | implied
  | dotted
  | reused
  | declared
  deriving BEq

-- Array-of-tables headers expose their newest table; static values do not.
-- Dotted assignments have a special descent rule for an empty static array.
inductive Node
  | value (v : Val)
  | table (how : Origin) (index : Std.TreeMap String Nat) (fields : Array (String × Node))
  | series (latest : Node) (earlier : List Node)

def emptyTab (how : Origin := .declared) : Node := .table how {} #[]

inductive Action
  | assign (v : Val)
  | declare
  | append

def redef (name : List String) : String :=
  "Key '" ++ pathName name ++ "' has already been defined."

def atLeaf (op : Action) (name : List String) : Option Node → Except String Node
  | none =>
    match op with
    | .assign v => .ok (.value v)
    | .declare => .ok emptyTab
    | .append => .ok (.series emptyTab [])
  | some n =>
    match op, n with
    | .assign (.arr vs), _ => .ok (.value (.arr vs))
    | .assign v, .value (.arr _) => .ok (.value v)
    | .declare, .value (.arr _) => .ok emptyTab
    | .declare, .table .implied ix fs
    | .declare, .table .dotted ix fs => .ok (.table .declared ix fs)
    | .append, .series last prev => .ok (.series emptyTab (last :: prev))
    | .append, _ => .error ("Key '" ++ pathName name ++ "' was already created and cannot be used as an array.")
    | _, _ => .error (redef name)

def putField (how : Origin) (ix : Std.TreeMap String Nat) (fs : Array (String × Node))
    (k : String) (v : Node) : Option Nat → Node
  | none => .table how (ix.insert k fs.size) (fs.push (k,v))
  | some i => .table how ix (fs.setIfInBounds i (k,v))

-- "known" counts header components of a relative assignment. Walking those
-- components re-enters the current table; it does not redeclare its ancestors.
def insert (op : Action) : List String → Nat → List String → Node → Except String Node
  | k :: ks, known, rev, .table how ix fs => do
    let pos := ix.get? k
    let old := pos.bind fun i => fs[i]?.map Prod.snd
    let here := k :: rev
    let newVal ← if ks.isEmpty then atLeaf op here.reverse old else do
      let dot := known == 0 && (match op with | .assign _ => true | _ => false)
      let sub := old.getD (emptyTab (if dot then .dotted else .implied))
      match sub with
      | .table orig i subFs =>
        if dot && orig == .declared then throw (redef here.reverse)
        let sub := Node.table (if !dot then orig else if old.isSome then .reused else .dotted) i subFs
        insert op ks (known - 1) here sub
      | .series last prev =>
        if dot then throw (redef here.reverse)
        let changed ← insert op ks (known - 1) here last
        pure (.series changed prev)
      | .value v =>
        match op, v with
        | _, .obj kvs =>
          let (ix',fs') := kvs.foldl (fun (a : Std.TreeMap String Nat × Array (String × Node)) (k',v') =>
            (a.1.insert k' a.2.size, a.2.push (k',Node.value v'))) ({}, #[])
          insert op ks (known - 1) here (.table .reused ix' fs')
        | .assign _, .arr _ =>
          if dot then insert op ks 0 here (emptyTab .dotted) else throw (redef here.reverse)
        | .assign _, _ => throw (redef here.reverse)
        | _, _ => throw ("Key '" ++ pathName here.reverse ++ "' was already created as a hash.")
    return putField how ix fs k newVal pos
  | _, _, rev, _ => .error (redef rev.reverse)

def materialize : Nat → Node → Val
  | 0, _ => .absent
  | n+1, .value v => v
  | n+1, .series last prev => .arr ((prev.reverse.map (materialize n)) ++ [materialize n last])
  | n+1, .table _ _ fs => .obj (fs.toList.map (fun (k,x) => (k, materialize n x)))

end Yj.TomlTable

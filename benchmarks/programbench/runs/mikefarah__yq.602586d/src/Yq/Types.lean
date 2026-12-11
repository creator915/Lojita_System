import LojitaCtx.Posix.Types
namespace Yq.Types

abbrev Settings := List (String × String)

def globText (pat value : String) : Bool := Id.run do
  if !pat.contains '*' && !pat.contains '?' then return pat == value
  let bytes := value.toUTF8.data
  let mut row := #[true] ++ Array.replicate bytes.size false
  for c in pat.toUTF8.data do
    let mut next := #[c == 42 && row[0]?.getD false]
    for (b,i) in bytes.toList.zipIdx do
      let hit := if c == 42 then row[i+1]?.getD false || next.back?.getD false
                 else (b == c || c == 63) && row[i]?.getD false
      next := next.push hit
    row := next
  return row.back?.getD false

def opt (c : Settings) (name : String) (d : String := "") : String :=
  ((c.find? fun kv => kv.1 == name).map Prod.snd).getD d

def flag (c : Settings) (name : String) (d : Bool := false) : Bool :=
  opt c name (if d then "true" else "false") == "true"

def ind (c : Settings) : Nat := (opt c "indent" "2").toNat?.getD 2

structure Ann where
  tag : String := ""
  style : String := ""
  anchor : String := ""
  alias : String := ""
  head : String := ""
  line : String := ""
  foot : String := ""
  row : Nat := 0
  col : Nat := 0
  deriving Inhabited

inductive Val where
  | scalar (s : String) (m : Ann := {})
  | seq (xs : List Val) (m : Ann := {})
  | obj (kvs : List (Val × Val)) (m : Ann := {})
  deriving Inhabited

def str (s : String) := Val.scalar s {}
def num (n : Int) := Val.scalar (toString n) {tag := "!!int"}
def boolV (v : Bool) := Val.scalar (if v then "true" else "false") {tag := "!!bool"}
def nullV := Val.scalar "null" {tag := "!!null"}
def emptyV := Val.scalar "" {tag := "!!null"}
def arr (xs : List Val) := Val.seq xs {}
def obj (kvs : List (String × Val)) := Val.obj (kvs.map fun (k,v) => (str k,v)) {}

def Val.ann : Val → Ann
  | .scalar _ m | .seq _ m | .obj _ m => m
def Val.withAnn (v : Val) (m : Ann) : Val :=
  match v with
  | .scalar s _ => .scalar s m
  | .seq xs _ => .seq xs m
  | .obj xs _ => .obj xs m
def Val.text : Val → String
  | .scalar s _ => s
  | _ => ""
def Val.tag (v : Val) : String :=
  if v.ann.tag != "" then v.ann.tag else
  match v with
  | .scalar .. => "!!str"
  | .seq .. => "!!seq"
  | .obj .. => "!!map"
def Val.kind : Val → String
  | .scalar .. => "scalar"
  | .seq .. => "seq"
  | .obj .. => "map"

def eqAux : Nat → Val → Val → Bool
  | 0, _, _ => false
  | _+1, .scalar s a, .scalar t b =>
      let ta := (Val.scalar s a).tag
      let tb := (Val.scalar t b).tag
      if ta != tb then false else if ta == "!!null" then true else s == t
  | n+1, .seq xs _, .seq ys _ =>
      xs.length == ys.length && (xs.zip ys).all (fun (x,y) => eqAux n x y)
  | n+1, .obj xs _, .obj ys _ =>
      xs.length == ys.length && xs.all fun (k,v) => ys.any fun (l,w) => eqAux n k l && eqAux n v w
  | _, _, _ => false
def valEq := eqAux 512
def truth (v : Val) : Bool := v.tag != "!!null" && !(v.tag == "!!bool" && v.text.toLower == "false")
def idx? (s : String) (len : Nat) : Option Nat := do
  let i ← s.toInt?
  let j := if i < 0 then (Int.ofNat len) + i else i
  if j < 0 then none else some j.toNat
def lookup? (v k : Val) : Option Val :=
  match v with
  | .seq xs _ => (idx? k.text xs.length).bind fun i => xs[i]?
  | .obj xs _ => (xs.find? (fun (l,_) => l.text == k.text)).map Prod.snd
  | _ => none

def plain (s : String) : Val :=
  if s == "" || s == "~" || s.toLower == "null" then .scalar s {tag := "!!null"}
  else if s.toLower == "true" || s.toLower == "false" then .scalar s {tag := "!!bool"}
  else if s.toInt?.isSome then .scalar s {tag := "!!int"}
  else if (s.contains '.' || s.contains 'e' || s.contains 'E') &&
          s.toList.any Char.isDigit &&
          s.toList.all (fun c => c.isDigit || ".-+eE".toList.contains c) then
    .scalar s {tag := "!!float"}
  else str s

structure Item where
  v : Val := emptyV
  path : List Val := []
  file : String := ""
  fi : Nat := 0
  di : Nat := 0
  header : String := ""
  deriving Inhabited

end Yq.Types

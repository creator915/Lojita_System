import Std
namespace Tmd.Types

def rep (n : Nat) (c : Char) : String := String.ofList (List.replicate n c)

def strip (s : String) : String := s.trimAscii.toString

inductive J where
  | null
  | bool (b : Bool)
  | num (repr : String)
  | str (s : String)
  | arr (xs : List J)
  | obj (xs : List (String × J))
  deriving Inhabited

def J.nat (n : Nat) := J.num (toString n)

def J.field (j : J) (k : String) : J := match j with
  | .obj xs => ((xs.find? (fun p => p.1 == k)).map Prod.snd).getD .null
  | _ => .null

def J.asStr : J → String | .str s | .num s => s | _ => ""
def J.asArr : J → List J | .arr xs => xs | _ => []

def esc (s : String) : String := Id.run do
  let mut out := "\""
  for c in s.toList do
    out := out ++ (match c with
      | '"' => "\\\"" | '\\' => "\\\\" | '\n' => "\\n" | '\t' => "\\t" | '\r' => "\\r"
      | _ => if c.toNat == 8 then "\\b" else if c.toNat == 12 then "\\f" else
        if c.toNat < 32 then
          let ds := "0123456789abcdef".toList
          "\\u00" ++ String.ofList [ds[c.toNat / 16]!, ds[c.toNat % 16]!]
        else String.singleton c)
  return out ++ "\""

def brack (pretty : Bool) (depth : Nat) (l r : String) (items : List String) : String :=
  if !pretty || items.isEmpty then l ++ String.intercalate "," items ++ r else
    let ind := "\n" ++ rep (depth*2) ' '
    let sub := ind ++ "  "
    l ++ sub ++ String.intercalate ("," ++ sub) items ++ ind ++ r

def jsonAux : Nat → Bool → Nat → J → String
  | 0, _, _, _ => "null"
  | _+1, _, _, .null => "null"
  | _+1, _, _, .bool b => if b then "true" else "false"
  | _+1, _, _, .num n => n
  | _+1, _, _, .str s => esc s
  | n+1, p, d, .arr xs => brack p d "[" "]" (xs.map (jsonAux n p (d+1)))
  | n+1, p, d, .obj xs => brack p d "{" "}" (xs.map fun (k,v) =>
      esc k ++ (if p then ": " else ":") ++ jsonAux n p (d+1) v)

def J.render (j : J) (pretty : Bool := false) : String := jsonAux 512 pretty 0 j

structure H where
  level : Nat
  title : String
  line : Nat
  offset : Nat
  raw : String
  body : String
  ownBody : String
  byteStart : Nat := 0
  queryLine : Nat := 0
  deriving Inhabited

structure Opts where
  files : List String := []
  list : Bool := false
  tree : Bool := false
  count : Bool := false
  filter : Option String := none
  level : Option Nat := none
  sect : Option String := none
  output : String := "plain"
  query : Option String := none
  queryOutput : String := "plain"
  theme : Option String := none
  colorMode : Option String := none
  graphics : String := ""
  noImages : Bool := false
  images : Bool := false
  setup : Bool := false
  queryHelp : Bool := false
  keymap : List (String × String) := []
  atLine : Option Nat := none
  deriving Inhabited

structure Out where
  stdout : String := ""
  stderr : String := ""
  code : UInt32 := 0
  deriving Inhabited

inductive V where
  | atom (json : J) (text plain md content : String) (start stop : Nat)
  | array (xs : List V)
  | object (xs : List (String × V))
  deriving Inhabited

def V.str (s : String) := V.atom (.str s) s s s s 0 0
def V.bool (b : Bool) := let s := toString b; V.atom (.bool b) s s s s 0 0
def V.num (n : Nat) := let s := toString n; V.atom (.num (s ++ ".0")) s s s s 0 0
def V.null := V.atom .null "" "" "" "" 0 0

def V.toJsonAux : Nat → V → J
  | 0, _ => .null
  | _+1, .atom j .. => j
  | n+1, .array xs => .arr (xs.map (V.toJsonAux n))
  | n+1, .object xs => .obj (xs.map fun (k,v) => (k,V.toJsonAux n v))
def V.toJson (v : V) := v.toJsonAux 512

def V.plainAux : Nat → V → String
  | 0, _ => ""
  | _+1, .atom _ _ p .. => p
  | n+1, .array xs => String.intercalate "\n" (xs.map (V.plainAux n))
  | n+1, .object xs => String.intercalate "\n" (xs.map fun (k,v) => k ++ ": " ++ V.plainAux n v)
def V.plain (v : V) := v.plainAux 512
def V.textAux : Nat → V → String
  | 0, _ => ""
  | _+1, .atom _ t .. => t
  | n+1, .array xs => String.intercalate "\n" (xs.map (V.textAux n))
  | _+1, .object xs => ((V.object xs).toJson).render
def V.text (v : V) := v.textAux 512
def V.md (v : V) : String := match v with | .atom _ _ _ m .. => m | _ => v.plain
def V.content (v : V) : String := match v with | .atom _ _ _ _ c .. => c | _ => v.plain
def V.start (v : V) : Nat := match v with | .atom _ _ _ _ _ s _ => s | _ => 0
def V.stop (v : V) : Nat := match v with | .atom _ _ _ _ _ _ e => e | _ => 0
def V.kind (v : V) : String := match v with
  | .atom (.obj xs) .. => (J.obj xs |>.field "type").asStr
  | .atom (.str _) .. => "string"
  | .atom (.num _) .. => "number"
  | .atom (.bool _) .. => "boolean"
  | .atom .. => "null"
  | .array .. => "array"
  | .object .. => "object"

structure QDoc where
  root : V
  elems : List V
  deriving Inhabited

end Tmd.Types

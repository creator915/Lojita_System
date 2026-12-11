import LojitaCtx.Posix.Types
namespace JsV.Types

inductive J where
  | nul
  | bool (b : Bool)
  | num (s : String)
  | str (s : String)
  | arr (xs : List J)
  | obj (ps : List (String × J))
  deriving Inhabited

def J.members : J → List (String × J)
  | .obj ps => ps
  | _ => []
def J.elems : J → List J
  | .arr xs => xs
  | _ => []
def J.get? (j : J) (k : String) : Option J := (j.members.lookup k)
def J.has (j : J) (k : String) : Bool := (j.get? k).isSome
def J.get (j : J) (k : String) : J := (j.get? k).getD .nul
def J.asStr : J → String
  | .str s => s
  | _ => ""
def J.asNat : J → Nat
  | .num n =>
    let (m,e) := match n.toLower.splitOn "e" with
      | m::e::_ => (m,((e.dropPrefix "+").toString.toInt?).getD 0)
      | _ => (n,0)
    let xs := m.splitOn "."
    let val := ((String.join xs).toNat?).getD 0
    let power := e - Int.ofNat ((xs[1]?.getD "").length)
    if power ≥ 0 then val * 10^(min 20 power.toNat)
    else if power.natAbs ≥ m.length then 0 else val / 10^power.natAbs
  | _ => 0
def J.kind : J → String
  | .nul => "null" | .bool _ => "boolean" | .num _ => "number"
  | .str _ => "string" | .arr _ => "array" | .obj _ => "object"
def hexDigit (n : Nat) : Char := Char.ofNat (if n < 10 then 48 + n else 87 + n)
def escapeChar (c : Char) : String :=
  match c with
  | '"' => "\\\"" | '\\' => "\\\\" | '\n' => "\\n" | '\r' => "\\r" | '\t' => "\\t"
  | _ => if c.toNat == 8 then "\\b" else if c.toNat == 12 then "\\f" else
      if c.toNat < 32 then "\\u00" ++ String.ofList [hexDigit (c.toNat / 16), hexDigit (c.toNat % 16)]
      else String.singleton c
def quote (s : String) : String := "\"" ++ String.join (s.toList.map escapeChar) ++ "\""
def sortPairs {α : Type} (xs : List (String × α)) : List (String × α) := xs.mergeSort (fun a b => a.1 ≤ b.1)
def renderAux : Nat → J → String
  | 0, _ => "null"
  | _+1, .nul => "null"
  | _+1, .bool b => if b then "true" else "false"
  | _+1, .num s => s
  | _+1, .str s => quote s
  | n+1, .arr xs => "[" ++ String.intercalate "," (xs.map (renderAux n)) ++ "]"
  | n+1, .obj ps => "{" ++ String.intercalate "," ((sortPairs ps).map (fun (k,v) => quote k ++ ":" ++ renderAux n v)) ++ "}"
def J.render := renderAux 2048

structure Cfg where
  draft : Nat := 2020
  formats : Bool := false
  deriving Inhabited

def escapePtr (s : String) : String := (s.replace "~" "~0").replace "/" "~1"
structure Loc where
  ev : String := ""
  inst : String := ""
  base : String := ""
  ptr : String := ""
  deriving Inhabited
def Loc.kw (l : Loc) (k : String) : Loc :=
  let seg := "/" ++ escapePtr k
  { l with ev := l.ev ++ seg, ptr := l.ptr ++ seg }
def Loc.atI (l : Loc) (k : String) : Loc := { l with inst := l.inst ++ "/" ++ escapePtr k }

structure Node where
  loc : Loc
  valid : Bool := true
  errors : List (String × List String) := []
  ann : Option J := none
  kids : List Node := []
  msgs : List String := []
  -- Scope-local evaluation footprint. This is not an output annotation:
  -- e.g. anyOf can emit just one child but mark every successful branch.
  marks : List String := []
  deriving Inhabited

def leaf (l : Loc) (k : String) (errs : List String := []) : Node :=
  { loc := l, valid := errs.isEmpty, errors := if errs.isEmpty then [] else [(k, errs)], msgs := errs }
def group (l : Loc) (ns : List Node) : Node :=
  { loc := l, valid := ns.all (·.valid), kids := ns, msgs := ns.flatMap (·.msgs) }
abbrev Recur := J → J → Loc → Node

end JsV.Types
